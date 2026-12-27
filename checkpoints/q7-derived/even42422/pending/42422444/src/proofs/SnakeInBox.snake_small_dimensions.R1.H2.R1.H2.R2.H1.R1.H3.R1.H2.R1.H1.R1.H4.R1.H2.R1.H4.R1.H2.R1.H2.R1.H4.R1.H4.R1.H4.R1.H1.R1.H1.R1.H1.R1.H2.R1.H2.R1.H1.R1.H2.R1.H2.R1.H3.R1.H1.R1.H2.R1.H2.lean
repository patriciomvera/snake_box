import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35853 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408255) (lf 1071957877390688292) (lf 286725)) (node (lf 1333122667527847944) (lf 9150620974244193681436) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 121509793849541) (lf 1117015861346893920) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449976937) (lf 855777391849848840) (lf 7449976937) (lf 7449976937))) (node (node (lf 42333143932933) (lf 112159514787892) (lf 1044946176573243466) (lf 42333143932933)) (node (lf 450611) (lf 100062672109620) (lf 450611) (lf 450611)) (node (lf 14295916691) (lf 1130512368188047382) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315186360) (lf 720660612170072076) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108525670547) (lf 1117002668079775816) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550622) (lf 7822338321638029361206) (lf 105565935550622) (lf 105565935550622)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 1071957876316946452) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 8456585227) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 981894677043822664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 747678904554258440) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 828755800259641370) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 819740903416971292) (lf 999900283486847014) (lf 1335431)) (node (lf 26941055082509) (lf 7527091331768779194412) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 12348989448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 111063023042568) (lf 958515) (lf 958515))) (node (node (lf 7527046286980976582794) (lf 136347495333899) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512780695877238806) (lf 1035937872303685684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295802005) (lf 1130514567479771162) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563640414) (lf 7453250294686092181516) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 153933104447496) (lf 981901276059746388) (lf 153933104447496) (lf 153933104447496)) (node (lf 106115557171361) (lf 9150620988537844842550) (lf 106115557171361) (lf 106115557171361)) (node (lf 23623114832) (lf 138001461477438) (lf 23623114832) (lf 23623114832)) (node (lf 3473717) (lf 7453178242589612261398) (lf 3473717) (lf 3473717))) (node (node (lf 864779649745649808) (lf 1035913683047710748) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120437257) (lf 954875278302806092) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274569) (lf 855766396733407240) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 936839992696242214) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 1116978478555529244) (lf 8560081977201117233194) (lf 4630683653)) (node (lf 130303739076749) (lf 900814490588217388) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1130493675819008012) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 1071964470836232200) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1035927979182309430) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 1008926169741606964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843401) (lf 138003608764510) (lf 1843401) (lf 1843401)) (node (lf 3416479) (lf 747685509006147604) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 1035947767908483083) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 918839884214009920) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 1130517868833275972) (lf 6913024035) (lf 6913024035)) (node (lf 3350935) (lf 8191102048734865047574) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 8265006121918684200988) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 112158642618444) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475786) (lf 96767761055752) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3457387) (lf 891820489096872004) (lf 3457387) (lf 3457387)))) (node (node (node (lf 73733) (lf 1008900883591462956) (lf 8560226095687728234544) (lf 73733)) (node (lf 7449600047) (lf 9150566939844758159404) (lf 7449600047) (lf 7449600047)) (node (lf 6510223377) (lf 1130496974890811412) (lf 6510223377) (lf 6510223377)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 1116998270033264704) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 7527136373262611120182) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 1130507971215212582) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 8560027921910960783380) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 1117015862219309152) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 1035933475868033088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129757943185572) (lf 693631310173929480) (lf 129757943185572) (lf 129757943185572)) (node (lf 3342663) (lf 8560289131788860375062) (lf 3342663) (lf 3342663))) (node (node (lf 100066766635142) (lf 8043735265026314502172) (lf 100066766635142) (lf 100066766635142)) (node (lf 981896882577490058) (lf 1117009264277127252) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960551) (lf 891802890870751240) (lf 7449960551) (lf 7449960551)) (node (lf 3424633) (lf 7674593222366639472676) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 7453250308979743342630) (lf 286731)) (node (lf 7181033515) (lf 1116978477951549468) (lf 7181033515) (lf 7181033515)) (node (lf 130305886871693) (lf 137999045009434) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449747505) (lf 1044928579017981960) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000834017446539126980612) (lf 119855827861556) (lf 1071984267011932264) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 918839882200645684) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 1130531059885998102) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 738678309214519308) (lf 2056429) (lf 2056429))) (node (node (lf 116558702747794) (lf 1008918475777507404) (lf 116558702747794) (lf 116558702747794)) (node (lf 21475369022) (lf 9150503894947532996662) (lf 21475369022) (lf 21475369022)) (node (lf 105785658228184424664121374) (lf 1130507971886301232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 7453367392674450538516) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 136348771008632) (lf 12819095707) (lf 12819095707)) (node (lf 15503794375) (lf 1008916274808094792) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 882786895388639240) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 7453340374375221149722) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 900805696709787676) (lf 7305793449980110340134) (lf 1597579)) (node (lf 11068532859376786292748) (lf 819749698637578284) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465223) (lf 138001997414408) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 130854232637448) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 864791193073483830) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 954875276826345524) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 1130534358689366042) (lf 1728663) (lf 1728663)) (node (lf 17249018081) (lf 909828289194442764) (lf 17249018081) (lf 17249018081))) (node (node (lf 50029725442067) (lf 1008922874092453972) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197695649) (lf 1116992771602710582) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025113761) (lf 138002669437008) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408183) (lf 882793497961725974) (lf 3408183) (lf 3408183))) (node (node (lf 1008911880453079184) (lf 7084369465202851627036) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101532530700077023240) (lf 8486484170782192386124) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274569) (lf 936831191234035720) (lf 7047274569) (lf 7047274569)) (node (lf 3440993) (lf 936845490254381104) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 85770362912779) (lf 8781505956480817807402) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 8043699245025388494892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 138001058463756) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 1071965570347876360) (lf 958549) (lf 958549))) (node (node (lf 10805715085) (lf 1116992772206690358) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 119855223881780) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711852233) (lf 1130496975964553252) (lf 16711852233) (lf 16711852233)) (node (lf 3547567) (lf 855771900063236116) (lf 3547567) (lf 3547567))) (node (node (lf 156132597514252) (lf 1117012563415990362) (lf 156132597514252) (lf 156132597514252)) (node (lf 6644392003) (lf 8486457142587358347328) (lf 6644392003) (lf 6644392003)) (node (lf 15504007363) (lf 1130525565549002822) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 855785094336987158) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 7822320292945868685340) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 981901274113589332) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355938164155175485482) (lf 108862389141512) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3285391) (lf 936857584882286662) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 94567328989228) (lf 909831590682116158) (lf 1138699)) (node (lf 401453) (lf 1008900882987483180) (lf 401453) (lf 401453)) (node (lf 8265082710607389065360) (lf 1130512368053829652) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988264583272) (lf 828743704692031500) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013756563) (lf 954873081225707592) (lf 12013756563) (lf 12013756563)) (node (lf 4362592311) (lf 8486367065097252634678) (lf 4362592311) (lf 4362592311)) (node (lf 9224362949183415074970) (lf 1130517866820010022) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 7305658332095684329492) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615939732) (lf 126452897759334) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13758931139) (lf 7822338331533634011208) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 765688905285599240) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 792721505682587674) (lf 3162443) (lf 3162443))) (node (node (lf 1035927981061849222) (lf 9150539909450900865052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 1008926171754922074) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523735143) (lf 765703198936973320) (lf 8523735143) (lf 8523735143)) (node (lf 3539321) (lf 7010528450110397169700) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362793995) (lf 7453277330577507614758) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 954857684640104492) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301325) (lf 137998641561608) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260479568) (lf 891809487940616200) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112711552868493) (lf 123154631229492) (lf 8560226106682844512324) (lf 112711552868493)) (node (lf 11363716796102272647188) (lf 1035933474257109044) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1531287650685304852) (lf 1130494776270176282) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105565) (lf 909815095054909452) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 1035940071326973963) (lf 1237015) (lf 1237015)) (node (lf 106115691421857) (lf 954863183674900534) (lf 106115691421857) (lf 106115691421857)) (node (lf 14967070927) (lf 936845487368699952) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 8191246162823429537812) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 7822194192156302082076) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 9150620998433449492552) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 999880487445102600) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539285) (lf 8191264180520473935898) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 981870490002604060) (lf 8560199068592405823526) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 864785693569187884) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 138002668584968) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 999903577189629960) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 918834388870463542) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 1117004865827602484) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 138000521756720) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 720658413683654676) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 1117009264881107028) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445602264933595545760) (lf 8265042170506912530496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709890896033) (lf 138004682702958) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391803) (lf 999887088273571862) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 8264961085922410414108) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 8486511192379956658252) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 101165404733448) (lf 8121032777) (lf 8121032777)) (node (lf 3539297) (lf 107764488863812) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 819749699509993516) (lf 882806693846089776) (lf 1105927)) (node (lf 3288719399) (lf 918828890439909420) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1130517865075179532) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 999913472794427400) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 900825487650652224) (lf 14027071633) (lf 14027071633)) (node (lf 136352328261814) (lf 123153758814260) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905947) (lf 1130512369127571492) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 936836693356052500) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 119856096591962) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 8265123235300205346880) (lf 15235326147) (lf 15235326147)) (node (lf 15638225061) (lf 1130531063375659082) (lf 15638225061) (lf 15638225061)) (node (lf 3178821) (lf 1044936278686892054) (lf 3178821) (lf 3178821))) (node (node (lf 11611185285) (lf 900805694495195164) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 1008922871877861460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 127554087092232) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 1044949473497514064) (lf 3482023) (lf 3482023)))) (node (node (node (lf 614411) (lf 100064618266676) (lf 891820490707484740) (lf 614411)) (node (lf 105564995944592) (lf 1116987274044571692) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 137999447932950) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956300009) (lf 7453151215494289850380) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5704425491) (lf 1008916276754251848) (lf 5704425491) (lf 5704425491)) (node (lf 8523341879) (lf 7527172402059630149686) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 1130500274902138922) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 8560036929110215540756) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 1117019159478976523) (lf 1302559) (lf 1302559)) (node (lf 13490495621) (lf 9150503904843137646664) (lf 13490495621) (lf 13490495621)) (node (lf 61029808365639) (lf 882782497342062600) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293515) (lf 936836693758705690) (lf 3293515) (lf 3293515))) (node (node (lf 3288653833) (lf 981870487788011548) (lf 3288653833) (lf 3288653833)) (node (lf 44535388872717) (lf 1117012562409242714) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 891803990382395400) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391869) (lf 7010555471708161441828) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 774704907143184412) (lf 882806693175001126) (lf 1335429)) (node (lf 26941055131661) (lf 1116987273641361452) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 137999715434504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657384043480219696) (lf 1071953475719790600) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 112711552966797) (lf 9060565044) (lf 8781695123058330501190) (lf 112711552966797)) (node (lf 34638307581975) (lf 918844280247222324) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916693) (lf 138001058578458) (lf 14295916693) (lf 14295916693)) (node (lf 1810621) (lf 8560027917512914272268) (lf 1810621) (lf 1810621))) (node (node (lf 12282159251) (lf 1117004866834595916) (lf 12282159251) (lf 12282159251)) (node (lf 106115691323553) (lf 9150566945342316298294) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 1130531061630828592) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457325) (lf 8191291198819703324692) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454623) (lf 900805692213329948) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874311) (lf 1117002667207360584) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 738672804676943880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 101166076919844) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 1035913683047514123) (lf 8781695105466144456742) (lf 1409392645)) (node (lf 130304007577765) (lf 7822320301741961707564) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1130484879725854732) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 909834881834975240) (lf 2056419) (lf 2056419))) (node (node (lf 927828394321723526) (lf 981884783653765174) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015642742935) (lf 1035944469373550644) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568218308758) (lf 138001863934020) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3252619) (lf 720660612706942996) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 116556688949259) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 900825487046672448) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 1130517868430622782) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 828752501456273430) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 7379562406379015110684) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 1035940071595622476) (lf 14027399365) (lf 14027399365)) (node (lf 16712016073) (lf 999883785980035080) (lf 16712016073) (lf 16712016073)) (node (lf 3457383) (lf 122058140024926) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 918828891043889196) (lf 1071957878195994672) (lf 581639)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 1130488178797658132) (lf 6510223437) (lf 6510223437)) (node (lf 7986798647) (lf 1071984262045827080) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1035933476740448320) (lf 1812111379) (lf 1812111379)) (node (lf 172627486720042) (lf 136347495776308) (lf 172627486720042) (lf 172627486720042)) (node (lf 1558297154224209946) (lf 1130534359360454692) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 6493992585651732906004) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 123152416636939) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 981890280339488832) (lf 15235375299) (lf 15235375299)) (node (lf 15906709669) (lf 1130534362313244752) (lf 15906709669) (lf 15906709669)) (node (lf 3211591) (lf 7674737329858134196246) (lf 3211591) (lf 3211591))) (node (node (lf 3691372583) (lf 8486421093999130017820) (lf 3691372583) (lf 3691372583)) (node (lf 981897982156300482) (lf 9150621005030519259220) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1941709) (lf 792723697592205320) (lf 1941709) (lf 1941709)) (node (lf 3473779) (lf 6494001601647080685604) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1663115) (lf 109960223064116) (lf 936857586492899398) (lf 1663115)) (node (lf 105564995944592) (lf 954863182198259764) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107586579) (lf 1130500273559961622) (lf 6107586579) (lf 6107586579)) (node (lf 17249018089) (lf 8781316788803793485836) (lf 17249018089) (lf 17249018089))) (node (node (lf 5704425477) (lf 109960223342664) (lf 5704425477) (lf 5704425477)) (node (lf 106115691372703) (lf 8486403093894271664182) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 1130512369530224682) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 891813891221798932) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 126453166358630) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 8486457146985404858440) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798886) (lf 1044912086343319560) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 7453223280784909303834) (lf 3440973) (lf 3440973))) (node (node (lf 7046832165) (lf 1008892085552283676) (lf 7046832165) (lf 7046832165)) (node (lf 114912724082885) (lf 9150621011627589025888) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902862) (lf 1044926379994693640) (lf 16040902862) (lf 16040902862)) (node (lf 3506557) (lf 8781442902787499622436) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 8781695104366632828964) (lf 548869)) (node (lf 1333122667527831560) (lf 1035913684658733084) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 130305886871749) (lf 1117019159479009382) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976913) (lf 882798990016725000) (lf 7449976913) (lf 7449976913))) (node (node (lf 42334217805837) (lf 116557292929076) (lf 999913478834339920) (lf 42334217805837)) (node (lf 417827) (lf 1116992771199516724) (lf 417827) (lf 417827)) (node (lf 1794259) (lf 1130514567211335702) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 6051225687487578062860) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 109960223506504) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819284126) (lf 8043699250522946633782) (lf 12819284126) (lf 12819284126)) (node (lf 53332690034767) (lf 1130531061228175402) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490077) (lf 7305766418486741418004) (lf 3490077) (lf 3490077))) (node (node (lf 12819112095) (lf 9329164394) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106405347334) (lf 9150566955237920948296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805324288199) (lf 792714901499052040) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244369) (lf 7453277323980437848090) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 864776894657298443) (lf 1044936279760633894) (lf 1597575)) (node (lf 59926672416781) (lf 7822239236948668891180) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898083468) (lf 16845832200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 114361557975048) (lf 974947) (lf 974947))) (node (node (lf 7527046286980775231620) (lf 136348770959412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091763) (lf 109958276907060) (lf 105015777091763) (lf 105015777091763)) (node (lf 990909030104334484) (lf 1130517866014703642) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884563640382) (lf 8560054939110678544396) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18790645768) (lf 981901273039798283) (lf 18790645768) (lf 18790645768)) (node (lf 106115557105825) (lf 1035927978309894198) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212065) (lf 138001998348358) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506485) (lf 747685509140365334) (lf 3506485) (lf 3506485))) (node (node (lf 1008894837821505680) (lf 85769020932124) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729259970569) (lf 9150539935839179931724) (lf 57729259970569) (lf 57729259970569)) (node (lf 860263) (lf 882787994900283400) (lf 860263) (lf 860263)) (node (lf 3342687) (lf 1044926383753330726) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630814725) (lf 1116978477548142603) (lf 909828291207708714) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 9150485875051465343020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 1130494775330652172) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 936857579513495560) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 100064618692662) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 1035947767908483124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040033) (lf 138004279853160) (lf 2040033) (lf 2040033)) (node (lf 3449251) (lf 765699907515662356) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 1035947770391609434) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 9150503900445091135552) (lf 5570617411) (lf 5570617411)) (node (lf 1892579) (lf 1130534361507938372) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 828759098526138390) (lf 3375425) (lf 3375425))) (node (node (lf 12013887651) (lf 864776897476165660) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1117004866230616140) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355938164705535475754) (lf 12349341704) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3506539) (lf 936856485370658884) (lf 3506539) (lf 3506539)))) (node (node (node (lf 139273) (lf 1035922479140667403) (lf 8781695110963702595632) (lf 139273)) (node (lf 1450033) (lf 981879285223211052) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1130500273425743892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 105562176995392) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 7822284278442500816950) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029675210) (lf 1130511269750145062) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 6494001592850987663380) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 123154363039840) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953832472922519257092) (lf 1116998268758081600) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 127558517031076) (lf 87970325561352) (lf 127558517031076) (lf 127558517031076)) (node (lf 3424585) (lf 8781695096670051434518) (lf 3424585) (lf 3424585))) (node (node (lf 126455045701766) (lf 8265096193911231774748) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982089117834) (lf 8486511200076538052698) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523735147) (lf 936838887815544840) (lf 8523735147) (lf 8523735147)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 94567060045835) (lf 8781415882289246978086) (lf 286739)) (node (lf 7181000739) (lf 819749693805723692) (lf 7181000739) (lf 7181000739)) (node (lf 121510062301381) (lf 138001460928574) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315726417) (lf 101166881308680) (lf 7315726417) (lf 7315726417))) (node (node (lf 81000834017453136398098442) (lf 119852807651339) (lf 7305793463174249873470) (lf 81000834017453136398098442)) (node (lf 100067571941522) (lf 954868679756480564) (lf 100067571941522) (lf 100067571941522)) (node (lf 14698569875) (lf 1130534358420930582) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 765699906978791436) (lf 2056413) (lf 2056413))) (node (node (lf 116558232961156) (lf 1008918473160097803) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475369008) (lf 918834387998048310) (lf 21475369008) (lf 21475369008)) (node (lf 12913288357932668928030) (lf 1130511270421233712) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309863) (lf 7674728321559367811092) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 774704901304713244) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 9150593976835685220424) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 891794094777597960) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 7305793443383040573466) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 918820090991050763) (lf 7453376409769309945894) (lf 1335443)) (node (lf 11068532857727317475340) (lf 7379562415175108132908) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376005711) (lf 111058526748680) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 891817184522125320) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 864791188308672523) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 981896874993221684) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827015) (lf 137999716450340) (lf 1827015) (lf 1827015)) (node (lf 17249018049) (lf 936849886958714892) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107144219) (lf 1035944471588290644) (lf 6107144219) (lf 6107144219)) (node (lf 141300197630113) (lf 7527172407557188288576) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345490593) (lf 138003608961118) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424567) (lf 891800697216483350) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880453062800) (lf 7379517370382741323804) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12101532530700077006856) (lf 981896876067078220) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8121032777) (lf 999881586956746760) (lf 8121032777) (lf 8121032777)) (node (lf 3473761) (lf 1044931881311469616) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074183301) (lf 85771236130844) (lf 8781541985277836836906) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 8265060173910305767468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 1130507969470382092) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 936859778536783880) (lf 958517) (lf 958517))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 11879456909) (lf 11879456909)) (node (lf 12886417590) (lf 1035951066443415604) (lf 12886417590) (lf 12886417590)) (node (lf 16711950537) (lf 1130500274499485732) (lf 16711950537) (lf 16711950537)) (node (lf 3383707) (lf 882793497827508244) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 1117012562409111563) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 954868681233039424) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130534361642156102) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 882806692101259286) (lf 3506497) (lf 3506497))) (node (node (lf 3557072931) (lf 8043681221830785957916) (lf 3557072931) (lf 3557072931)) (node (lf 99739700883462732043010058) (lf 9150566961834990714964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 111061412429832) (lf 1941613) (lf 1941613)) (node (lf 3375473) (lf 1044943975939375174) (lf 3375473) (lf 3375473)))) (node (node (node (lf 106507) (lf 1116987273641295883) (lf 936853188446388286) (lf 106507)) (node (lf 4362477613) (lf 9150620983040286703660) (lf 4362477613) (lf 4362477613)) (node (lf 941365585509941392) (lf 1130514567077117972) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583272) (lf 7010429357724455305228) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161240211) (lf 954873081494143048) (lf 14161240211) (lf 14161240211)) (node (lf 8523358271) (lf 864791191127326774) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956382669815962) (lf 1130525563401519142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 7453232284685629177876) (lf 3326231) (lf 3326231))) (node (node (lf 8117414157133615939724) (lf 126450951569419) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295802051) (lf 8043699260418551283784) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616135) (lf 792710503452475400) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 101165808435226) (lf 3195211) (lf 3195211))) (node (node (lf 3288653861) (lf 954848891365916700) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921869) (lf 1035947768177016922) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 792724797103849480) (lf 8523735087) (lf 8523735087)) (node (lf 3187075) (lf 7674611236765148987428) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 136348770959367) (lf 7674638259462424887334) (lf 1106053)) (node (lf 11476942986) (lf 981879282806980652) (lf 11476942986) (lf 11476942986)) (node (lf 130306155323533) (lf 137998775795720) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479536) (lf 909823886718533640) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 95118293049477) (lf 126452897726516) (lf 8781695121958818873412) (lf 95118293049477)) (node (lf 1387172460461588500) (lf 105560230330420) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308434414017740820) (lf 765696606900404250) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105533) (lf 936836692819181580) (lf 2105533) (lf 2105533))) (node (node (lf 3691175955) (lf 1035940073810214988) (lf 3691175955) (lf 3691175955)) (node (lf 106115691389105) (lf 954863185017077814) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 1130517867491098672) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 8560181044298291658772) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627843104918) (lf 8043555121041219354652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 1035937873914544200) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 1044916484389896200) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 8781695098869074690074) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 1008892087498440732) (lf 8781559997477323096102) (lf 872488965)) (node (lf 130303739125901) (lf 9150449846254446313516) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 138003608223752) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1044939574134423560) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 954863185621057590) (lf 1302663) (lf 1302663)) (node (lf 105015642841255) (lf 112158642372660) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 16845832352) (lf 1630359) (lf 1630359)) (node (lf 3195139) (lf 6051207677487115059220) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 1117009263874179083) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595480224) (lf 8486403099391829803072) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248821457) (lf 1130511271360757822) (lf 17248821457) (lf 17248821457)) (node (lf 3440955) (lf 1044923084547358742) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 819740901202378780) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 1008918473831350348) (lf 14027399367) (lf 14027399367)) (node (lf 16712016103) (lf 855768595756695560) (lf 16712016103) (lf 16712016103)) (node (lf 3359079) (lf 108864000491590) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 864785690750451723) (lf 891813893100847152) (lf 73735)) (node (lf 4228259887) (lf 8043735273822407524396) (lf 4228259887) (lf 4228259887)) (node (lf 5436465225) (lf 1130525561656688652) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 1044949469739221000) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 918839882200645643) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 126450951569460) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 1130514568150859812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 999887088139354132) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638235) (lf 1035951068658057312) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 8486484164185122619456) (lf 13624729795) (lf 13624729795)) (node (lf 15906660549) (lf 1130534361910591562) (lf 15906660549) (lf 15906660549)) (node (lf 3227973) (lf 7305793441184017317910) (lf 3227973) (lf 3227973))) (node (node (lf 94569074278532) (lf 9150485866255372320796) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 9150593983432754987092) (lf 113813212455107) (lf 113813212455107)) (node (lf 893005) (lf 130852622024712) (lf 893005) (lf 893005)) (node (lf 3506545) (lf 1071971071261786192) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155211) (lf 100064886702132) (lf 909834889216999492) (lf 1155211)) (node (lf 12886352044) (lf 864791188308672564) (lf 12886352044) (lf 12886352044)) (node (lf 1728595) (lf 1130493676490096662) (lf 1728595) (lf 1728595)) (node (lf 16712130793) (lf 7674512144379207122956) (lf 16712130793) (lf 16712130793))) (node (node (lf 46731190509587) (lf 1008916277022687304) (lf 46731190509587) (lf 46731190509587)) (node (lf 8523341871) (lf 7822320307239519846454) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 138001058709546) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 7453277320681902964756) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 14295867589) (lf 918844283602698312) (lf 14295867589) (lf 14295867589)) (node (lf 65428391780423) (lf 891789696731021320) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342667) (lf 999887088542007322) (lf 3342667) (lf 3342667))) (node (node (lf 7046832167) (lf 9150566931048665137180) (lf 7046832167) (lf 7046832167)) (node (lf 12249124497688531386436) (lf 119855224012890) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110621361574202983892762670) (lf 909818389160312840) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3416479) (lf 7305703376888051138596) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 85770967089180) (lf 891813892429758502) (lf 1597573)) (node (lf 59926672416811) (lf 94566456131628) (lf 59926672416811) (lf 59926672416811)) (node (lf 8117504253868195217548) (lf 137999849668616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 104465953177608) (lf 974965) (lf 974965))) (node (node (lf 6346382602072256233604) (lf 7113965579) (lf 8560226109981379395658) (lf 6346382602072256233604)) (node (lf 65424633159703) (lf 954873077803057204) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 1130507970409906202) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058959399813308) (lf 828753600296828940) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 12282224791) (lf 1117004865827602443) (lf 12282224791) (lf 12282224791)) (node (lf 141300197744817) (lf 981884782781349942) (lf 141300197744817) (lf 141300197744817)) (node (lf 23623114846) (lf 1071953476190060592) (lf 23623114846) (lf 23623114846)) (node (lf 3375413) (lf 8560226080294565445652) (lf 3375413) (lf 3375413))) (node (node (lf 106113677893777) (lf 918820090991247388) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453641) (lf 8043735291414593568844) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 747680004065902600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 792724804620124198) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 1035913685531148316) (lf 7453277332776530870314) (lf 2483134469)) (node (lf 103915728511117) (lf 8043681230626878980140) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 1130485979237498892) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 936856480001851400) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 1008906381149601846) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 116555346772020) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843413) (lf 138001998151750) (lf 1843413) (lf 1843413)) (node (lf 3285391) (lf 828747003763834900) (lf 3285391) (lf 3285391))) (node (node (lf 981871590655615114) (lf 1008926169741606923) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4765294659) (lf 7822338327135587500096) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005126304) (lf 1130525565012131902) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244351) (lf 7674584207470803320854) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 7527136358968959959068) (lf 15235063971) (lf 15235063971)) (node (lf 15638012101) (lf 9150621000632472748108) (lf 15638012101) (lf 15638012101)) (node (lf 136355080093896) (lf 1044919782924828680) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359083) (lf 130854233047150) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 918828891312324652) (lf 7453340386469849055280) (lf 1237127)) (node (lf 7449468971) (lf 8265123224305089069100) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 137999447916564) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130791) (lf 5534689831825006821388) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 105560230330379) (lf 1812127763) (lf 1812127763)) (node (lf 172627486720026) (lf 8456585268) (lf 172627486720026) (lf 172627486720026)) (node (lf 1558295504352788506) (lf 1130496976098770982) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 7010501419716539875348) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638229) (lf 123154631311456) (lf 103914654638229) (lf 103914654638229)) (node (lf 8338874188302428700867) (lf 9150593972437638709312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15637979301) (lf 1130534363252768862) (lf 15637979301) (lf 15637979301)) (node (lf 3227975) (lf 8560181045397803286550) (lf 3227975) (lf 3227975))) (node (node (lf 6912663591) (lf 918820093004709916) (lf 6912663591) (lf 6912663591)) (node (lf 8043708269824413548682) (lf 1035944470984310868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941677) (lf 101166075904008) (lf 1941677) (lf 1941677)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 109955995041803) (lf 1044943977549987910) (lf 1155085)) (node (lf 1466419) (lf 981884780365135924) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 138001058545686) (lf 1745107) (lf 1745107)) (node (lf 141303956185273) (lf 7231799293808627335180) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5704687637) (lf 109958276907019) (lf 5704687637) (lf 5704687637)) (node (lf 105565935550622) (lf 900819988146356278) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832804045) (lf 1130514568553513002) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 909828289731313684) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 136347495776267) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 954873079279550536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777123) (lf 675621309442588680) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457357) (lf 828753601236353050) (lf 3457357) (lf 3457357))) (node (node (lf 7046733833) (lf 9150593952646429409308) (lf 7046733833) (lf 7046733833)) (node (lf 121510062301387) (lf 1035951068054077536) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958094) (lf 1071947978161569800) (lf 1958094) (lf 1958094)) (node (lf 3539325) (lf 855785095276511268) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 548871) (lf 3473791) (lf 828755801064947750) (lf 548871)) (node (lf 1400875) (lf 1116978477548781596) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1117019159881777254) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 891806189405683720) (lf 7449944145) (lf 7449944145))) (node (node (lf 80999653353768227677749252) (lf 116553870114827) (lf 1044949475108126800) (lf 80999653353768227677749252)) (node (lf 417811) (lf 100064014286900) (lf 417811) (lf 417811)) (node (lf 1728707) (lf 1130517865746268182) (lf 1728707) (lf 1728707)) (node (lf 25502318700) (lf 6272586616372495335436) (lf 25502318700) (lf 25502318700))) (node (node (lf 85771907383428) (lf 954875280248963148) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 1130534359763107882) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 8191210134026410508308) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 136348502573176) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 981894678385999944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608413863) (lf 101165002031112) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 909828290133966874) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 864776899690758172) (lf 1071957877524906022) (lf 1204363)) (node (lf 59926403915789) (lf 8043600165833586163756) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 138001460477960) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 122058139484168) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 9060728884) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 1117002666804314164) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1130525562596212762) (lf 1827027) (lf 1827027)) (node (lf 1720444884563509310) (lf 8560081960708442816524) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 981901276328181844) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 1116992771199942710) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321425) (lf 138002266783818) (lf 15101321425) (lf 15101321425)) (node (lf 3522869) (lf 792721505414152214) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880453079196) (lf 1116978477548339228) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729796874249) (lf 954875279644983372) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 891795194289242120) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375457) (lf 909820593955225642) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 936849888971980842) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 900814491930394668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 1130496974353940492) (lf 14966972619) (lf 14966972619)) (node (lf 1126035161941164210) (lf 999907975236206600) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5435957257) (lf 100062672109579) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 119853881704500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040009) (lf 138004682506350) (lf 2040009) (lf 2040009)) (node (lf 3482023) (lf 792721505279934484) (lf 3482023) (lf 3482023))) (node (node (lf 1279038238836817932) (lf 119856096428122) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6644359235) (lf 8043735284817523802176) (lf 6644359235) (lf 6644359235)) (node (lf 1859779) (lf 1130514570432561222) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 7453277321781414592534) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 8265123246295321624660) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164705535279146) (lf 104464342564872) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539307) (lf 1044942876427747396) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4899086345) (lf 1035922481624170540) (lf 882809992917844030) (lf 4899086345)) (node (lf 3288719405) (lf 1008900881645305900) (lf 3288719405) (lf 3288719405)) (node (lf 123709085573325) (lf 138001058529300) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023607) (lf 6272559594774731063308) (lf 2023607) (lf 2023607))) (node (node (lf 10403111059) (lf 918844284206678088) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 8043645207327418089526) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 1130512369261789222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211543) (lf 828753600833699860) (lf 3211543) (lf 3211543))) (node (node (lf 6936696433977169445004) (lf 123153758814219) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490495683) (lf 105561572851776) (lf 13490495683) (lf 13490495683)) (node (lf 129757540286628) (lf 738667307118723080) (lf 129757540286628) (lf 129757540286628)) (node (lf 3457353) (lf 738678310154043418) (lf 3457353) (lf 3457353))) (node (node (lf 1035927981061849222) (lf 8486457122796149047324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1008926170412744794) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 1044925280483049480) (lf 7449960527) (lf 7449960527)) (node (lf 3473785) (lf 8781397866791225835556) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 100064886702087) (lf 828759099599880230) (lf 548883)) (node (lf 90068884478223274941366282) (lf 900814488306352172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 137998104625160) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315529777) (lf 855780690384781320) (lf 7315529777) (lf 7315529777))) (node (node (lf 95118293082253) (lf 119856096297012) (lf 7674737355146901635140) (lf 95118293082253)) (node (lf 1387172460461703204) (lf 981890277923356724) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1744981) (lf 137999447965722) (lf 1744981) (lf 1744981)) (node (lf 2056381) (lf 792721504743063564) (lf 2056381) (lf 2056381))) (node (node (lf 954848892909928580) (lf 1008918476045942860) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691421881) (lf 8043735279319965663286) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913288357382577569822) (lf 1130512369932877872) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457321) (lf 8560172037099036901396) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 7379472334386467536924) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 1008916276150272072) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 909808493555515400) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 7453376403172240179226) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 954848891969896476) (lf 7674737338654227218470) (lf 1597587)) (node (lf 97318390292645) (lf 7822284272944942678060) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 138002265882632) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 909831583300042760) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 900819990092513334) (lf 1695889) (lf 1695889)) (node (lf 135802505339063) (lf 1008918473160097844) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023647) (lf 137999850668070) (lf 2023647) (lf 2023647)) (node (lf 17248821441) (lf 1044936278015803404) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107160603) (lf 1035944469373550603) (lf 6107160603) (lf 6107160603)) (node (lf 7121298999747529801888) (lf 7822320312737077985344) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101305041) (lf 138004280049768) (lf 15101305041) (lf 15101305041)) (node (lf 3522871) (lf 909815095725998102) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 9150566957436944203852) (lf 114912455614661) (lf 114912455614661)) (node (lf 991337) (lf 1044917583901540360) (lf 991337) (lf 991337)) (node (lf 3490145) (lf 1071953479075741744) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 94561490010123) (lf 8560226092389193351210) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 918828889097732140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 1130512367516958732) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 999910174259494920) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 100064618856502) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 123152416636980) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354475966664) (lf 138001058660388) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178765) (lf 891800697082265620) (lf 3178765) (lf 3178765))) (node (node (lf 156132597465100) (lf 1117012563684425818) (lf 156132597465100) (lf 156132597465100)) (node (lf 13624713411) (lf 9150539929242110165056) (lf 13624713411) (lf 13624713411)) (node (lf 15906709731) (lf 1130517869235929162) (lf 15906709731) (lf 15906709731)) (node (lf 3522881) (lf 891813891356016662) (lf 3522881) (lf 3522881))) (node (node (lf 3557138469) (lf 8265042150715703230492) (lf 3557138469) (lf 3557138469)) (node (lf 99740291179273090748661770) (lf 981901275455766612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893035) (lf 114359947362312) (lf 893035) (lf 893035)) (node (lf 3408241) (lf 936859783905542218) (lf 3408241) (lf 3408241)))) (node (node (node (lf 221195) (lf 1116987274916986924) (lf 1044939579503476798) (lf 221195)) (node (lf 532529) (lf 1116987273641803820) (lf 532529) (lf 532529)) (node (lf 1008921229322190992) (lf 1130534358286712852) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206716307161204) (lf 7231790286609372577804) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 981894678989979720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 9150449851752004452406) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 1071947978631921702) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 7674593213570546450452) (lf 3408153) (lf 3408153))) (node (node (lf 8117414155484147122316) (lf 126453166194790) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758963909) (lf 8486421118188385828936) (lf 13758963909) (lf 13758963909)) (node (lf 61029942616103) (lf 101164465094664) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 891800697484918810) (lf 3244363) (lf 3244363))) (node (node (lf 2617548809) (lf 8265123215508996046876) (lf 2617548809) (lf 2617548809)) (node (lf 42336231399437) (lf 9150621008329054142554) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 101166210138120) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 8560054952304818077732) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 9060728843) (lf 8560081975002093977638) (lf 1138821)) (node (lf 1417261) (lf 1008900880973856812) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 137999044263944) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260282928) (lf 936845484885409800) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 112710479093893) (lf 126450682724363) (lf 8781560015069509140550) (lf 112710479093893)) (node (lf 1499191) (lf 1116998268757737524) (lf 1499191) (lf 1499191)) (node (lf 1531287650685190164) (lf 1130496975293464602) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1941725) (lf 999887087602483212) (lf 1941725) (lf 1941725))) (node (node (lf 3691241495) (lf 112157300195339) (lf 3691241495) (lf 3691241495)) (node (lf 106115691389089) (lf 8265123229802647207990) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708908190) (lf 1130525564072607792) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 7674755343157132083220) (lf 3375405) (lf 3375405))) (node (node (lf 106113677910173) (lf 819740897712701468) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259987013) (lf 1117002666804592712) (lf 57729259987013) (lf 57729259987013)) (node (lf 8781695141208057757862) (lf 1071938082556772360) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391835) (lf 747687708834709540) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 1008892084880637963) (lf 8560226090190170095654) (lf 2483101701)) (node (lf 103915728511141) (lf 864785694911365164) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 138004279394312) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1071961172301299720) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 954863185889493046) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 981901273039798324) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 104464343015486) (lf 2023575) (lf 2023575)) (node (lf 3219847) (lf 828744804740546580) (lf 3219847) (lf 3219847))) (node (node (lf 120407194820755) (lf 1117009265149542484) (lf 120407194820755) (lf 120407194820755)) (node (lf 9445602264933327044768) (lf 900825485704495168) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101206689) (lf 1130512370872401982) (lf 15101206689) (lf 15101206689)) (node (lf 3473723) (lf 6272631657866327261206) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 9150404801462079504412) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035271) (lf 9150593979034708475980) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 891797393312530440) (lf 15638257865) (lf 15638257865)) (node (lf 3408231) (lf 111063023747146) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 909828291610361904) (lf 188423)) (node (lf 7449485359) (lf 8265096202707324796972) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1130534357749841932) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 1071971067906097160) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 1035933476472012864) (lf 1204243) (lf 1204243)) (node (lf 4228210715) (lf 1117019159478976564) (lf 4228210715) (lf 4228210715)) (node (lf 1558297154224275530) (lf 1130517866685792292) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 1044923084413141012) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682651) (lf 1035951066443415563) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 981890278997311552) (lf 14161600707) (lf 14161600707)) (node (lf 15235326117) (lf 1130525566220091472) (lf 15235326117) (lf 15235326117)) (node (lf 3342661) (lf 7453367393773962166294) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 900805695837372444) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1008922873220038740) (lf 120410416455883) (lf 120410416455883)) (node (lf 892973) (lf 747687700647411720) (lf 892973) (lf 892973)) (node (lf 3359091) (lf 1071984265401319528) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1269899) (lf 105562176487476) (lf 936856486981271620) (lf 1269899)) (node (lf 11879678096) (lf 900819985864507444) (lf 11879678096) (lf 11879678096)) (node (lf 6107603027) (lf 1130494776001740822) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456441) (lf 8191020978444014092300) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3557007381) (lf 1035937874518523976) (lf 3557007381) (lf 3557007381)) (node (lf 8523341855) (lf 8043681236124437119030) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 7674638249566820237332) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 126452897923174) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8043735289215570313288) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 909804095508938760) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 6272631660065350516762) (lf 3375437) (lf 3375437))) (node (node (lf 7046750217) (lf 981870489130188828) (lf 7046750217) (lf 7046750217)) (node (lf 12249124497688531386380) (lf 1117012562812010586) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040902862) (lf 936839987327189000) (lf 16040902862) (lf 16040902862)) (node (lf 3441021) (lf 7453277329477995986980) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138823) (lf 85765396856843) (lf 909828290939273254) (lf 1138823)) (node (lf 24741897609229) (lf 7084369473998944649260) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 138000118136840) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 107764488110088) (lf 958563) (lf 958563))) (node (node (lf 7526974222789667537028) (lf 9329000500) (lf 8781695128555888640080) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 981894675969933364) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804037) (lf 1130511268944838682) (lf 14832804037) (lf 14832804037)) (node (lf 69826975227999) (lf 7305658327697637818380) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 819742003734659206) (lf 1117004867103031372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197744801) (lf 1008906379203444790) (lf 141300197744801) (lf 141300197744801)) (node (lf 193520556818512) (lf 1130534360165761072) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391797) (lf 8560289130689348747284) (lf 3391797) (lf 3391797))) (node (node (lf 123705863938193) (lf 981870486713958428) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259986953) (lf 8265096220299510841420) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 792716001010696200) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 101166211137574) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 85769020735499) (lf 7674638261661448142890) (lf 4630618117)) (node (lf 130304007577741) (lf 8265042159511796252716) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1130488178260787212) (lf 14027448519) (lf 14027448519)) (node (lf 2056371) (lf 999906875724562440) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 1008906381418037302) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 1117009263874179124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745097) (lf 138002266587210) (lf 1745097) (lf 1745097)) (node (lf 3326211) (lf 7453178241490100633620) (lf 3326211) (lf 3326211))) (node (node (lf 981870491076804746) (lf 1008926172627337306) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 8043699256020504772672) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1130531062570352702) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 828753600967917590) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 7822284264148849655836) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 1035940072937799756) (lf 15638077641) (lf 15638077641)) (node (lf 59930564976683) (lf 90170691190792) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 909831589071503422) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 954857688331354156) (lf 7305793455477668479024) (lf 1368199)) (node (lf 4228243495) (lf 8486484153190006341676) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 1130493676355878932) (lf 6510223433) (lf 6510223433)) (node (lf 2040055) (lf 5682263784414951669772) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 1116998269764829248) (lf 10134659219) (lf 10134659219)) (node (lf 172627486654490) (lf 136347898544180) (lf 172627486654490) (lf 172627486654490)) (node (lf 12765570287405265141786) (lf 1130500274633703462) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682645) (lf 1117015861950873696) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 1008911878103760960) (lf 1613893) (lf 1613893)) (node (lf 15906414757) (lf 1130534363923857512) (lf 15906414757) (lf 15906414757)) (node (lf 3260743) (lf 7674755344256643710998) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120685952352403462) (lf 9150503880653881835548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 1117009263874359380) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 855774093314916360) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 7010510435711887654948) (lf 3375481) (lf 3375481)))) (node (node (node (lf 24740957921293) (lf 109960491499572) (lf 1071965575314260038) (lf 24740957921293)) (node (lf 3691421747) (lf 1008906378532012084) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 1130507970141470742) (lf 14698586323) (lf 14698586323)) (node (lf 17249018041) (lf 7453160222693544607756) (lf 17249018041) (lf 17249018041))) (node (node (lf 46731190509573) (lf 109960491778120) (lf 46731190509573) (lf 46731190509573)) (node (lf 12886466742) (lf 9150485880549023481910) (lf 12886466742) (lf 12886466742)) (node (lf 14832803997) (lf 936842188833816618) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 936849887495585812) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 136348770959466) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 87970862497800) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 7305658335394219212826) (lf 3490125) (lf 3490125))) (node (node (lf 7046832137) (lf 1008892086894460956) (lf 7046832137) (lf 7046832137)) (node (lf 130306155323595) (lf 1117015860944126048) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902862) (lf 792726996127137800) (lf 16040902862) (lf 16040902862)) (node (lf 3359103) (lf 891813892295540772) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 7305676356389798494246) (lf 155659)) (node (lf 7181017131) (lf 85770363551772) (lf 7181017131) (lf 7181017131)) (node (lf 121509793849485) (lf 136347898544234) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449944113) (lf 909820588183601160) (lf 7449944113) (lf 7449944113))) (node (node (lf 81000833945388945089052676) (lf 116557561364532) (lf 1071971072872398928) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 900825483422728244) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 1130525562327777302) (lf 1728659) (lf 1728659)) (node (lf 2105595) (lf 7453178237092054122508) (lf 2105595) (lf 2105595))) (node (node (lf 954848892909928580) (lf 954875280517398604) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 918834386655871030) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451407) (lf 138001058758704) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 7305793440084505690132) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 136347898544139) (lf 10671579287) (lf 10671579287)) (node (lf 13893181639) (lf 8486511190180933402696) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526567) (lf 855765297221763080) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 1044936278955327514) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 900805696441352220) (lf 7453340380972290916390) (lf 1335435)) (node (lf 11068532859376786292772) (lf 819749697295401004) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 138001863180296) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 127555697704968) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 8456142859) (lf 1187979) (lf 1187979)) (node (lf 101717107957911) (lf 109959619084340) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 1130531060154433562) (lf 1728711) (lf 1728711)) (node (lf 1720444884026638398) (lf 882806691430170636) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2080612379) (lf 1008922873824018516) (lf 2080612379) (lf 2080612379)) (node (lf 141300197695665) (lf 100064014712886) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321377) (lf 114361558278224) (lf 15101321377) (lf 15101321377)) (node (lf 3359031) (lf 101165808402454) (lf 3359031) (lf 3359031))) (node (node (lf 8265006124671624773776) (lf 85770363109404) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12101532530700077023300) (lf 8265123241897275113548) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8121032807) (lf 909809593067159560) (lf 8121032807) (lf 8121032807)) (node (lf 3408225) (lf 909823892490108976) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 85770967695388) (lf 1044936280029069354) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 7822338316140471222316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1130500272888872972) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 1044943972181000200) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 100064887128118) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 1117012562409111604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950549) (lf 1130494776941264932) (lf 16711950549) (lf 16711950549)) (node (lf 3514795) (lf 101165808386068) (lf 3514795) (lf 3514795))) (node (node (lf 156132597514260) (lf 1117012562409111559) (lf 156132597514260) (lf 156132597514260)) (node (lf 5570650179) (lf 8265096213702441074752) (lf 5570650179) (lf 5570650179)) (node (lf 1859747) (lf 1130517868967493702) (lf 1859747) (lf 1859747)) (node (lf 3440961) (lf 7674638250666331865110) (lf 3440961) (lf 3440961))) (node (node (lf 8338730055520019054755) (lf 864776898818342940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 8486484175180238897236) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355929156955920744490) (lf 107762877497352) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3211631) (lf 909835987118014534) (lf 3211631) (lf 3211631)))) (node (node (node (lf 598025) (lf 94565113888779) (lf 891817192172601406) (lf 598025)) (node (lf 4362477613) (lf 9150593961442522431532) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 1130507970007253012) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 918844284475113544) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1130514568285077542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227927) (lf 7010510426915794632724) (lf 3227927) (lf 3227927))) (node (node (lf 8117288054694580748428) (lf 123154631475296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747289283) (lf 1116998269160849472) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757942939812) (lf 747674506507681800) (lf 129757942939812) (lf 129757942939812)) (node (lf 3490121) (lf 765699907918315546) (lf 3490121) (lf 3490121))) (node (node (lf 126456052375686) (lf 954848890023739420) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388921925) (lf 9150593986731289870426) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960495) (lf 1071946878649925640) (lf 7449960495) (lf 7449960495)) (node (lf 3506553) (lf 6494019616045590200356) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 112159246352395) (lf 7305703377987562766374) (lf 548899)) (node (lf 11544125578) (lf 918828887084269612) (lf 11544125578) (lf 11544125578)) (node (lf 114912724033677) (lf 81371712356360) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 882802288551657480) (lf 7047094321) (lf 7047094321))) (node (node (lf 112710479126669) (lf 123154362794036) (lf 8560181070686570725444) (lf 112710479126669)) (node (lf 1387172460461703188) (lf 1008911876090232884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1531287650685304900) (lf 1130493676758532122) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105581) (lf 891800696545394700) (lf 2105581) (lf 2105581))) (node (node (lf 116558702747780) (lf 1035940073541779532) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691421873) (lf 8265096208204882935862) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321435) (lf 1130514568956166192) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 7674737328758622568468) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 7527046286976412385308) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 1035937872572366920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 936830091722391560) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 7674755346455666966554) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 954848892238331932) (lf 8781541983078813581350) (lf 1597603)) (node (lf 97318390292621) (lf 8043645201829859950636) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 114357061681160) (lf 5302214727) (lf 5302214727)) (node (lf 13651122103079349665842) (lf 936853181466918920) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302667) (lf 900819990360948790) (lf 1302667) (lf 1302667)) (node (lf 101717107859607) (lf 112157300195380) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826967) (lf 138000119103530) (lf 1826967) (lf 1826967)) (node (lf 141303889002688) (lf 8781695091172493295628) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85232590831888008332066826) (lf 116555346771979) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 8043681241621995257920) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101304993) (lf 130854232694894) (lf 15101304993) (lf 15101304993)) (node (lf 3359035) (lf 936836693490270230) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 8043600157037493141532) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 981896877409255500) (lf 13490512069) (lf 13490512069)) (node (lf 860233) (lf 87971265200136) (lf 860233) (lf 860233)) (node (lf 3514795) (lf 104465953980478) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 94567328546860) (lf 855785096081817648) (lf 13221798021)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 936825696159399948) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 1044946171204288520) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 100064014286859) (lf 11879587985) (lf 11879587985)) (node (lf 16644513974) (lf 1117015860944044084) (lf 16644513974) (lf 16644513974)) (node (lf 1794139) (lf 1130507971080994852) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 909815095591780372) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 119855828156506) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 954868682575216704) (lf 14161584323) (lf 14161584323)) (node (lf 15638225093) (lf 1130525565817438282) (lf 15638225093) (lf 15638225093)) (node (lf 3547567) (lf 936849887629803542) (lf 3547567) (lf 3547567))) (node (node (lf 11611185315) (lf 8486403079600620503068) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 8486511196778003169364) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 122056528871432) (lf 7315742797) (lf 7315742797)) (node (lf 3457393) (lf 999910178688843850) (lf 3457393) (lf 3457393)))) (node (node (node (lf 352267) (lf 94566456066059) (lf 1071961177267748926) (lf 352267)) (node (lf 106114751766673) (lf 94566456573996) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 1130488178931875862) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307144808) (lf 7305577262904345001996) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1220629) (lf 981894679258415176) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 864791192469504054) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 1130534359494672422) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 8191102047635353419796) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615890572) (lf 1117019160485757030) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295834821) (lf 918844282260521032) (lf 14295834821) (lf 14295834821)) (node (lf 57731273252903) (lf 855760899175186440) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260747) (lf 909815095994433562) (lf 3260747) (lf 3260747))) (node (node (lf 7046750245) (lf 8486484144393913319452) (lf 7046750245) (lf 7046750245)) (node (lf 59928551710733) (lf 1035947769519194202) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076833871) (lf 882796790993436680) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375485) (lf 828759099465662500) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 774704900767711243) (lf 855785095410728998) (lf 1204357)) (node (lf 26941055131685) (lf 94565113954348) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 16845635592) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385142991847472) (lf 1044931877552914440) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112711552835717) (lf 126453166161972) (lf 8560226107782356140102) (lf 112711552835717)) (node (lf 30239992635415) (lf 105561572507700) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 1130500273828397082) (lf 14295916741) (lf 14295916741)) (node (lf 1941693) (lf 6493992581253686394892) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856606773254) (lf 112159515033676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197744825) (lf 981884781439172662) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 1044931878425788464) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 8560199058696801173524) (lf 3391789) (lf 3391789))) (node (node (lf 123705863954589) (lf 864776894657495068) (lf 123705863954589) (lf 123705863954589)) (node (lf 40136939708425) (lf 109959619362888) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076843046387410583718) (lf 87970996731912) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 792723705108496420) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 1008892087766876188) (lf 8781587019075087368230) (lf 4630585349)) (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 138004682096648) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 891820483057057800) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 981884783385329718) (lf 1695903) (lf 1695903)) (node (lf 100617327796375) (lf 1008922871206674484) (lf 100617327796375) (lf 100617327796375)) (node (lf 14966907031) (lf 138001461280830) (lf 14966907031) (lf 14966907031)) (node (lf 3227907) (lf 8191029990041315360788) (lf 3227907) (lf 3227907))) (node (node (lf 711654513434574986) (lf 116557293273172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9445602263833815416992) (lf 9150485886046581620800) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17248821409) (lf 1130514569895690302) (lf 17248821409) (lf 17248821409)) (node (lf 3506491) (lf 6493992586751244533782) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 819740902544556060) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 1008918475173527628) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 909811792090447880) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424615) (lf 114361558630480) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 900814492802809900) (lf 1044936280431722544) (lf 319495)) (node (lf 3154468903) (lf 954857686116761644) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 1130485979774369812) (lf 5436448841) (lf 5436448841)) (node (lf 8523800631) (lf 1044957166320730120) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 1035933474257109003) (lf 1543675923) (lf 1543675923)) (node (lf 3422904347) (lf 126452293746740) (lf 3422904347) (lf 3422904347)) (node (lf 1558297154224275482) (lf 1130525563267301412) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 6125057704176870785044) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 1035951068926492768) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 9150566950839874437184) (lf 15235342531) (lf 15235342531)) (node (lf 15906709701) (lf 1071971068376105040) (lf 15906709701) (lf 15906709701)) (node (lf 3162439) (lf 7674728322658879438870) (lf 3162439) (lf 3162439))) (node (node (lf 3691307043) (lf 7822338307344378200092) (lf 3691307043) (lf 3691307043)) (node (lf 120410282221763) (lf 1035944469642133588) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 765702099425329160) (lf 7315497005) (lf 7315497005)) (node (lf 3391859) (lf 6272640672762163413028) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1400971) (lf 105557411659787) (lf 1044942878038360132) (lf 1400971)) (node (lf 12886352016) (lf 918834384642424884) (lf 12886352016) (lf 12886352016)) (node (lf 6107586627) (lf 1130496975025029142) (lf 6107586627) (lf 6107586627)) (node (lf 16712130745) (lf 8559955859918876213260) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704491029) (lf 1035937874786959432) (lf 5704491029) (lf 5704491029)) (node (lf 96114251527134608588390430) (lf 8265042165009354391606) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305037) (lf 1130511270018580522) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 855785094202769428) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 126452293746699) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 8265096218100487585864) (lf 13758931077) (lf 13758931077)) (node (lf 108203214782563847118798918) (lf 936825693675814920) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391821) (lf 6493992588950267789338) (lf 3391821) (lf 3391821))) (node (node (lf 3288637449) (lf 8486511165991677591580) (lf 3288637449) (lf 3288637449)) (node (lf 12249124497688531337228) (lf 1035951066711900256) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958118) (lf 999890383049900040) (lf 1958118) (lf 1958118)) (node (lf 3473789) (lf 8560081973902582349860) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204359) (lf 85771235524636) (lf 936849888703545382) (lf 1204359)) (node (lf 59926403964965) (lf 7379517379178834346028) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 138000520839176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 108863999754248) (lf 958547) (lf 958547))) (node (node (lf 7527046280383705464964) (lf 136348502523956) (lf 8781695136252470034526) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 1008916274136809524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803989) (lf 1130512368456482842) (lf 14832803989) (lf 14832803989)) (node (lf 69826438225983) (lf 828755799320117260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675913) (lf 112158642372619) (lf 1543675913) (lf 1543675913)) (node (lf 106115557171377) (lf 1008906380545622070) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818512) (lf 104465953628222) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424565) (lf 6272586621870053474326) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454621) (lf 1008892084880834588) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874309) (lf 8486457149184428113996) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032807) (lf 101165136265224) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 909818394931970086) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 85771235967004) (lf 8191147095726255112234) (lf 2483200005)) (node (lf 103915460010125) (lf 8486403088396713525292) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 137999447851020) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 1044942872669356040) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 116556688949300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040021) (lf 138002669240400) (lf 2040021) (lf 2040021)) (node (lf 3350935) (lf 738678309751390228) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 1035947770123173978) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644342851) (lf 8265060184905422045248) (lf 6644342851) (lf 6644342851)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 7674593214670058078230) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 8043645193033766928412) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747652) (lf 1117004865827848268) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61030076604459) (lf 91270202834952) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 1044939577892864062) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 981879286095626284) (lf 8560199074089963962416) (lf 1630343)) (node (lf 7449468967) (lf 981879283881033772) (lf 7449468967) (lf 7449468967)) (node (lf 5436416017) (lf 1130494775867523092) (lf 5436416017) (lf 5436416017)) (node (lf 16712130743) (lf 720657313635139596) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1116998268757737483) (lf 10403094675) (lf 10403094675)) (node (lf 172626681348122) (lf 7379562420672666271798) (lf 172626681348122) (lf 172626681348122)) (node (lf 122610245001371) (lf 138001058676774) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 7674584206371291693076) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 1117015860944044043) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734412161093) (lf 9150620994035402981440) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757943185604) (lf 666609712007053320) (lf 129757943185604) (lf 129757943185604)) (node (lf 3293511) (lf 8560226081394077073430) (lf 3293511) (lf 3293511))) (node (node (lf 127005875298467) (lf 918820094346887196) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300426) (lf 116556689129556) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 882795691481792520) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 7305658340891777351716) (lf 3408249) (lf 3408249)))) (node (node (node (lf 24740957888517) (lf 112159246352436) (lf 936859785516154954) (lf 24740957888517)) (node (lf 434227) (lf 1035927976698888244) (lf 434227) (lf 434227)) (node (lf 14295916739) (lf 1130511268676403222) (lf 14295916739) (lf 14295916739)) (node (lf 16712016057) (lf 7674521151578461880332) (lf 16712016057) (lf 16712016057))) (node (node (lf 46732801187861) (lf 1117002667811340360) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886466718) (lf 900819989488533558) (lf 12886466718) (lf 12886466718)) (node (lf 14832738461) (lf 1130517867088445482) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 1044936278552674324) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 9060728938) (lf 10805829787) (lf 10805829787)) (node (lf 12027628456416746422278) (lf 8486484168583169130568) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407277777095) (lf 738671705165299720) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 7453232287984164061210) (lf 3178833) (lf 3178833))) (node (node (lf 1333122667527847972) (lf 1035913683316555804) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912724082829) (lf 123153758896224) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902862) (lf 101166478606344) (lf 16040902862) (lf 16040902862)) (node (lf 3383707) (lf 1044936279626416164) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p35853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18f4318818322c60b0c18151c399ce15d46a251c18fda1b3a8dfc683192232842ba90f1193d42fe3178685217e1f528ded1330d491b2e36587fd0d4946ee6a384b71aa946e62f08bf2a36f011c04d51b58fda1c3a8d9c19f066d46c636c87eb0d99456e21d915aa35f10cc21b8d448d7f1d8405286bf0dc51ae635c91ad8dba02928d5c60919fd46a605283810dba1d7e3ed875a8e171c2c3d0875ea34f015c02c8ce4a34b06b410951a38aea46728adc0730d06456a8d0c1590341467e34686870c7a18c4161833705f946761a08384a33344c48c6c02b042545b668790f11a19453e03a914e9a5b43c46a44c499a5a45dc8ae916722da312467951878d0610b421c8cff219a3402683c0d501b6458464a4c49a2ce34b48b68cb31a0e459c696916d22ee060c18182950572312463d805d230e05cc06d8055017e086412d806f231a466405c84252335466606886091a51463603c88690b7e34928c3cc992262005c01581d3230d341e8b38d2d22da341a8c5c079087602e28b6d17722ba017434182a922c60c0c0f080af016e06440c4802f036a0f8c6588caf197a462c10b8219188134b602e916d036a46346968183196546563ed86e69a5b44f48b681b500e6460402e91670d1a1a1c17f830301720cdc14a82b922f646240f191951932341c31c86312332164421e919703fa34b28ccc255084a161463d805501b64664061919b814a1b7435c86e7022d466631d8631232e10fc25c51978c1230c28cacc7b02e632628c9c609194546460b98177190d4626036806f192945b68b69188a307325c0b98c78a29b01cc0ac914ca2db060c65581831962459c039918122da460c0c18189032202dc3468689048a017410b918d00e61a0c3048d292316456c692518f80ba463615481e0a30701740f082a919e545b6346868900e6460412291670d0600640179189015602dc0b881910306027c04d83e307ca0504657802b22c21a343449181048a01bc8c18cab231a325c68a8d0f01b610e426985bf079e45b409746f98f921be28c6c1f7042e30b48c5c6830b7e297c64684d31981462618182a9230f33348c2cd0703ee308a8c1c68d0d124604122918306060aa415c8c7aa30700ac8b0802f0d0602dc0c8818d07c631e46398c6f1906321c10b85bf09a6297a89ec68d0d0e02ac064913ca30306f4109517f8ad20e128bec31305520bf28bdc15122d545e63f686f6a2ef1a34344917584920934868c07721a145ce12690d1836e084a6a1c3e50d0643c420283ff1a96350c6ac805908520cec1c991711ab6111428a851721a145c6214805902ee1dbe05286dd0d721d6c1bf46bb8fda1b6a35ac12f0dee1be435a86bb0db61dbc0528005079545be0c1831905fd459e8b38d30a2db1be43e4876ea2d71a0c8b4c0750275451e31e863100b601741619146a2cf458c662516586260bfc0558270a2c7060c18a82fea2c30624898515f81ba04728aec077041d456e1ff83dea1c301e48705159a1e212e28abc8010f7b1fcc3de5155855604728a9c0cb04e9453e341914ea2a301d48a7c0e5027d4536022809aa2971a0c21a84312293352c8788d52a28f02cc181514581560c0a8a1c1b503c14506250810aa27f01740da81e28f9f184c362c6c50f9d44f619b82fea277193c35190b1a16219a289cc01b226f00bc0e951358d4644ce3fe86cb0fdf1fbc34251318d0643ee03a813ea167193c859472d816e0bfa394c45d0b5643ea364c6c90e591b0616d872f0e621b2c360871b0fba1ca4146866b03de0a7288ad1150e5d44be0df81c10c8919b6248878f0cda1b1e36387e6a25b04ac0a3512b8c9e1a92894c45d0a31449e3ef91258fe61c72361c7e10d861d1c18351198d0a147488c87f0a247439401851218d961d0a88fc6570d491c9e3ff8726a23b146488dc78922331fcc3d3471f8e3e0c243618746a22f1ff488ac7ff0e35444e14790e78d0a439c38f51118c8e19b2887c4750921443613e81db0539442e380878b8fc61e2a3c9c7930ffe1bf2378c6c70de144263c391078ffe1e4a882c70122071f8c38f50c58c724312880c2e30d3543fe27d85d906e6106287ec6a10c221ff43ff87caa1f719a487cc51908e31f843f187a888cf119c0568470a1ef195c176829ca1eb005c016837aa1e7038408250f180f2110c1a983e2a1df0b8434d50ed815a02dc0d150eb8eba1ba63e486e88b070e3c2bec57d0b061912874c0b1016a00c2873c7e30fe943960dc81bb0c89438e03c8c3321c311141f150df8cfe133286ec44d0171436e27b841ea1b3141428e41ab89ee108a0d2c1ab0156069286bc43f08dd435606790d3864a09da868c37f08c61d5c3f5877e8a7314e4298869aa19f30b42698c328a4706140d081a30d5a148c34d50cb80f20d3486543ad887a017c1d6834b071d43360c28529087e1452865c3f908760f6a864c685060e1fc43f98744a18f13fc172869aa18b0b8c861c4ff0d3543061e385cf09aa1a143c990bf8ffe1fba85ec5cf078e171285dc22721731a1438c87d10fed141e27b869a89bb141c26e84330d4142de1e384daa16b191c32785970b3616742ef90b38cd61a8c858c7dd215f1ffc3fe50ad8c8e16c433750ab8c8e42a6329866ca14f11fc2408030a14b17541358618a147174c1f941ff83b607fa334c6470cd1428622b845d1769) (ReplayFast.packedGroup 6 0x42a38ec6830e3a2b645f88067244e2e5439284bd0e9e2f743c8910e8e3b1a0c32791d90fbe1fcc38e9227158a019c3368aa3097a2aea90fcc1524be487c92f85f30c7a18c493082c1064a3232930d25f245a316406e85f30d1a1a2c31e863124c20afc648832503da323c025810502d6032c46152638cfe0b4a930c5f3055e326292fcc8d24bb033c13b525b8f0a49663a086d6a4af1c4c3d086d4a4ab323c0659253846e09c2928c2a922de4882927c64f0a0a1ca28dbc073019608dc8db522d993248b460a524ba46a1d1a916d22d0be60b4c08f8c6f055e19fc64881f5194d48b660a85f31932047c6378c8d055e0c94910cc9103e2325a644cb65157603dc4d14b6581ea03ec4f3497f872e3272462c0f515b5230e11b82748cd719ac3e3c6850fbe1fcc3f8470d8e421b063e8870c8be725fc36088c30d1a1a2c34188c505de0bc45f9898313022d94646914f18e20a6465681e72302450c0f08569195e32ac015802f035a2b6c0e6813d027e29bc106816f016e026438783e30bf62f043f68cbd198a0f0c3e385f296cb25fc36088c316ca31648a7817f2262315c015829924592d9636082f111862d94910914f02fe44c40158c89064a308c08f8c7a9913492c6098c7903e207f40338c7519122e5c2da81e4a497047c14c81e11835488636082f11932488490e8bdea4431b0417880fb15b5487625f82ce918b4874462897f0d82230c5b2922118b205fc898802b18ca0c9463181f1245b078462f52218d82231459388c316ca047c63d8325245a31bc64b818103e207f408e8c91194e00ac25781e50b024882916d14f02fe44c463c802b03e2078463a48c58d822c9c17a82f3118e1a0c58b88c516ca30548a7817f226245ec609813b01aa30340cf8b1d0a0a308c61983250a2a307c21280bf233548764bf8c8d18b6453c9168c7092ff1b044618683249e01d48a7921501be04f4898814f031631c490e80671982492c5938b170d3e14144bf8cc4a497230c318863b05e20a645cb8cad09720e240f3521d8d1a1a24606924b0532306c8a1918118323074125821d2439492e6198683164e2c5c34f8505186e25fe9258b1c918725fc17888c2a49f1b045b28c15193232341928c9703fa329c33f82cea49b17ec654524b8d161a1c907853aa49317ec645466d8c8e11d433646c78d8e1e3a920c4710a3548ee0fb8c8e8e5f0c4c17e46c18e5e48ec3609241242e2bac18a8c8ca4834904397524383921582397cd210d822a0460586c1164e18e4344827f05b61cbc3ff871b0fba0a340e485610b3a476433f8b24a3b3193c33546c1a4760a0436081c924860bf460591d91525490e92192490606492418a8189191949263608c9b249234241928cb6a49301d434686830d0e1a24131833302fe04fc8bd802b002e074c1098248a333466466e523f8fe61e52360c6c10cae0a0491f864b05b61cbc39987390ffe1f8c3a7871b0e562024146829d03da076c92482cf1845492688f86390d1249143418beb0a0a130c5fb52458b66158291fc6c1247e2b64923911f248a2002923c683158a14142618acca47f195c323923f0cd61f7c922c7f30e62484a91fc6390d1216742b046c1850248fc60386470ca61b0456d523f85022b6c32582db0e5e1ffc38d923f24873484920d217193148fe31c868915b60a340e4867f0ac148ee91f8281247548fe540923d84fe48ee16d92398e5e1ffc3a1923784da0c1a91ac7e30fc148ce37080a4a463326c8a78c7ca45f12fc1695177a2de45da916c11f182d31ee63d922ba29e32623c4c7f30f1148a6325922784fe0a3a912c21319e9488e1828b64a44332a434f8ca4a43f0c4c64c521d94de0bc45134b65a43a0ba41788b64a43b2c9c1758aeaa2430c1c890872e8beb15a42fa521b84fe0a3290cc075041d485e0c48302a38f0814192917b238e311c10e8ccaa29f061c8a7521580ea1a0c06f81570279484e14082f105b54536064914ca423047c62d917b1871483e22085faa41b1ffc3fe912aa3e732542df8ca0a33f098c8cf8c4923e648328cfd1f3233e483666f81f11845433e8678c14a33f467c18182b90bee18c431d858d0972482e22685faa33f47cc13186310c7602dc0c68191030617fc900919ea413110405c5207849e094466d5205889a1452683c0551a02341c0bd8116a3e747cc8b19205055232b2902d1f304c64664901d1fd060548062c684b8a3ff037c8b051f58c9647d28aac05b031a45528fec0b70bf547ee21285faa3eb09fc8ec51c9a39231c28f2c26323e9471e8f291c7188947e62928514a3ef1a0c67d90f119f147d68cc91f3a2c607c460b51f18d060f7c8e683e50066021a8f7c1b30aea07728f6c7db0e0d47ae06d919aa3d3030c05f8c0ca3cf07ac0f88c18a3cb088410c8cc8a3c71a0c61690f1185146668cc91d1831a0aac1815199989246648f191670d0631d48e8817b195a33ac866860919d14666034806d00de324466d81892331478e0618c1aa3a3312463a91d122ce477412a8cad062a0bf48f0c2952335477e2df8ce6a3bb1a0c219843719ce43c4672519b80aa466a8e8c0d501b647428edc0c701494766146911505b5475e3ff872ea3ab03448e9c535035147468b08c90a39f02dc18151cd8d0601e487883df189a0ffc6a351cb8186305a8e4c1731919471e10b8c40a38b)) (q (ReplayFast.packedGroup 6 0x7b40f887a119620b5492847a183da07c414c818515de1e8469583251a292bbe16a873f199a0c949128aef025614144d4819715cd333667987fd199948568ac9265196e07c46908d09064a4852935c5bf19e949960889159238a02ac0f88cb3238e32c2281c185032232da0c9c193060a456408880ab03e248548e28502a42b02ac13b8d088faf19fc16645ef8fe61f5c3174193860a4564088863d0c620b9c16381930bde1e82467c1b704991e8605581f104ee34522f7c185015607c4281c27719610eb665281851919064e91182990f4209741738305022211e428081930a060bac4678501022211e40b880530d161a0c31886890c7612e48788ca108620f1c5859215014a466c36e800b0fb61c1c0ee85ef0ad210841d6841ea42b11e405b80ab018a328c58fc535076611ba281c2e7022211e428081930f4205c434186310c7601b406d84d305d604ac4db8197163e140c8cd84b9018a01948788aff076635328acc11108f21a0c31e86310c76324465691c5030a0b1c6708ceb242a456492ac2e90f41485605b921524c948963418ae505e22d6290accad0222471467084791922485416a8cdaa2b3134c8ac8ce6a42b32b40c28ceb02224714670869f08f2324405b80af0d06084c01781b707c6331c67384d316b2337c19281f719b945fe02581048bcb179458b514b815e06b40d99224995734143fe8cd88bdf11e40f881ed24aa325a23cc17f0bde32b40c5914f016e30249358cab229611e2655c6830c6218ec037807118b7456467d447988f205fc3f0cc09195d11e60bf8189229e05c405780530d0645fc3f08cb7242a316c12c803301be029409e86d902821fac3668085042a087423c8caaa2ff02f48bf526d84b2093c6845215987e485462d517f824a04ec0bf80b7018a32fc61f915b22fe32f223cc1b508f2074a935c17f03163302934c0b7085e10cc6a48d5b24cf16342ff52658bf633ba8a5c4390bf6452a926c2611a0945fe2df924c999330248a18cc883d302dc05980af0d0634dc87883e31a6a00bc19c917f03d1450e0599142a4c30e5c1c0525f8ad2078a929c2f7060a09da916c0b70b0217fa2f7c5ef02fe07c465848c38872452a2f7c0ab0bde09da3d0c68305d62c6a370ccbd21e232ea2f7c17f03da230c916818b02e202dc0578053060a1e8412e85ef24a6332466b918f042631040d685fb00d61b8466c869f05ed494e0c587fd1a021ff40b880b7015609d42fd82371a0a311421c869f00d6029417b86df0f921cf2928ccaf0ffa32aa461c0ab017a32ac4618c3e8bdf09749168125027605fc0c58171016e014c2f787c90e7a0bdc660869f249b17ec662522da45a05fc8a78c70a48f1a0c2188435190643c4640522d82fe062414c8cb68f4306240bf8cb68bdf095c0d9806f0dbe1c2405281dd0ad217bc2ff87a0999702ec05e8c8d187a0c9492947a1a296356a35dc011014a1aec35947138f421c4a39fcccb21a233c239dc1b30dc20bdc16a869f24991b8639d873f0fb61e8438386e103ba02942b484390bfa452a913d20119511ff60db87fca4030b5468247538fb61d4a8aac0dd22a947c619982d2a3b31d043b051c7862609da8c7c073045e083a8c2d1b10149448636d80a498cb33c462ec2d51a11302603b918090cf492c18547fd80ee08b410847e1823e31c23cac1b5231d1cc608f8c6488ef01748a1413b8be61c7409d8c09229e01d4346863d0c621a240bf917b22ee11dc16044dd8c8e47620e5d13101be05ba09dc71d229e072c26e8c73181201d4341817f0276053c08f8c5c89bb1c742f9847903a6453c31e8631005606d48b082c684cf099c185447980ea1a343458683002e012c023813d027e05fc0b74477858e460486a824883971c7403a81c9039630240bf913122f600ac8c28adb039a29ba0e5c1cb18110bd61758306839707ec23c864723b21f843f1874703ee072438e914f00ea17cc0bf84dd226245ec01591852432072c0e6830b1526471c1928cf083971c7403a81c902fe45ec898802b230a1a0c0fd84790c8e47643ee87ff0ffa1f7c3f987950e62193c01a8053142e297c43381cb04fe0b6c16f82f505e60834031847688f307dc0e4871d229e01d42f98c0902fe44c48bd802b09ba44840e6918514de29b423c82c91461461634686890426092a890c5f315b62b6492382c915260c2c17587450e9a1fcc3a7873110120b6c31386a489bb18f431882c122de461223cc2eb224111de388870f0fb61fb435b86db014a137423b84790021448613f91f505b607dc8904c098e3a453c03a85f3052a18f43188c09060a489c05b81710312062c163918100c648044c08053229e01d43418c71196e3304657811f04b2316c17b80df0e7e04f43d081410dc21b54052842b086210d48f88cbca403453c0c4818b016e18c431d8cb719821a7c66292010bfd489e887871ca43f2004908c7f30e61443e34680750d0604ec345913101be05bc03d914f242231c2661c5b30d01302638e914f0be618f43188c090582329e0c482fe98131c74604914f00ea1a0c6588c71023e316c06f813f18b302ac13b4c0983fa498c661471d991a30542f9921f192e32649288c9b03e232441578c6f02f2094c9168c5903ee323c02581fd194e014c60482950cfe0b4c182871d05ee1cec03387db172e1b9c25e811701aa) (q (ReplayFast.packedGroup 6 0xbdc93080772302084c0db917118fd4736066824ca2e301dc109802f0d06111c1f14c7f8222339a17bc2d505ee483c26980650d161a0c344847900f2111c1ef83e3069a108c58fc0c9017111e667d818f80ee46040c742f7a41e134c032868b0d061a2465e8079088e0f7c1f1802f06720d34211807b05ee0eb410987a0875b01b4062839b22e10bde12980b90426032c678418f8426339c0db811183da334a032c0b708f2063c05e80c500ca30f4651915b0bf64852032c2f7030602dc0c780c5075a019416a8d39163e34d2032c0b70222063c06283ad0bf6302468282f7030633d40c28d010d3e33fc67c8c7f0d060ecc0328b8498ff0eb417b80b7031e02f406291cd18fe353458f8d4498ff0eb417b818509a635240c780c5030a355405b8b1f81562c7a577c53508dd0eb61d682f68fc334ec69c8c4b09a631fa3d0cd01188a33fc269915b19f50bde0c780c3022232c4926811118121e820c7c11108f202dc34182f7031e327c87892672429063e17b8479022230248c48171016e014c3f0818f030606149379269014a1b6c36f87ed0f921c3c3b5879f24e2499c341927121e22bbc93a82d505ae302c69d8d370b7e0f441e78bf3001e0d1c1a4869d0872083293ac2d51a7d2bbe67a91f71a022bbc6825265a2fa33ca0c7c111031e302492687a18f4232ba371c6e301491f8617b81110fc2060c0c2926518120b549305273991610cc641526fa4de096412d8d3524ce34fa937cc0919ea33e493391868fc349bc3f081910f4149c667c82d51a691ade3ed86b6a4bf461c92f526f99821a0c269926f21e232f2937c2f7197549a605b86830bf6230c6a49269043545263419148a4cb1a0c69a8d3b21e2134c69b5261a3ee134c680525f99ea096c69f4cc987c634b41a68d3285ef0df4318863b05ee33240c78111249b45f46594cc9999232da91dc69f0a19332608891fd08f230248c48cc902e2014c8c380a5249a0eb491d524d999247f40888479016e02cc0578683242a0f8c696834d1939492625084cca48f0f941ef436198120d8291dc2d50fc31f840885223815609d290ac111181211e48d7c13b23e632a21e8c5bf07a1461e12c924ca2b314048a5c37d228718c431d84b89a5b1b743ed875b067200bc029839724be0e02664d1fd086e10d46ad81851989316e1f18cfa92ff45f4695418f831e25fc6848183196125fe0888c09031e33c423c82d5192d10e62eb90be875b0df4318863b05ef06040c284b8831f02dc2fd818e83d31afc1c1418f88f20444604918902e2014c3418c4918ae063c0888c0908f225fc17b81e906c2323217bc433087107a60c28111181225fc23c81e90d3e31cc1d641e988f2044460491891892315c0b88053014a1b7c3e4873d03d20bdc14a8c5b03ee332262dc47902220b548a1923a92ff11e40888c09244d07a60888c091892315c23c805303d2489c0298479022231246048c5703d246240b880b7015e1a0c6968c5b0b7e10e405286dd0fb61d6c16a8ca121e20f8c64f850386720d344bf837e88731a0c0c984390a05316e8c481710d0618c431d8caf192a461c0c08185014a340436f87c90f3e2bbc62d4d2da31205c438e9223052a0b5465791870302335e8f58c768a0710dc0c28c6e843743c46a741e9981246240b88683031f140c65b8c9b181634fc67a8d3b0302063c63e80a501b61b6c3f6870f0ed607a42df84d307a20d1c5f9800f06921a7410682d7043642fa0f4c171031e029436e87db0eb647840f44ccba35e352c2178d5299731b640524c7fa2b634da62bd26d04a633d2088c0b70bf604420c7c683086210d469b90f11a690446088818d031e1b86370825f04c23382370ccef04ba34fa0c7c11103023314088818d031e11e43708ceb1a76329462b8c7385aa3402637cd2d1a9d315e05782130e7706dc0f68cd68dc304440c0873b0dc232b40f888ab83da1cfa370c111030211e43708c8c8e7710e439d847902e202dc05780530d0622ac09d8c9118ae462464a91f3014a16fc87883e30dba46fc64f8339069a1f6c64e875b24c1315e23c8c3b8ffa07b464748ab88721cec0888181031a05c4029806d014a1b7436f87db0f921d6c3cf86e1115632dc65e8aef8d3e134c28648ab816e02bc029868307820f8c0178339069a084c67b8cdb115647da370c4390e7605c4029806d014a1b743ed875b0db61fb43b5870f022206040c680b7015e1a0c37090f107c60ce41a68053195a32ec65c88ab8aea4982370c06d08721a0c16a8ce12296302c69b84d30b7e08345f983cf07a20b5c34e86e08f430b5465b473b822206040c68479018602f46468cb7196230fc8c7836185aa32ba088c111015e31d41b08c77042606dc0f68c7286c3044405b9249022231d412b818f190e491c23c8c6f0d060d8464184d30b7e2fcc34f8c7d238a31c2370c5d7068e0d2485f43618dc211e4637806d02e202dc05780530d0643c41ef83e319020f94016801b06720d342ba8c7f006e0e5c1c087570eb21d6c3f587ed0fb61d4435986dd06c20044052848d01b202f462b8c7118760564083418f8222063c0c28c708dc302bc0d681b3042631da0c9c683086610dc3704111a2b2064c90a81110c7a18c417382c70532097423c8171016e014c0f881ed0f4232341d68c99192e323c19287fd199622ac39d8c948f43) (ReplayFast.packedGroup 6 0x34fc669842d086635348668cbc99a734fc130817505ee01b402980a50dba1f6c3ad8cd3181233ec8e89247895633e28e8cc0900a60d048e891f980ca014c341851506fe0e6c4bf51d1887e33fc8bec39b06fd334e69f826102ea0bdc660812919a60bdc8be91a3895633928bec4ab2509334e1308175035a331e67381f11a1d06b603681ad18823372623c52519d1310603b8213036e13460fb8cc6835b0d0402980a50dba1f6c3ad8c46825301dc0368053014a0bdc3fe918f041e084c10a81ad025212ac6a286db0fda1acc36c87eb0d9a01b40298cd1189a00d4268412980da014c05286db0fda1acc36c87eb0d9a310401a81ed19ce310c1a0812898831b6c3f686b30db21fac366806d00a6334c6208341006604a6094808499830984036817500a6029436e87db0eb633ec66d917d19f212dc660517d80a6468a69fc2f724161a0c6a98d3f084e35646a1d0cd198934fe6828077230233bc17386e102ea01b402980a50dba1f6c3ad8d3f1a9612dc35c8c8a9a7f019434183411a7e0e6c6ac843f23f134fe029837e9957341403b918119de07b46554d2b9a563514213920f1a8d34ae2178429241e3532671c25304ba3372660c6b918ed25fe2928cfe8d73036c1d6c29923350bde17b83ad0d720b5469d873b99c625fa35cc3ad0d72340403c873a8d730eb435c80c31982345486a8d2a8d730bdc1d68d4f0d7234ec69f897f99d625fc6244d3f875a338e3f0806524ee0bfa35cc3ad0d72302463946b9875a31cc1d68ceb05ee356c219806d02ea014c13080a50d721f82623c57507091f860f88d148d7301dc36d87ed0d661b643f586cd075a01b4029918f041e084c6298215035a00cc268d289010a0f14094c12900210eb617b806524fa0eb462382d509a202f406287e123a23122268c3ad05ee49f462382d50dce096c03c88c302ee01b40298683014a1b643f586cd09a2312468486091a72491c3f04573843234fa268c2f711860eb493e8c4705aa134437345718bc24852268c06518b601b40bb825b09a20b5c2b88d3922fa34a22b8c68321e2350c02980a50db21fac3bf86dd0fb61d6c35c839b19c615cc2b885e10c062e5c85f86470c92301c2648bde8d73019462d86b923a234e2923c219087634fe923928899c7014c05286dd0fb61d6c9344c47a4fa019469f8ce3018602f406287e1188e474662d916f197d338e1d682f71a7e1b9c12d868324fa43c403c88c302ee01b40328053014a1b743ed870724c24a2c94691d1219610ec1f18023067202e467180d10aea32b2946c8c300da05dc373825b00a6029436e87db0eb64a342ba9268a51b33848ccd19919bd4a2e672928583e23432930c2f7118601b40bb83ad1a7e1b9c12d8053014a1b743ed87070d0649f4878806518b64a14036817704b6014c05292611a0d1ae634190f100ca1ae4943cd3505fe0c4c6915285a3a2351a930d2611a85341e0328ce11a0e0bfa930c6dd0fb61d6c2ba9214a4a70a541814c5b80f21a0c62d51d184b601940298ce91a7206cc2ba8303052a07726a1cd3522de32ea69fc2d5075934b61a680cb0845316e21d80d318ab316c1f146b980a60e6c03c86830a0a0dfc231833907ca0f821d6c68324fa43c403286310c760eb435c8c0919ea1e8618182b909711ae635c82f7075a1b9c93e80650f423154370825504be0bfc66e8d078626337a62ac68300f2084c01783e107ca0f8c21d81b7041e085431890f10c72166c461817700da014c05286d90fd61b349448d43080a026462a85e30bd204ac4ff46e7a2ce34fa35cc3ad24fa0bdc461817700da014c6828cdb19ea097c3d086b90dce019418182951a0e31dc8e88cf299b31fac3a8c75106c5311e623915b1a25315634586890846026409592848e7b33bc0f88d1c875b49f403c82f7118605dc03680530d061e8462a805d181249848c380a5075a432c21d8cf71a5a0f8a1d6cc09230e01e43418cff0e7a02b41d6473d981233fc461806d02ee014c8c380a50dbe1f2439e86dd0fb61d6c682869f242a15a466c860919e1336602e81e7052a494a3d0c07900ca02ec06180bd018a1e841098021017210ec689918f18a1315617b82e70dc21a0c93e90f100f2230c0bb806d00a6029436c87eb0d9a315434f8cd9041e084c01781b707c204ac943528980660222943c3e5042a014c05286d90fd61b3431886390b36022c6a18099250b281c2f08a029a87310c0f68c4099b30bdc461806d02ee0b9c3708053014a1b743ed875b0db21fac366868324fa01e49308cdb0aea04ac90a8cff0f4210ec0199247010d315603c806d00ca1a0c682820f0426085401781b707c233641f28d43006a022462a5283815a09da93ec4d305ee063c67d927d05aa34dc6249281a2de32f293fc6091a1d49f60328ce705aa34dc17f8d2583e234941898d0ea4f3109c029834124f149ee029927987360e0293bc3131a5549d62b485f6988f030c05e8c4699c7014c3ad8381072e338c0f88d0a875b0f8c19c83aca39b01dc10980210d1a1a2403b820f042602e40db91cca4d310ac90ac05307360e0a17bc2f7242a34ec66091631a55316e01180b885ef44f417b84d31a6e32f48b18d2485ef134c34182d505ee008400e8023016a084c62d521585aa340403b873ba302084c39d8ceaa27b111c2fd4c7f819644f217bc4d305aa)))) (q (q (ReplayFast.packedGroup 6 0x33c6214cd38d0618e43188d491a96166c34f91b917dd1dfe06781a2887307a4094806d00a61a0c05884250efe34ec6058d3502ee43c42258d370dc21b9c05286d90db61fac3f686cd0e1e1dac6688003001e0d1c1a48cd319ea0b5c2df8bf3041a0f3c34e843899a7463c1078c4b042a0fac0444cd187a20f2c67a83eb231e312a667c68321e234dc19e8d3303ea07b469e855b199d314e6a78d010796463c1f58c528eff07a402981290efe109403681750dc202946268c3f0dbe1f243cf8cd102ea109435c923b0966321a668c175084a32c6675923b19dd313616a8caa98870c940d04c3f8ec233923bfc175084a02c4036844708963514672825d014a1b6436d87eb0fda1b343b5877f0796000c16a8cf9231e083c626821501111dfe1f58c4d231e0b5467c476185aa33e40f687fd19a107a6036805308520e6c0f485fb0dc21dfc69d81770ec11dfe0f485fb0dc20e6c214806d00a605d43b0c0a50dba1f6c3ad847986fa0dfc1c1833906824a9c8e18d5283d30e6c214806d00a611e469d8ce102ee1d8437386e10aea07a23b0c429025201b402984471a6e0d043b0927524f11d863ac875b0fda1f6c3b586dd079602941f582571896463c67a447988520df4228806d00a605d423c86e1089e029436e87db0eb61b6c3f686f70db21fac3bf8175015a02c41cd8429025201b403280530d060dfc1c18339001a0f8409783e505aa05042318cab0a2e15d40d18cac88f3111c0ba80b1073610a4036805307b2029412c825d08f2336c1a0918f041e0dfc62182150ec20fac92c928887b3014c36e87db0eb60dfc17bc34105aa11e2094c06505ee334c09480bb018602f40628983196230fc8b782ff00e632fc189843f250d04a668383d90d060bdc03281290a2a14942558d46a39317ec3734d07825247242fd91eb1892341a8f5ccd302520bdc03283d9239217ec373842d181201b4683830322de0a5415c8d41095633e4640825b23d547261ec82f700ca334c8e486e71a0e49a42559294a4d318f431882ff06060c4c25782c29a0f0f6417b8cd30bd712ac69a43d985ee1a0c03281290a2a334c2f583d924d217ec6248d06a4d30f642f5812919a60bdc036805323921b9c21b8c4724ca49da4c1c6831305472609485fa9a0f149469c49839a72433465b43d98bd604a466983d90bf64a7c37343d9873610a42f5868305ee019409485150a2e334c03680530bf61b9c932812d014a4a6c1ec45eb86fa1a0c17b806502521454669806d00a6341c94685eb254617ec3738ccb12fe096c6a080a524d216fc4c14d41824a472465b8c4585720c0a4c1c34100ba019402986db0dba1fb43ed876b0eb60f341bf838507ca0e441cb856903c60064013802f252e034c6a084bb06f525fe604868312fe14522f5c0650d060bdc0948515251a334c9408cd300a604a417b868300ca145428b8d07073617ec373842900da0d041bf87570eb61fac3ed877f0dba118c1f583c7253a302412d85eb188a260c0659296a5471a0c866916f1a71341e66981290bf61b9c21b806d00ca341c951805305ee311c93bc75b0fb61b7494e4c47886e0df434180650a2a014c623833906824a9c8e1927707054a9e34192a580f20f8a951c25b04be1b8417f8cdb19d20c4c03b80d3250f451c05c4c47886e1a0c032851500a60e142ba8c469a0f014c09482f70d06019428a851719a617ec373839b250e0f6421b806d1a0d0f6621b837d0d061b6436e87eb0fb61dfc3ad846306fe0e0c1f2833907b2470a943c39b19a604a42fd86e7086e01b4029834106fe1d6c3ed86dd1a0f04b4052825f1a0d04a666982f708921134373812925324a1c94ac6091a194a1e0328cd305ee1124943812999a60bdc226843f025234e494a8d1318924a860f88ce8a52b019466982f7087e04a469c82ff062634a2094ccd305ee1134373929502524a7e624927f8c123422094c2f7089a4a5466986e70252096c222842500da014c93f8cc6a53b04b4052529b8dba1f6c3ad81ad8736014c0d6529585ee1114669929525034a0469b5295884a01b466982f7089a1b9c094825b00a649fe09691ab814a1b743ed875b073606b61a0837e82530bdc2268cd3025206b46048c4919e906b617b844d087e04a466986e7088a10948d5812d24ca06b493f526584aa097c66e51aba35633c2094ccd3025230249328cf48253334c212806d00ca04b409592951a7e04a48c78cf505fe0c4c679412999a60bdc22686e7088a1094622812918854a5666982f7089a1b9c222842519f6339c094c25f025134fe019834107d6021c36887db0eb634fa669c2f719a6030c05e80c519620b5494a5299887e11246a3529780ba02e261fc68318a2433461f4cb18d0632c48668d12a52b1a0c94a90cd195e463c61f529598a2463c67f52938bf64522948c4450bf54a3e1d08462a51b01e434183e3069a008c1ef868918b602e406581aaa5171ae42578c80a37746ec64246b982ea01b435c52858956352a93ec449089a352a669c2d519a549de1cd92698a4a3532930c0ad04e947e62928d58a2fb10fc2268d589a7f014c8be4cd382ea0bdc036868319a601e422283e3005e34fc10983c123ee10dc89e8d049a7f1a0c222807907c600bc1098683088a01e41f183390782014c8fb91f90eb61f6c36e80a5227a461a669c2f70d06) (ReplayFast.packedGroup 6 0xd1c2fd873b06c20b5434e473b9a721b9c0698c5b19991a763418d0519ea33fc34f80d319610d1e1a382d51a7210f469a434799fe10f467c42f785ae0444036806505ee0c0c14a82b9068e17ec8b3876d01b6456439d897f04b6466a1a3c2f70222019418182b905ae3024094806d00a60d1c8b391590e7610fc2228cff1a9a096c34e45eb8bd602923b6c2f70222019418182b905ae3024094806d00a6321463b8c5b04b6320c34ec0a5069217ae3b086da868f0df4318863b068d0bde16b8111181204a4036806500a60bdc2fd925f014a1b6c3f6876b0bd632cc03680530222302417b85fb24be32aa17bc2d702223024036805305ee1a7492f80a50eda34e421f8d3a8edb1b6c3f6876b05ae0444604812900da3354639843f088a45f41a48d4c8d3b11342208d5485ef0b5c0888c09025201b4032805305ee497c05286db0fda1dac65b85eb99ea34e43738c5b069234da17bc4411a720b5467f42d782220174036806505ee0b5c0ba81731a8245bc06785e518fa02e425b807300f234d46258d37024e34fa16bc2d70d3a044216bc111189a0b5c1b085eb1a750d866048c7305aa491a16bc06d00a60bdc0888c4d24de029436d87ed0ed6302409486830eda0d846058cf50dce34d487882d71a6d313617b8111181204a4036806500a61a0c62685fb24be029436d87ed0ed632cc67a86e71a760d2428a928d1a6d32ce0888c0900ca1a0c6398515251a0b546694c4d85ee0444604805d025201b402986830eda497c05286db0fda1dac1b08cf50dce0d2469b807919910d8617b811118120174094812500ca1a0c1b080cf0172254434f922686c30d84088476d8bf60bde08882f70d3b45bc92643e98896348a1a4c34107a10d1e22684b885ef1db417b81750bca112469a42f78eda044460482f724be04a403680530d06029436d87ed0ed631346058cf51a6a1b9c87884491a6e34ec16bc5bf19a22fcc1e7834706920b5c34e83e9217d31360888c0905ee497c0368053014a1b7c3e4879f0eda04a4626923b05aa34042248cf88edb0bdc088812900da014c1cd8ccf02ea05cc2f286e718fa111469b834119a21db43ed875b1965333e0888c0905ee497c094806d00a6029466786db0fda1dac67b8d3b0dce111469b834119a133de0888c0905ee497c0368053014a333c16a8cd5981234042228cd38dba1f6c3ad8c0923a233ea667c39b05ee04440368053014a1b743ed875b196e4564659ccb31a4132de03680531957029416a86df0f921e7c094923b195532ce02e82af03ce15a41c142f782223024226844b0bca0bdc93845e582ea05dc69d42f780da014c2f280a505ee32cc12c8d209967044460482f719e5179617b844707360f6469042f7888e02b40888c0900da014c10d80a521a632dc12c8cae843749d436e87db0eb649e493d82f71a6d0446032811105fe063e189916f19650446088818f1a72034c09480650d06086c2fd86e70bca34d402f90f1199b34dc05c8c538d0601dc93589448bcb1b9c6668ce0843704440c78d3919c204a434186390c6210f42208d350b3630fc373418f822204a4341863d0c62063c212821b0bf6314c66090f1096e0b1c939928523ba0a642f24cc18d06109403285150a4a351a629c683084a019428a843723f1086e34191fb1186356c21b84330436334a0c7c175022201b4029818f18a617ec37080a50dba1f6c3ad8cc1188e468c0c7811118a605d4036805300ca17ec37080a50dba1f6c3ad8cc1188e1a0c28a85010d7214948dd4cc18d0601948fc851498a704a434186390c6210fc224844d22fa4a646608ce8831f044409480650d06063c2fd8c5319d633a4677869f01a6253c658c9510171314e0ba806d00a604440c785fb0dc2029436f87c90f3e314c62682d500be01946588d551a02034c23c4cb182ea32b6094923a98a704a434186390c62166c6698c4d187f15d4656418f8222063c3708c53187e10f467482d519fe1ff40f68cd498a705d40368053014a1b7c3e4879f025218e4318837d0b3632c40ba806d00a6029436e87db0e0e02c40948683189a15d45f782d505e21a7c68091a503b9063e0ba811100da014c2238441089635346748d470682097405286dd0fb61d6c93a8384822310e40888ce1031e04a462985fb0dce17ac666c6830c7218c41be8cc18aea166c656cbef0bc62faa629c12900da112422684451a6a1b9c69b8575068249e46688c438eb21d863f6876a8223044421cc425085210b421392928223063c08885fb0dc212ac21c447980ee02e221cc5fb00da05d402980a50dba1f6c3ad81ad251633920f4c07907bd06b6029839b08f104460ba818f00da014c224844d088a1b8405286dd0fb61d6c0888ce5035a339a088c44d089211143b082d500da05d402980a50dba1f6c3ad8cab198215d43fe92790221063e094806d00a61a0c0f484390a12063c69d8ce11a6a05dc8788d370bf61b8437380a50db61fb43b58ccf19a11426341842b084e31ba0c7c43903d204a403286830bf61b84669805f031e33ac677869f12a232b406780b8831f01b40ba8053014a019c62182d50d0643c436f87c90f3e1b6c3f6876b02ea04a40368cab18a61a7c2848b85199a063c22c83ca999b47dc1e583af07ce33da621c6db0fda1bdc0ba812900da0194006812f03da0b540a08ccd24a2)) (q (ReplayFast.packedGroup 6 0x32442ba837d0c6218e42cd8261018a109402981ad194a1a7c4bb80a50dba1f6c3ad92148327064c0078509a462326c341807500ca12de09f80df023e319a0c9c5fb241e003c318863b089a112c25b819309a30d1c65144b7801e112c05880650d06327c8a7813f1902037c1f4c11f18d1064e007844d0896111c318863b032632841a3d14f0971064e1a38c09001e11340d68425016a02c490783d900ca1a0c0c9914f027e00ac06f81e30ad204a412c83ad869231da0c9c3471812003c22681ad084a483c1ec8c9504b2064a1a3c00f089a06b422384250162483c1ec80650d060fa467383471942097403783ac87d3003c22681ad084a02c4032868307d204fc0158213096e096412e8cda896f0d04038839b241e0f64029876e87d3003c22681ad084a483c1ec8c9104ba064a1e8c07522d604fc00f80df07a202e21ecc00f00ca02f40628cbf18a245ec65143ada29e04fc64180d507590f4606580cf02dd0d2608f8c6085af003c0328683193e0b5c67c4347801e01943418ca119f60b5e8c6813e835b05e40be8c87229e32920c9d2750253014c03886bf24f1003e031800e82234954912400f801e1a0c08888c3025206b421b843305ae43340c942d78d0631ba0d6c6831a86356a094c00f118606b43418d591aaa10dc2198cc121e23532088d1fb001f044416b800f025231241a34129801e06b4032830305ae04a412783d9241e0a540368ce90572321417bc0db02e6466a094c2d7035a483c67f807723024a82007c2d7035a0444094806d00a61a0c17b83e91812315c05286db0fda1bdc387876b096e13441a482d51a721b9c69a90f11a6e314c2df83d1079e003400783e5025e08340a082150432312c06680a08693134425b81ad05ee01b402982d702220fa46048c57014a1b6c3f6876b0db21fac36681290d06142469c86e7069234dc03c915b087615cc625450985aa13461f48c0919e60fa460481ad19fe33d425b8d0505ee01b402982d70222315c05286df0f921e7c094868d0d061a1c2849255244a0ccc86684d08a1330240368295055e335a268d23b18e512de0d682d707d212dc16a8d39088217fc2c081fd1a7912de6048cff088217fc2c081fd1a0510e68ef8cee87d30b5c26882d707b2310466d43d983e20b5a17bc1751306179216bc1ad022204a403286831a260bdc1ec8d1d189233741f48d0d05ae10f48e68cf10b7e07d468c83b500ce2e021f4cc4919ba347434686830c7218c4344837d0aea166c5f581ed0e7e08142df82071a1e29748ad824887b30bdc17381ad0222344c2ef844123910bde088806d00a634240ba82f71a3a098405286df0f921e7c1ec8d0d1a1234740ba8129095648ec68a43d9822234240ba806d00a60bdc68e8261014a1b743ed875b035a04a41ec8c0918c90f6668e8d130a1210fc62342f7822206b49078d12835b10e40d642d78d0645b20d6c2d705ee459c30481ac868f07c48cc41ad835a044416b82f71892459c94a83d900da04940298cdd068e02940bb9183096e34521a3c6db0fda1dac455868321e2343c094806d0b7e0f441e7833d03ea115c6858d1907622e0217bc2f70c120b5c1f48c0905ee48041a343e985ae0bdc1a382f70c120b5c37081ad05ee0fa467784b30d72322a1f4c6091a950bde08882d7035a34246868d1d095634540ba806d00a6098405286df0f921e7c65642d7835a019417b830305ae17ec15483e885ef06b417b8c090bf6112c93842f7835a0b5e16b85fb089607c467242d78222343410dc44b0bf506b608881290d0618e4318837d05ae06b462491670b36182461f8cdc835b0b5c0d68c0902220bda0d6c11105ae086c03680530dc206b4052817524fe1b9a0d6c6dd0fb61d6c0d6450986fa18c431c859b0d06342466e8d1d1a2a0d8634f857517dd0b5e2fd821b82220b5c604821b18920bde63282f705aa0d1e30486e685ef33c43048d0484370b5c032844d0436179462291908437113416b837d00ca18c431d87a1088e044403680530436111c16b8c0907360bda16bc37d022204a434186390c620b5c2cd834702ea05dc373860919ba34541b08575088a2fac2df8cc6868f044416b83d900da019402980a5068e1b743ed87070a120c0c8b3829523de4662284c111068e3174268c1f105aa33821ecc6e124ca459a1a3c11105ae0d84304873c85af044422682d702ee1f8467542d782220d1c10282d7240e095c66e42d780ca0b5c17f844707b2349467343d980da014c8d54347816204440368347042606dc1ec850904a21342284c11106c10f662238053014a1b743ed875b06c217dc2b481f124f2339a1b0c8ab19b90d1e67881f119b50b5e223811105ae33840f88d0885af0e6c088806d00a6338c16b421ba4da086c05242f7822201b40298cf119ea094c16bc3d90149044609480650d06044402e8c0905ae109417b83610bf6230c28486e708660d1c06980b912a217c44a24509918631cc2558cc086c30bdc212837d085e10d41a38c5b0bf6332a1a3c6831aaa3534946851485ef10943418429085a109c28491490a2a499c9468d4485af044403282d705ee05d46a0916f2546179217bc2d70222302402e812900ca1a0c17b834722de0d842fd9167195e32fc0698c5b0172251434ec5bf19790d8665f843d19750d1e17b82d70222302402e812900ca) (q (ReplayFast.packedGroup 6 0x21436787ed0db606b40528c3108624334619413f801e085410c921918390446088805d0252453c03a86830c7a18c41ef817f027e00ac0f090d50581113e03a818b0759044609480750d060f7c0bf813f0056084c09483df229e18f431882c7001e30940bf917b024a17cc8a7811105af003c6114111864a0444007868b0d12306c6168c13183a0a641e385bf05ae30dc907841e85af113c570412986920b5c16a8129181200d225bc00f064a308a094c34902520b5a227c2eb1615083e1f4800f232d04ee03b868d0d1245cc1074129825204ec1f48077042606dc21cc00f23ce306a1f4c00f183d0f8e36f80a4835b109c8ed413b801e0b5460e4129801e30940d68129030a0f7a094c63d0c620f8c163813b001e1a0c60d8c13186e433c619829902510f8e0d6818107bf003c60b43d9801e30da0d6c1ad0693003c60a41ad835a0b5e0078c24835b01b409d803700ee084c010820f042a463c3fe817505ae0d2400781ad18590d26069843d017106b60078c370866306c02b81ac85af01b40ba813b1996469c01b8077042600841078215231e1ff41a482d7075b034c1b0c43f01710d2609d86310c72166c0078683183630dc61490cf06c230ca09dc00f182a17ec225800f184a01b409d920f006e01dc1078215231e1ff48d38d2b05ad0d1e00886b70da10b5e0078c2d035b003c60d8c311832303412e803b07d603040c9d185011104ee09d8c9b241606b209dd20b0bc904a634f8b1a806f003c01b8c1480cb003c6164037806a003c16a8c24806b3074007c035006e04a48ff803500ca0c0c1548731006a019418182a9001e31ea094c035006e019418182a9001e326201bc03700ca453c01a91c5221d00de1ec8035001e019431e863105fe0c0c189922b058500d60078509006a003c0328683006e0d1c6048129227a04ec0d684450a2a0b5c8a78c9719523234294919282771a0c8788079001e0194318863b0276064c64f413b8d0643c403c80650c6218ec1d6813b001e014c1a443ad801e014c8a78349992e462465480c3086e029436e87db0eb60d2428192a68693003c6548c970876464a1a3c035006e1a0c878807900ca18c431d83d90327453c09dc13f005a0f8c22284b8806f00dc0c98c09075a1a0c03a8065027e037c8a786d9006e064c60483ad0d0601d4032813f01be453c007813b18120d220c9c03507b21a0c03a8065027e037c8a7834703e2064a1ecc00f24410d261ec83490b7e1bda1ecc57319150d1e63c811f18c50b5e00780650d0605e40d68c710a4e14520c9cc75023e317a01bc0370bf504a69368c5719e100de01a844d006e453c318863b089612e201bc00f089a06b422083d9089610940298c971942328c64f825300e246aa01ac00f00ca1a0c01a8c9b246201d425b40358326019434586830d1200d401b8c0907a20fa41d6845100f20f7c1f18d2d252d00de01a800f00ca1a0c01b812900f243c41f18c9f005a04fa094c193006a01941e882d6806f064c01a800f00ca014c3418129078201e41ef83e307ca00b419c834d2262327465491bf006e0e5c21b838519b21d5a094c0350d060194094851503260b5c293910e825318c40c9863906fa166c3708035001e01940298683035a04a41e0807907c600b419c834d226232746548ca5237e0e5c21b869f070225dc3ad87db0dba029405e83d922b630f2094c63103260df401a863b02520d1c318863906fa166c0078065194632a46488ca5075a034c34f857500ee25d405c41298326003c0d686e1006a01941e880c506fa332c0078ca9192232842ba812887a31a34345868307a10eb600791ae806b064c0078035087206b41d68c09230e02d40c98c0907d2453c34180b100ca04fc01580d5084a18f431881e1052a0b042278c5b07b2321467f806f2335113e007813b21aa32bc34e8cc487d3003c09d8065194632a462d91f2875b003c01a84390162064c032868307d2113c8a7813f0056037c10983ad21e2316c6a3444f994610f464f44398162003c09d80650d0610fc8be84451946353409f85bf0056084c67f43e98c620df401a800f00ca18ec1f48c5b09a10fa60c980b100ca1a0c16b914f027e00ac06f821307590b5e007813b1952324461d91f2806b02d40588193001e0194341843905ae06b42b88c09230e00d48a7813f0056037c0f183e91812003c228813b089e16142f887070b7e18146a845f19a0a18146814571801e10e416b81ad03261b842b842d78162003c09d927d0956111416b85bf1a8915c605880650d0600d48a7813f0056037c10983ad07d343c41f48c80875b003c09d83ad0e0e16fc36c4035818a1094058800f0276014c3418c9f195243c48f98ca10ffa463c1078071191e30f410a80a5006a0fac8d88088887302d40588193001e04ec03286830ae2453c09f802b01be084c8c3843903c615a42f884450e1e1b9a2f8c1930be215c221cc0b10d06019409f802b0426037c8a7800f027617c422284390e1f05e46458c830ae716fc63b4439a30e003c09d86e70ae610e42ba870799161bde08f8c6c8dcf031421281290db3320c08f8c6a8be3453c8a545739a0a15d466d4571818a1094007813b00a632a41308573181246248f98445035a029436e87db0eb615c22b9c00f195204ec64885f123e611142b945f1801e30ea2b9c00f1952) (ReplayFast.packedGroup 6 0x3e3236ccc471d7a003c12b8c230db23e240c182788db3308c00782570db209e613c8f848db3033c0c28f9108560aac0c08f208557095c0d9805700de05e41554279819e06840d4814102b205740ad82791d0e1b647bc4c47819e047c7c28f21064a06040d485350a4e3e3c7c88c47031a3e22623c42b04ae06cc02b806f02fa0aaa620c24724ba0c641928c40988b033c8a68159008a08f404e810f09f630d2620c2d520d11ff63fe8dca987f13f434d4c3d81560bfa3fec247187e033c6db87fd063230f213cc0cf05a61aa434d823904f130fe1238c3b1c4236dc1928e4b019e095c0d9805700de30fc0d487fd031a369c0b985271c9a10ac1554c3f83061ff261dcc3b1f3d0d5e1ab83550c89058e8a68159008a08f40b14c3b9876407261ec18323a530ee86a824682c7058c11d8539186a069261bcfb5062630a261ac32b06461a6a619c43d071d30c608584fd02d530b6067831904e130a6069827687630ec41c74c25a1ce0a42294c52903511f463e8831f8056041217dc31f0d350aae6129120831b063418982ab05f5309e0b98f2c984b09c48da82150419308e1928f84983f08f434d4c1d89f61a6a585c19121b90ab619d837e848f0ab412390548ff3013c1bd44d1831a016c90442bb85760ad432242ad89a2091c80882ad1f4d1b6610e8b0a855b384c36c8ef3062a343c0f681f51fea417c02582d3055a19ec3fc46d9862a047c5708f448ceb09fc16c45e587e2021a123c6750db219d412385e498370a348928745060d306621e84688483090411f869a82c703340b184110139305e18b82d2982715a42dd4c11862e1a6a388d1d70fdd1b561a5837a865b149423742c582820432123c67509a207c46088dcb03e206cc1278247065a0c5460b9155059608346d382950e2205cc06d82c4848f093c60b820d0e261b546098246982f08646ba4c1183e2372c0f881b300ae093c037818301920cb418a81a915c230446d38e4b02e6031c2938e4d085648cc3898269041930561a5838e982702fc6ba4c118192060c18a91d2981b0cec1c046f5831a1b82123cd750dea363401c80848487091c34b824294bb011c064823f02be026a33aca5d1f3d0ab63b981050aa2038c32282ad0cea0b3a605c0cd081e027a585c03b0362021492b820c95c30aac1654a5d89a237cc0fe901d20620c5493149838d0a25fe3a6830886a30d441a7864492a3011c1208417013d1fe60ad815d0ff1230e068846891571df43f047098e121ffe37481168ffb0b5471647fb81ba45fa3fcc5590d351fde33f85ba8d3b01140ac869c8feb199415f42c5a32a045a15ec2bd0c6e0b12385c70b07011fce06d81168d6b01c435a419380d6064a2c1c05f0b051fc6062928e8d73097435c47ed80b247ba3f5c43123391f8e03592888fb7003c86747d18096074a3e4c68321c502260358088841b01bc106412f80da04ba1c0c059070102160358084879b01c41e6437f80b20dfa1c2c05907090e0e02c838283bb015c0ee411780aa045a1e5c07107950f3e03883ce810f01ac043408b80d6022a3e0c45921450a463258290851f192c14742938c960a4a24ac6490929124e324849289231924248428d8c960a32337c6470cdd123e324848e8f6f1f8c3db47638fc61d8a395c7e30e551bbe3f186ee8f5f1fcc3ed47778fe61dda38bc7f30e2d1bfe3f986fe8ed31fac65c46b18fd61ac23a7c7eb0ed11d363a7874c8e731d3c39c47258e9e1c92382c74f0e091bce3a786f28f5b1ebc3d6479b8f5e1e6a3c7c7af0f1d1df63d7877c8ecf1ebc3b347038f5e1c0a3ddc7d10f811ee63e887b88ef71f443bd47658fa21d9235ec7ff0d791ece3ff87ba8f471ffc3d947418e821e8a3c2c7410f091d563a087548f3f1f243cf46b38fda1aca342c7fb0d091f863fc86848fb71fc434247d98fee1a123eac7f50d0918be3ec862e8d7b1f5431740118d7a0042359c6b300211ac635880108f43192c90d4773809643ca1edc07907b5028e03980a2813f01cc04f41e180ba07821eec07907b90f8603c83e083cb01740f241e380ba078a0f3c05d03cd084603b821089cb1a0c27244e78d06139a274c68309d1138e34184e2871f017c1c7411d80b6047204ec0730139026e039809a814301cc050413980ea04e209bc075026d04f603a813c89d71a0c275476d878204a2109c07704251dae00791e28eb7003c6194757801e30c239fc00f18511cf60078c268e77003c60d4731801e306238cc00f18251c3e0078c108e0f003c60646f7801e30d237acd8d028635d2373c1810dc3016c8af46df881e11aa36ec7210db71f4438c46d983e236da367c3290d6f176434d469d819201cc04e809b03421a742ee82e104891a760648073013a026c0d181a10bba08fc356850682cf016c0c0811c82cb059c34c81648be7177412245f19d22050c76745718bba1062284c1850a4e068a268c50909a215c22f2c1f11c0d15ce24f810e8ae3409c82d81f11c5914267bf8db703e23e0a268c4d10a120b5481d450983e20b5470345038a2a120c27444d185aa402219ac6910d320cba196d05503e238820d6c3350d260cb209fc7410ee504a616b80a50626316417f41118d9a1fac37a40a5822204a400783df185a3094038817f22d6053c0a0917b229e003c3418c1f182647a46068c1104a601540bc8039027e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4439864b04fe3e3c14787230e4a1e3c7d2810b116a05b4279849108ea22e27d2c079014a13f434d85cb0d093e3e039807501de03ec0b684fd11693e3625f8f8c9f0701e403a84ef1f053e360128015020a221c7c7887304fe0a3c39186f10e063e9401381e11f193e9641080af014e01e40d1814702563e7e61b88b8910f3e7c07b80f5110d3e7e40f80fb105d3e3e0128015020a009c0f08d4f1f1e3e7c758cec11afa3ac414c81f11d920c4c7624f9f8502207c14787230de2009400a8105014e02bc18a81a30242019c2658828824304846c382991b013e4623a84909f1f009400a8105014e02bc03a8f8f0986068c2628f9102563ae27c8c8ef00ce35f27c7cd53004a005408280af014e13b40d1802703c23e3a7c6c1231f1a3b027c7cec11afa3e3633f81f51da93e262488f85851e3dd63928790986301cc012801500ea30c40b24e8380e601dc03a8e831eea08647bb4f8388fa13a27bfc015004e074a7bcc277048515ee2bd86449ecf192c4514f218d563c827a2c7d90d8a1842649c07700ea0b7c64987109e5b1eec39a47cf8f9e1f62790c8cb05e22622779c07700ea3d9a767c2491d7b029c13b4e918a861912743cc770b8539362e685d3122d21a62e685d510d1381e3298e06847330d411c82749a8b1c946a24e1380ea3daa703c29f22221b2636487e89b6f17444634da788de107a6acc27f2225355628284d69aa701e403a8d51890613a26a7c025015e04726a6c0a704e9352e36287d89947328c3ea4d4999ae123a6a3c699066d35163f486689a8706f40f14d418092027a69fc64b224a1ebc11282929a7b174410387ef23ae0b6269dc1c3038a19121d8c34b076134e621983410aea0e1269bc3dd254a34d62788c849a6707f48114d2d817e358a695c6550d45349606781830171348e27b84030d35347686584e5093a14b42664d19819e061405c4d15a41a1f72689c47509ad343e1f583e71cd9341e68382d09a1b09ac8644d0b8c26342636287e49a0f060c26181a89a0b03440648e729a07134c1e54c638096042a096c6cd0109001621985bf04b603041f580870d9a1d3c1e683cf000a04b46314d018f5a1f8267fc0d701b6397267dc0e921f533e62ed809e99ef013c0184cf58aca17642ed80a299e710dc2b5838099c7110c6714cf18f36201c3cc87bb0bc6170431186a099df12ec260837a99d708f4674c0cb013d339e881874699a7081c2f1904899730cc40ae869a806f0914124816102a200dc1204c7d89fe02640b74977a15e1a824b8c1db202d25ae3d6880692831e2c401492d8d561a6a488c64f0cd9225606f81368213043c00b81089073178c35142dd99a61f0c381806b05ba20e4036814890c71bfc3d342dd85ba250465c897110c632ac07d889490c712fc49642dd90c60b7246bc7bb1975218e036806f05ca218c44a827f05be1cd436d85d518f90b762798683197225c44bb806d00de244434d86ab11ae0bac91c82dc92ab1d1491b491192d624444aa496b8b9625dc65c897100e201bc4b58cbb0f76131c4968ce58c921f62671c353071d33862ed869a99bb1f64362861899b701242028cd9869a0dea66bc78f0fc1334e4bb807100de334a66ac5050a35334e4b58cbb8b9a32ea668c47d0945333e17582dc999b174c3ea4ccb8ba631aa664c373094517162e887ef0f661712663c665097132c633282c0922325dc038806f0b961764488896b18d632c465d4cc58fb21eec2e3434f8c7e15842af804f069e0dea660c3730ac932fe3999103245132f628084e4997332e44bb864700e201bc3f787b312d632ee2f185c4997317344b54cb7833e0cc2659c7030fc132c63d98774995f151c0184cad8a0a1362655c06d00e23194652c4750f2e328e3c58490993b193c8884c9b86da108a64cc4f10d6d325e3d387a90f12323e91a84910c4a4442646c4590ba60fd261dc5471875322e2288518990f11f42714c8589061392641d24b061132060ce8197017131f6035806f05c60b9446b886318f709ac1144c7981fe052a63bc7bb0fb131d6173830898e71fbc13f91d705bd31c613f82de98df06dc1084c6b80e201ac63547bfa46a1efa636c7c7222131ae22c83f498d301b4035814898cf48d48884c6588ea136a631c07108661da258fc073163d318600b81d298bf13c4274462f8af21ee43174c5d8092027262dc1e9254a0d340d54c57a3821d621b0c18501a20d823f5c0550fd643ac08b4c5389f205ba0b3c0e502cd3146288848309c531360c380e5026d312e2ee8420988f02b42fd4c41830e047261dc545006130de24184ed0a1e138a613c0df02fe053c09b4279818200f41f88088848f091c13c8fa521aa410a155c0cf188a468213cc27900c60aaa3fec181063206a236cc5370d350aae6e58279048e388405d90d284f309e47b782790ffa30ec12382ab186e1b62611c3bd0fed2b8606982748db309e436c42ab8db20aac5708c2322aa3ed2611cc2704ae06cc02b806f1882308a570c4af0db2309c57081b304ae01bc02b8c23a4661c4c106821522ca3ed2570cfcd085212ac7e342ab98463ed41558ae10db131067e6842b1f9d308e7da83130db30b547de42ab9e5a047c76742798ffa003c61d8257048e31046238ebd0db23e3c6118279019e02dc0c18181030a3e247908f91055610d429a846f0766) (ReplayFast.packedGroup 6 0x230442782e100e601dc2ed88c7049221cc2e682630c961f3a0ffc07d05c201cc03b81ff0bb625b412588970b9a0724317c64b1f4907fe140803700fa0f240ff802703c20b8474180b100e600a401280770cb2076c2ed85f910ba092c14582470ab616e42a8838f0c8a11cc42f85e10a7e33b4317485f91fa37b480c83972035217632e81ff879201f41708037016201cc03b85db0bf209241258263039207fa42dd005203a16fc81241ff804e07840ff8973119625f40ed85e1204907fe7e786690fbe1f9489286c10f4221cc0ff8896909f178446347878b4625ca1e4c5ad079216bc2d18973098a23da1e4c037016202bc1e4865b060616b4465898905e225f42fd85e320dd14662a183890b2d0f262d680370b3a091c03e82e100e601dc46582810bb625f412588a30b9a0724090c64b02410f1632d82478d561a02090c7d522060a3203fcf43201a0a64827407d8242130c03f807d016202bc03b886d060626242fd889112f9048603f828100fa00dc741807900ee048443682471f0625341e2891d12ce25f21e2c97d10da3d9c2e8820709f63e0c4a68d3d19263c84095884505c61ada123c07d024221b403f893512fa091c4c442858b6a157a123c649050208961788d3c824300dc05880a700e600a400a86ab048e0f1425f865d07921314340822508d20dec090892911e624f4486847506be123c7538787220e13541f59074824300dc35584c5048e0f1425f8029002a1974340822506f602c4053846905c63a0c28c884f050a216c0908836909f215c42788368a3321744758907109e115428c87a71a4e1eba427c5cb218640c241bc64905050f1625f8247109e20dc262882f0c9220641e2911908ba20a2427c037016202bc0538025002a0f2426281a3020e384c095893d124a23bc07b846f08ba3b42123c3c9006e213c42f89450bce01e403a8077048e02bc05384d3204d217e42f84bf2076081c05780a7004a00540d181071d4220dc282884a90bf02bc0538025002a217c25f81a3020e3aca434c1db0c5d213e171884e90a3115c308484f8d5600dc05780a7060609d4197483f907e39fc1f38e7a907f0fac1f68f569043095c3b4422589fe0892406c45d1e89179e01381e0844b01e40398225077a0eec20d42258162029c03c80730bb2369a03fc07d006e232c03f822511720f263558037015e029c6a9869909e60c0c0d18330844b12fc11242839a02146a112c2251042214445a82e3117a02c40538029002a1314457828309fe22c4234837b050b11541af9074850719246db807300ea05b40778cd71f21089605780a7004a005403a8141025612fc45a81a3020e03dc75c407f806e01fc6ee88210256323c428407f80f23e7a03ec0371a9e01e44278225107e21a441088bd19a63e7c45a8db70c8e04ac23a87ef220e1ecc63284d7086204ac6db880d00e601a403b8075118e081c1e48e851e3e324c03e807f02f618ac14282830b861acc2f3912099a73e0c45c812b191f01dc03a8f81040e231a434c6530c8e21a4636495ba15e1a8a448c2f119a520fe6ee88bd107e377403c8077112213fc279890d127a256c4b3c207078e410a448c2e300e6009400a8075021605b241fc2811bba0b8c039807509fa05b4077889124521c6c8eb895b040e0b641788966844b213c6478224878b174441f4225878a0894323807900e640443d6852108a242ac3ef87af0b96175c0908e9f89fe107a112c037078a194c323807300ee207c88887df224a1ebc3d08225043e3a7a818c5d702410f1641082e30789323e01b8c8f20aa22d47c188b90256050428b9030a0ab213c3239054991f213c3238c8f20ab194c88887df209317543d74c8f9b6e03dc64750118c8e1f9c3f090ab1b6d213e428884f202140f61f883e71d51213e42880371f06217c42784fd09ea40ee40c812b2061213e7c1885f109e206409584bb206302bc053902780ea068c7b5484f8c8e01cc03a82e302da03bc854884f0fbe44949145011909e0a04323885d01f60a3c39287e92151402679a828e9fd301cc03b85db04913f7613e80f5051d3e3e13e828e9bbb0b8c03980751bb90f163238db710e63e3c6ac43c387860f1435d4fd78c8e0bc48594fcf8ca619444604fa5a1ce1e827c6c7df224a1e8279ac7250fd2444201bc037059d3bce3298edb8c8e31b2759c831128a081c750c0771de63a840a18ec29d4301cc03b8e8a9d0702bc03c83030149377627c819f02d5323e32389178fc21f543c78c8e8243174448b40379a9e01e4039801500ee009c35581e11f1a0b8c6188325062a067c0528fa5024200dc0e9884f1bba22741038e830d3613fc2798881111a0f1c750822120753a0e44880b1014e01dc2ec888108da1164134903c9bbb01dc6ee4037862a0c9417180770bb600da090c07905c630c418a80a5064a1aac0398075024213f434d816d01de09f414791031d6537767418edb05aa3f746ee81f11fe13b6e7f48f3505323f5a759c5cb0c961f52090c073004a005403b802700ea042c0b6869509fe13cc12481d30242249442f80fb039a3acc76b82991db53f3607d828f1f7b3dd47c8412184fa04847de4fc781f63e427ded229051a03ec0e6885c8243192c392812101f6241c42e85d70d093e9e1e384d482431c8c3c786f102423e4403384c511d53e960398025002a)) (q (ReplayFast.packedGroup 6 0xe6c1ce857b1e360cb478e457b86860e442bd8967072e0e6c76f457b86860e6c02d857b1e323adc29a8eee8af714942938ed086870d0c26184c8868736448b68342868b11bc6c74343894a12b41a185271af90d0e6c2839112ba3db46c790a908520e641a2857b182620441a189528af702cc05480c71afa360c19281a8868b016c6bd80b3015205e46c390cb1af90d0e6c2829b00ba360402d8d7b181e1c3c0289181001a365413d857a853701746c080a904ba09446c391c71b0500368d6875f070a00341a2834323360a6c8bf51818aea097c8d6875f070a00341a2834323360a6c14b917f8cd21af43ee517d8b6225ba8bdc391016a02a423785fb1ca945ce1ca8e3aa2db019c22e851f22d71ea43778122a2cb150c2b0515f8ece1f9a8acc5750bfa39528aac5bb0a8615928a7c0a90bb609d28a5c4df0a2945261c884c92491451e2378f1a8b33449414945958b3218cc2ca4edf9dbe3c2a887c0b3015206a276fc05d1dda156c0f68edea1e7259c83c908b872e41d27b6c39112cd3a3e7b681431d1d3e2e84586b91f1543be2ab869a9e57017c02d8f2b023e3b32875c47b09f63322871c6611cfd43762ee80990845433e35f8384a1970c540d450c385d644aa7a5c34107953a86059830d060136be3ef9125051936ae6b181431b5d203e05980a903523e8233bc06b00e2203c6b684051c4113266d586771e96132433f80b30152007c00981a91f423a841cd839322823872793d0831c3d22ee22e88ba89933d2c33f8677016602a402e805b003e004c0d48fa101de3c9c15e810b05ce13244688879217f1c7c9144f27898a02cc33b80a903523d2c33f805d00b622b47ce8f2705320c047d74f4b8cee36ac26284bf1e9542ce02f8e1f0732389a854c05f21653d2e05980a9035242a47a58eb0a167364c1cc8d8aa153007c009810b016602a40d488e910f203ec79050a380be016c6d683991b493d2e02f83a507363f2a758c05f1ba20e646e44e8387423d4a33bc6ab1b5602d405980a900be017402d801f002619dc33f86731d060af416191470c8612fc08584c5097214547588fa1034638c4279869b0aae3d847a58e1d0726387a7a5c3a1023e3d2a7b0c05f1ec20e6c1d08f069ec3017c6c583931b113ac600f80130216016c47888e910f2192407d8eb11ec23612758c0b30152068c718828309e6172c34d4e83897e19dc6d58e831d61420e1cd83a120e13ac633b867f1d62017402d801f00263cf408f810b1dc93ac602e8dec98af315c04346779bee131433b4df78cbe0b2412346778d5636ac75890830cee39fc851839900ba0e6c6fb8df8a147017c03385af1c8d420e32e86809e830e6c1cc8e569d6322b402e805b003e004c32e84bf048e23a443c810b01f63d047788d8103fa3b8c1928eb09e83076c7a0506f81f6125260dc27d183541a6892905f8e8a409e136830a9d0716cc7418df788ba37da7efc05f00ba37c47ef81f7201d3a0e2d985b91d053ace13688a89bef22ec0ed89529b5713146d584bf1bee38c47598f051f43016c7cfcdc31ec33b1c08f8f269d67131405a8dab1bee02a4718846f1d651c2638481dc9d6719fc7594f05803e004c0854df7816a02cc28a8683097e12b47828df70cfe19f44b38c9900be0174011801306f637347e88fc91f42409c2b78f419cfe23d2782c0b3097e12b4054801f002606a44b38f051e82042c77e4f4180b6388c788c11f1e9d3c1633f82c91f3d36ae25f8daa9c6302cc05481a905c6068a6d5c4c51b56259c8414df7816a02a42378fb69b57197402f805b097218fc02e867f0b2e36ac6fb801f0026042c6e78e311ddf047c7694dab9bee02cc054805f003e004c0d483150592042c7828e451cae36ac7774f0580be38c408f8f051e3a3c4414c8eef8ade22fa718c05b03ea3d826d5c05b1b560a647184df780ba016c00f80131bee3d0408f810b1ddd25de4bb87a4a0b7197412350558bd21a82821c2ed223e40ee183874d101131f61728c7ca063449414750279f860e8c7e85011851e3f3e88187a89f4715bc6c04f9f80be017473f8f9f1c86394c6fa856f0b5e23d27cfc05d00ce22b447a81db206a07f480983251d653e266df81f31b813e0605482769ecf07d40fe8f9a9e8713cc34d4f2180ba3b5476081f51af93c7e7ba92289d6701746e68fa103ea3f42750c05f1f653a160f881ed1fdd3a0e45681db11e939fe02f805d1cf7150c2cb4967816a02a42374111818205dc0a184d30bca04444b34e1389e605ba6dbd0e9071d112e225838e99b3161489f4cd39f5607c47d14c93816e02b40d44c8f815a17f2640c34d07b5259e06c8143025d251689781e08fe705cc3f9493d890a0d64322493582f2045a494c4f107aa3142492c37900961592486cc830cdd241e64088b891fb1eec3cc481b91fa206c07d882c91fb03dc07a88828f2701740f180270171052626b8793029123ce328866891df11ec475c6650c89231e35690ee917b18943138f88917313e429d48b58906138c67184b89163173428288b10c5218942e091570d4122c628285cd19e21352142c543050922ae2b0855f009e336244bc5d7010622463ec877b07ed135628284d48f8322ac3e048738bc214fc2e0485f85ca177404c8248909f0d941b8803087930bb418441ff879207fc427485d865e098c309484f80fa) (q (ReplayFast.packedGroup 6 0x35c1c88ddf08a6259c7214453a21e017c02d8da5062a38ac0bc805d1be20c9470882510532383c063845323361ae40358db502a235ca6efc05f0a6a016c6d285271c8a05ec6ef8e0f033e0b4a707c05d00be37c402d8da5016602a400f85090342068c7228325062a14d47088e2b1c86031c21586b9026e36d2701c023002613d48b64ddf80be390c2938e45085614dc297805d1be21cfc1c880b3015201440118013004219fc2638c131dbe0dec34d83e5064206840a0815f05ca35cc108806b007203040438e051b4720843664111808204426c7c013004209040e94d898abe0aae31f84a285370e4405a80a9055611bc14d449789f60cb623d84a28537125c14d805f065a387c70e83931c450cb614d8497065a304a6bdc05f1aef371c6e683931b91304e02f83451c6e390c1cf8e46868b361c71f83931ca50cb6196850100b6125c14d8d7b05560e4402f867f21be12641a24741872637d236ccd77072635c2285ce0f07263852155c49705360cb4059805f00b6014401087411d96363c285873f1c6e37246d28d8b0a6a1b640bd8e43055610ac6b9803d01820fc486a8e1104a2064c10a821904223812285cd8f0166016c609850b1b12368c6e3817b0a6a1b646c38e3b055638fc6b880c11c0600ec2ac8dde8a173b7429a8d7d072a142c6e848118a02204276ec33b0726304c21a8d8f016a02cc0288d7b1b1a37340bd86d9055635dc86a8e150d3a47641c2856922b11a760358251017e1b8a155c2ab229a08cc34e4ecb892e0a6c02f8e1f1c3a370c1c985351c45365602f805d0cc2165a6c7c01f002614b427a84f9020e35ea6c6c05b1b460e4c6d44d87873245ca6bdcf611b1d304e280805f00b6450a408c68f0d2a204429d49099a1218423a0c49700ba24246c044978e820e8c24b832d0a020e446bd8d870a6a017c7668fb318263f2a6c3cf6d1af71d041d183a1092e0cb4280839100be41e47878c13212d1b668bd86d8982719fc02f805b003e004c08584990b76198425c4811816a02a44084c0f844202223a0c497001e0a6c196805f20e23c1c3a08c0f1f8245ec29785370d36017c02e9029229e07c482e4c0f80be423421580c51b22017c02e902900b63d4c05980a90352068c18a814f1f151d061c880b5015211bc02f829b092e14d47e046cf8a86157a24bc49707360e5c14d8c0f092e0e5c14d85351d96242424bc49707360e5c007829b0722304c3a080b30152259c7e1917b23061b3c0d44c138722017c8794c0f92123c2a3a0c9671e15142e280874100be016c33084b909323c1224bc39b072e0a6c1c88497016a02a42358f0a892f0cb4280850b07360e5c14d839100be016c24b90750cfe24242668499097219843a0c67f1825125e05a80a9092d142e1ce839b072e0a6c1c880b501523c348488497921211a214dc391016a02a40118013181e0a6c1bd84a1092e1d041cd839d0a163c6a3a0c3910046004c1bd84a1016a02a48548d8f0a1733bc234449780260e44011829b1df219fc1bd8497065a140402f805b068b12e433282ce8537007c009914105360d140338d8f0a6a35f222fd14f1af50d1614d8c0f1df20e441a2839d08be1c3c1c889670a163bd48a787411af73e0417dc32705f51d0624e90de8a1701740f88eec88bf02d40549146868b02d4054834485370cb460784351df20e441cd83991b260dcc14d851721bd0a6e285855b1afe117c14d450b80d601c46af84051b190a6e02e8d81035e0a6c02d8d7b02f601448d686e323da1d042858d9503ba07ac14c8d832326361a6cac0b50ad217a42fe8d94981f017c8af8c0f1e1e017c6c583a51e260174774855b03da3b728c9c3131f0115de2f485768d8f1b1c337519180be016c31f86330971463e2f482ed1a55457e7b68c0f00be14d476643a7a2be0e9a8c3c72505253be677c91871e093be677c8391016a02a423785351f41461e77c8391230d463629a8966a30f02d405484bb08dd3be602f91870942361477c839b1df9461e8c38c0f1df9461e8c6839b230d463602f8c0f1df1461e7828d84a30b190c31b84b8a30702cc054815d0345449e3349127051d458e05a8023254e458c0524f1d816a02a478e518184c607c47ef517f9a2a13728bdc01f0026056c082516d89ee0dea8a4cf1907d13cd6010821504223cd46b282171ad1432e6a28f8e9e6b08641108dd69e3b10342354e038852014478e8e0300de095c3b486cd016a02a401180130bb2176c2ac809f07ba377c6b88e39043a0fac0444f1d8042176c1084f19816a008c95381288687392c1f68d76865b0cb448483429ddf3cd49144edf8046004c2ec837a9d6f3edc1cd8fb29b233f041cd8fc2981f1284782490989763c12408c5d908d50d0e033916d102224244a984c912ba16941968391016a02a46c88343181d364648484c918270e442dd490989920cb41c8924922da0cb44088c1300ce13241c884cd093e36444b389091c75364602f86611022019c02e83930a86166c2ef917a9827019c264895d072202d405483430b56303e71f839308de394a408c81109920e44266481180ce0cb4408916d0992017c4ae83910b56391c24f80b5015211bc721890988ae24242ec801f002600848aa81d321ba0412408d149065915ee313828e86870e44924432d865a017c0338d8a865b0e4405a80a90686) (ReplayFast.packedGroup 6 0x8c0d583dd00190a5e71e83931ca1003614d8453008200440d583851af614bc29b8c1301ae12ec17b855d052e0034332881b033e1f5a14bc43502f61d0434d85f50642142c70882510db20b3403580bf23c10036229843502f600446bd87410082014486a850b04a2155c36c806b017e1a748ec86b708a600443a0817b0536035c21a8041070a466c14b8d7b0a4e46446c382f700be01740288a5d0b3615d469c896f1856003235bc0b50bf5155e054801319f106ae1c28d7b0a5e15740d5440382a202720d5c5d90a6e1a6c0d583211c210d166b18d2d08050bde1c8867f068a11448c682f7072a371a1c2c0ef072202d405980a9070a133423d84a309fa13ec0d184691af50e161c8867f097e13241a2850108a246446ca8556802301041c2801108a60a6c35b829b023e0e4402083850ab64634008805d1bea378c86a81eb1c291ffe24e90ee8dbf11d424746b78cfe0e4406b80b50152047c6e68f1d0dbe1ae46b18dc11a5a100c266837308d1100e02e8dbf04a201ac2ae8da30a4a373c0bd843523360a5414c8ea11b890e1600883910082114c14d80b50152047c17b880b097e0e142018dcd06e612ec2344403872201748c68df50ade45f21c2c11f0722202c06b85690d6e216478e84031b9a392c2178341097601746fa910f062a0e14717875d02f20a643ff46b7816a02a435b8db9104121661c8811f101612742ae869b016a02a425d8e31104311bc6e6480ba1c6155a35bc5330a6e37322aed16307bd155e02e82f70aae15bc6fa918d1b7d155e49580fb11250bde729918d1ba100fe3d385208023114c1cc839b0722010401f801105ee0f7c7588d631b4a117c6e0805d1b7e156c0f58dbc85ef02cc05480230026458c0d18e311b720bdc1bd849d0d36155c2ed809f1af10bde8b1815389fe1ada008c03f08a60e641cd839100820a6c701801122c614dc2ae81531af23ba420b819f1c21054e2ad85570cfe458c21480b30152017434d85f50642068470882e502a6359c6b582cd1e6a35840638251052a202c17b455d8a6e01041c88e0308a60e641cd802300260dec26388210aba35e2410d1630152004c774809f033e176c708455d8082458c229839b00ba156c2ab869b0bea0c847088d671aca07ac6b540118046004c677839b1ac6101402e80111b7d00fe229829b008200fc41084bb093a21648b1910f1c6236e4192869b07320e6c02e85570aba348e6fc8e1703d6379242cc49d07360f7c758867f1ba6155c69188589ba7114487f48218536114c020803f06e6100c4108023016a4a9c14d8453008200fc24e839b097e348c34d88591b730ca4887485980f63ac42ad845f1b7a09346e0822110c2115442c4d23873601747188dbf1d62156c2fa8db91b79100e05a802308060f72410c29b08a6010425d803e8beb0bec169403f818200e403d839b0722035c05a805d0046004c1bd8edf007e4a9c20085f5104219fc2ad8d231b7e36f422f8db983d63702691c023016a4a9c1f280b3015214dc2938d23064206840a08153010e0b343688295232a1fcc08b817b1b7120861c8839b1dbe008c05a807b007e4a9c009837b080217d41f280c100d60e6421480b30152017402880211d6237e429b85271a463d04190817b03420504172808704221b344108e088beb0e44266867f0cfa3ac4718869a807f0e4476f802300260dec22880b3015200fc86d84ff099a068c33f8eb0807f008c009837b1dbe107a008c42901ae02d40288dcb1d6201c41a0855b1b7a00fc0d7801123b234e41c285f51ba5340668085209b4714b4299869a94bb39541c98e408e8301743a08dee8d733c6405a80a91852453c23786b904e922ee78c8391016a02a4614914f08de14b417d4677861614843d6874a868f190c1634041853603bc7d084530722016c0208d9f0736463478840418536047c020829b01de3e8422983911c3a0e4c8c68e228083010414d811f01de3e8416b8453072202cc054918d1c4610a48598347101e068470185370a4e38940bd88bb07ca19dc877814100ba37b4028802102be0b946b682110182021c6d18dfe9177008c0098cee868f017414d811f1bda0e440778fa1231a388c52e8ddb035e42cc02080230026377c1a3837b093a155c45d4ddf8536047c1c882d701de3e848c68e2314ba376c02e8ded1c06377c61a81eb1c15377e25d8ede868f0a6c08f83e50cee035c0778fa108a602cc05480510346050427f88bb082e100c6b68e210182021c1a0834694bb0a6c08f855b216522ee02e829b023e37b40778fa105ae016c71888bb0d35010602e829b023e37b40778fa105ae0e4405980a900b600e4020803f1ada38746ed8da514ba1b7c4a8869b1c4614dc0d488bb863a0af470d829911751b7e05a80a90dbd36960118013082a369235cc52d118d114e14d805b00be1ae47a6811f08a51ae61c88e830536114c6ef8e45231a3b742ad86b89dd302cc05480130342068c04d809d0a5e105c4634edd823e017c02d8f59074a3d6a196c4fd06593a0e229829b1bbe3b7408f805f00b63a0c7ac4edd87224632765cecb07420e8c84b4ecba11a0e948474e45864a3e02708c0b30152443c0d0852f0a6e383e0af869a9bbf0a6c22980ef1e55369624e837a92cf13c420f46b9a302017c7ef81ed1fe5114e02f829b1c3e372402f805b1b4a)))) (q (q (ReplayFast.packedGroup 6 0x41c48ab90eea21f03ec71750e38e4a438a884c1e10b2d43ce3288f60a1df17b432a86a09a9311d46a450e38c4e0a3286fc0fb1dbd4376064809a9f0b3e1424a50db8f461f72657c5670ac20ddc6574f11a0763c4285cc663058542ce3a682669d2319947484d498c9235226d7cdaf21551bce3c886f3024542c62628aa2a153193c7b040a3808e028a851c27d0519423e8c38684a11b1f643dd90718a7e17b42e0505d8ba2173c507505581fe3b7a814c00d11593f7e023809c9f17098c1224edf917a3b7a7c0c483198d1c7e176871e9edb04946424f6781fe32a665484929ec3192c6364ee99dd22b6a7afc35308860f726d7c27d1b5d3d6e2a18f598cc219127abc43b08dd38be71791109ea74a9421d842294bb01e4018810514b93d3605b83009e8f1ccc633c64f18cd3d06170892c9e7f11742904f3b801a240a47fc00d11fd234600688d09e6b0bb46414f2fa2aa159a795c0b702393ca601582129e1f02dc7874c71824a31c2792c02d0036042a479c8f315ad3c8e22e85af0c213c7613e82909e3703ec147466d8c9e19b278cc6a90d35219e43391108cdb03ec3364f138f661f2a788c65705da1a8a1acc35925493566068816a998b19842cd48fd8c96356245dc4471e1d187e45d861d0c3e171c47e84da91771fbc6629107117507161ac834d0abd06de0e281b70ac13c3e109802f2549391655a8e4515753c362cf8d9b9c96366c4014f078b3e23ca77cc5ab0cd13bd61b682849ddb061c07281389dd30bb45404edfa2223b763ef8cd3a24a1e246694eb18c5a1242750c0d108dd1c7e38f8f8e9d0703ec2484e459c8a2afa72ac5b30a863902367c5b30d9d335e66b84929ca319fc6e14e4b8caa4152722c8b1156d390632d85909c7b17a45eb4e31a2060a4a717c5990fbd135623a84d49bc703fc6f14e11890e1912704c47518ca44242474e038c7e04640764def8232379624380ec9ba7374c5fe4de39f1e377e673830a9ba714145f84dcd8042084a6e2c52108e311c43374db998e244543d04bdb8bc22f6a6d4c5210c1a0c2a68acd152221172629f85ed0b9136962f1913a9907320c8554da386ee36760e885649b3748d426e4d998e66365e881828e9b1f191c3248abc9b1b17a46954d8782fe02e2315c62b05bd35ee17591f49af31ebc3ef84dc9ac7003443c4d618c9e3b6a63bccbb0b9a31da69cc26d19b9209e00688268f7f1efc65d4d2d892a3dd41494d07801a23a267cc52110c6051a678c0ab042600ac09b4cefa43e1a8a669c491195318b41474ca18c9e31b23e3c7c70cdd327e62684b88aef19542bb4c959ece334a3f5c17b0fd51576228855c8ffb033c3fe4c0f8076303a648c39d1b0d22c62f188b08fdb173467845e58182179212dc25b0fd90d1621383448537062c14d4c6b89fe4372439c5cd10e53106176911e9857039462047e3817a1f8a3e4c00f0f910fd6036868300e232848788c9f00de32546048c9122e232a431c863107e92566341813d005a45a405b92a5031202923bcc0210426007c05991312312016c38c834901b6017c39f80230d0602d49528065085e452402e873b04a205cc05291c5239647841814233881208cc3bc8959013d304e0f483dd08fa29761a684a292b3006410848bb8c52136a42cc06d00de31c23bcc0ad042200bc1ee43f58aea166c16e422990b21de411488bb0b9631ac1fa89588ef31dec3bc48fb8c961f623bcc64b0b961f621fac2291176172c25d892f07ea130447d43f580e201ac22b835f07ea1de43c5906e9173067c45c42298b9622ec114807100de297465d85db10dd29762e5864b18ed08a6325807100de1714038806b00de42e411486090fb21dec1fa48bb8c96172c038806f0bb2245463b8cbb123d226e85c822890b321642ed826910991df63be87d290b3226c2ed884d0b9601c4035806f04521c543d98cbb114d20863e68612902306d40f2480b8c82165a3ffc6191a1219ba3ebc64305851d0618a8d068323064428a46d98096043235cd081211216fc823469d8baa295a2aec39b1d95155e2998b930bc22e5a299c5e90bc62e3a296c6630a861642292c47d09c9142e0c5889488bf0304216819288a7152c01843858c9e42c43504345867a0f9c1e542f78afe112a14dc44522950a5e3308590835717a435188030e561edc14e862b0af101060d188c70341003602d800d0e3201042298391052e0a6c17b8d97231a36e40d58da921461ffc86f42f780b61c641c880b50152008c009839b073a0bdc23481ab1e5e3d7c1bd8db90ffd0bde1c8839707360bdc05980a900b613fc1a281a31e5d0d1602d918d08163ca217bc391016a02a4237839d0736016c38c805d03563cfc7af855b08be3cec0f58f4685370a5c718805b001a114c6cb8e3100b60e6c7b68f2e852f003414b829b0a6a016c1c8805d1e461ae40f88f2485370a5c29a805b001a365a14bc00d052e016c6d490a308a606ac14d855b1b310a6e02d800d052e0e44020871908a606ac701845f1b3a01740f58d9a852f114c00681ab00b60e6c1ce8f5f00b6156c79d805b00ba07b479f41ab80b636341cb839b1ead004627d84a2801b0a6c08f80110536035c0208453072215741c2800d0a6a14cc292852d1b9e22ec8c88dc1102206ac6c78564835714d41a2400d88a6004414d8041070a35ec2938297016a) (ReplayFast.packedGroup 6 0x4b6c97052ad80ea01cc05380af25594c963218cb0a64718d431b80eca64315141b5855e98a313cc628437b8ace15842a2837aa63f45bc05252af8c8218cc1604d5389e6354a2c5c58b0c89314e171819f18a5314695784e918a2062c05c531d8cc6165a240c47d090243ea98dc3e101494c662a381cf0ac106de0db8212a62f05fc87d5315851243ea6a9cd5325de00c2979d2f316cd491e80b81ed1c351e5e332924689ab1e5c26a4227840e089a989c50f19091f1e2d887c6a33f467c1f4531184fe4c22987c36b08fe128a986c2050ce938463308e10a617060c61e81a890af019c42b51c3814e02bc8e152ff80f24bfa983c683260d4c2617582daa60f4b6c475529982664a62475c48311d5072e34d81cb02d5140e28184e6a60b081c16c525f8156497a89dc2e722754c0e027855e8bcb00f42f252658c8206e49325301831243ea630c02b18c147fe3bc816b02de01d497b80df23fe013405292ff869a00c297ec6471af14bee1f08545069a159297cc1db179d4b969728a18a5ef00bc015868321f6458405b92f5a54e02926c7c64b1b1d4bce1748b28a5e30bac1844eb79d6e370a977c4f3091604cc97791fb09d14bbe27992af09ca0f7409990e8a5db04c427252eb8cc64b6c32252d585d64b52961c1cd1b713a169618ddb1d0a3f6a974c1cd0f414b9e1758b4ca5cb081c56c52e387320e9470f52e18cca384296dc28725b54a7e02e929e9817012460552df854e191296ec4b509521912967c483255d4b0e96792c2a5b70a2401852d98c921e842e790e6a5af0b4c16b52b3a56646fa96ac2f115d94b4e22a8520a5a32edc1e38be88f1b173c3c652cf83ee07ac6f652cd9c4e415e82b81f120454b2e42792c98cca121c1448644a58f026474f4c738c9631ca962c2eb05b14b0e8068e851c154b06026810aa57f0bc457152bd8236331a95dcb570a0a2d6a401c72b10053c6627c8f18a57303840718644a56f16cc32d8596a5274a4c80681f51c154ad63249118a56706140b452b189fe312a957c4f309c50d6e242835aa55b06a40b252ab9f1a1372954c26d20854a8e1758d8ca543115c94a529f80b602cc17f82bca53b174c342529b811a05aa94cc48b09c94a562e98cdca52707cc0fe8deca51f174c76d4b6b88ba11645b5528d84da1f3a945c2cf035943f62f190fca1c3178c5cc43d3883e316c1e990e087fb0ff434d52898cc2164a943c00d10a931562238c54a50b0b2c3405231a4621fba940c7610f011b2e28086caa4ff14fc2e14f2ba4a23caa93ec6610c8a114e2a4845286cf0d9c25144d78c5a135a68ac64f1a2949ee2f185c292b712142a48f58852f190414b47cb92b61f2a788c2ed0bc63c4262ac07918a9486e2f1921a9e3709f478d5279824a05a293bc62509ad445e07d8eb18faa444c3c58eb084cf1d14133497792ee146a620cc41222e428a3a4c749060d49d6184927399ce0a3a938d1250dd949be29f86590bc249b60ed857887e70f1c1f9526b82d205ac022810aa4d309f47e6526781f63e12932c55f009e074a3a4c6c50e91497e05b8468a4b316b413687fea4af1924680525584da28aa859d0b30d09494622281e8a49b09a4309524986ba4552923c4850c89490621d81e8a47716b413487fea473178c8c4523384d61f3a918d10709ad48ae00c802b021544761af8455223a1b7a3cbc7970f161b7a913c45d16d14896024816ca443213c2af5137a26e0dea90fc26b0c250dc61b88562a43717845fd52158f163f1a906c27d01f6444a903c0fb201148062418644a3f711141ee50f98a8643e2650cca115b51d4613e91128d631ac43a851f98a86158a87cc389052d41761f586148f1b11d41e3835f08aa123c1f9877b0f19391687c91108baf41742eb8a1695532aa455a8abb078e39128fbc16902da032404f51f58bc618428f9c019005e0dea59ecb2f06be2cf2636c6850e4a0a343138c6c9aab11d46aa51ef976e0d7c5c651eb8baa19aa8f4c6570d45025627f85d9003602541bb8f528d3b173434e41ab8cae06aa363c6c70925478e13e86530539369e0398079014e02c46d351e18c5a40228efc64f0ca6194459151dd88b2117454c51db88b234028e9c53f0bc2170a8e8c5ab0b422b528e6c4590c21472e2d58aa2a393191c3e345d78bae2aba479c4dd11e5471e05380af035230c28e2c07500e605b28e1c1a902d5444e32591129e5743c40f48f2b097146fe0b4816d019206a27a9cf53084146ee1ad8030a36b0dcc8d8c34d07b946be3279008a357116488c4a6f878e22c2528ca6f0b9e17445284a6f94de175c5e051a7897e2fd28d2c4bf1785468e31284daa34317342ea8a5ea2c717348b1519da33a173c2e88a4ea33b29b42eb8bbe949b173452651998baa289a8cbc5f7210d465681d86a2a3270734146518d8a8e150c6db51899a16137277ac5d91de9242648484dca30f03bc8755183a1ca074a8c0c12509b545f62f185c10c461a8a8bdc5ab1af145ce0e690a29ec3194c7b051718f5e45b63a2830aa2c71754536515f84420a4a8acc34d07c129362e985d51499455e25f8c06a29f193c3298b26a297198c2a58644a293019c0914d978c8e365a335c6470cd5451e92091109b2f3d843ea86271b2d450e327865117794506277847d009e012c25151158ba21eba361c6c30cd143be131830aa0e3)) (q (ReplayFast.packedGroup 6 0x17e401381e3015e029c0398025002a01dc46c891326da13fc27d81a703a6043404080bf10c9244e2ec897891b3009c0f180b1014e11b400088d912ae244c13684591c29000600088cb1bf525e66d3836d2659000603b897900f240ac03980750ada15ac0008f7c92f325e42b6856b200d25e6825856f2015232e2b78e489033082c40c800291830b94618420980e601d46d58fa304112066053859d04ee37dc3c3420b80061674105852c902709240e9420b816217ea001c59d1bfa000a05fc07300ee01d405f88130ade38146f0820b1b15204e039807700ea37a46ea8d81041708746d58818800707fc75e800284133a3c76640bf9ae615bc6b34003800602bc181408180e601dc6b480811aca085c6b54081843208746ec400380f201cc034807700ea4e0c4608813119625f44708d4f1b6a0ba46d98e011ade38b47068da10412081c10580bf085e0d040b980db00060f8c35d83c70df2020409748c1a70616744608dd712f223626ebc0270a86196c88448c19c5623044bcc0b10bfe009c0f28dd726fd230605885ff12f223044b685e305da38d2715c0b10bf639526dac07700ea38147158db49baf15bc6eb483b907616a4414538380e601dc03e85db05c209226fec0a7003a02bc05885e70bf61652405c637101537ce03980771cca398410b8e669287255c4b68979128629bc4894dd7816217f401381e500f237cc03b8dd71bf615ac4b64dd79bd216fc6fd4d699ad2375c1108dfc9c570b547155381890613aa9bfce490ada37c2657c5d9195d4d062f19340a69700bc016828a98bf17642af42ab89f60dcc1558cc0919f173c3d744798496373423c43d5805a122462f934b09c50eb617280990bba04cc0988031075a233c42f43ad8bba4cfc1ea84e3075a107a6cec5db06f236729bec24b26f7032c04e53798a8e073c66053778b9a3b6a798c2eb1e624bc26a2c6531a8a428a9bac40f18b9315e060920707d6315a9b9c9e901f626929b8c0fb15a94b8632b82f1226949b632c926ca05f408c7a8829920d940b63d1871aa02b08147c54c3f85ca30fa285c50b09c5403e2ed85609fc74b840184e9d889a3462364c2f10ca6169c69586c909b934ae0ed8d2a9a47348c74e81f103da3fda74ecfe303ee4052000d02d205e403c0008e9c982f19f460b536f8d0613bc34d536d8d2a1a64124536ba5ea0d34052536985e20a0416c53679f22446c86c53658bb2159a071c0df01c6139293bc4fd09452d86833856f202d2ba65b082f115d120162e688050f7617048be861d2265201640287d90c361a8a84ac505215e441c93b86a0a06719243d7502ba12a40ac2b59032a12b15bc2b6909492bb257430c53638baa33722f3c5e701714d862ed88c6a6bf079c0f182b1225d4d7606d812ea6b70b8c0b553599a7608429abd2b902094d564ac8348a6a70d042178380a6a302ac05b846aa69f10ec8d8534d85020b6a9a5c18b026d1d563aa86d6a69327544e68505139549162a19244a68f06f40f0503b9b1a09b481d47f787761fda9a2c34d23f50a8602a805705414c66341869aa27715241c5859690bb0b9c3e6885c90c320e41738860874f0e9c33450578bc644ec19982632311383e02792fe879f4a4c82b43cb8aea15b483d408b82fe04da002c1611c1d000e1a0842f00b201c40b986e3224204fc8e083cb0256022a000c5bf04aa10cc1f580050432000c00083cd041a1c4c3b8400587d608642df80c70866001404486cd0e9e04ac1e752b7a25e0792903c42f06820dfa188c31d06221a6a7ebc17b022d3cc67eb87448a4b13bc2924dcf80b6373c769811f1e6142462e987c09faf48447734f0381fe3e3a773c27f05b534ae140829c9a1304949094971872e42424b7c4fd2201258e4b1896f0cba12f447f496f8cca258c4b7800d0c9a12f4456827d12e2342424b80ef201134264b1800d097a23942e989630cca25bc25e800d1ec222b24b8c00d097a199445683731ec2174c472496f897a358a4b1c6610cca19744b1896f113e24c400f8013021603ec46489850166017c02e830324520bc438d8ee71e0642bc2ba8d2a92c71984332865d016601744b18871114a224c18182f1059e25c24b1c66512c6437c45949638c9a19844b191110fbe449478d892a92c709f42cf8963126e17a47eb49638c9a481a4aecd090cd1254e08f8dd0924f017402d88f18c8218cc16148339bda15d470f46b78d6e20ca447c54300be017495b486184c60cba419c83312ba003426288f090674c644a989630ca244443ef9125001a23c42f4934110c2223c91487a101f603bc07a81c9124e20cc1b784fd2687176c1558564a68316b413485d523114c6602e805f0b2a00342da88f0a6270dbc14252b19a76084a94cc58d03c545b604c92b091731ab445c4da38bba368a660c5d91981303e05f8c0ea2bf13b49894ddf89e64a6268ec5db26310f0e03883c299730b8c65c441d8772347220dc41d0d2a106a111c22322bd34fe6ef92288447088c69f916ca2bf1ebc3ea87452206457c185533f84de02e299ec0f524514cee07f9228a67344b4882d10524514cde13f933581ea4022885c47501ee1244885912ca4e749cc97853338b9a174c5df53318426092a997c505223d470e03a807323854cb6039807908414cae03a807909d14ca66718c3308314c9e08c82c2a5c3) (q (ReplayFast.packedGroup 6 0x3b2224c58f0892398a577c313060111260c68e5b08920a647358449052a002c181458f9bd611260c68e5b0b1603542c784250892110c21e8e751ce239cc0bd80711b4e466a2c7cdfd1ce6163c72f8d0515dd37f66c58da7005a163c1c78569090e063472d858b01aa30e40bd842b233601b40038e5d1cc603a42c4458f9abe37f473383b70b1d37f600f8025001637ce6b480b89bd700ac0ee4de5851237922c7c1fd1ced06362c78e631bd639ac6af81f11cd206347334deb81ca39746f4c02b05aa35aa6f0d2a507ba13c42724dd9984a399a6ebc01f004a002c05d8da7017211047394d6b842639922c7ccf31ad516262c4858f0c8937566828e5e9b6f00ac0f14d6b805607822c5cdb7005607846db858b1cf20984384458b9b6e00ac1098e6504b239ac0f18d6b1acd161e2c3858a9b6f398c12b8f291cc936d621682612359348e6918e5e9a7b34f492e4db38ad20e0a005ce5f0016398c6af81f11cd243547334da7818a357a6d0c393055933fe0618d5e8e13325473546eb8b0a078a005cd5f0dd6396c3848e791cd2002c6d046eb9b4e0a546af870900ce39e472f8da102fe06140da913f19fe39d494c85691cde3f5c21a86ea9b4f07840da8d5f0e1239e46d0ce6103f648b473b46eb8dd647641c14d8b895639d2384ce5f1cd21c2473b80b70156435473386091ce635ce1de8aee8e1302ac30390d31ccd08b6116827483bb0a540f0400b855e11da004c17900aa0a6400391ad233647b400581dc800f001c00487089adf396c15c8e6a9ad7357c2c081fb1ced35a60678e5e82cf05ec0bb8e5b1cba059c72f42b38cc60acc2c486449acf39a43ca8e6099ef01bc12c91ac86a30d4467b4d658c12399a6a7c1f71abd34f61898e68837f30e40e081bf1321348e92e83251cd1343e3078e669a1b0e6c6af4cf3855e39a264ac2a91cd130960f88d5e96470fe49a74ae98c1239e251accbf1dcd28a62da85db22a9287657482e9164528461758ae8932312c425386449317262c50e82f11469262e17582e91451262696a92f292f32d344e280ff1529258696d8cb092af255c4c880fb1315255e07a80f71421253627992ec91ef343c78548e191c23c541f68e7291c30fc41f38e708e170cec679410d809a043212dc43704b615d438548d983de3ffc81181ed1c4d07be46c81f503de376a46ccfdb03f637b2298c531118523064f280fb1341223694992cc910332547c48dd090cb03ec07b89a6907707bc0fa8de683e703a409b40819a4620ec04081f31a4620ec0408dd890af2c4c1748b4e9077348c0fc81fb03de37aa0f9c1f31ba9207e4a086de90270e6c1c98e3e8f0f11ec7ac46db85020ba469e45f188b214822f3c0ff2225088e2ec822289d711d407b8490879f223440f8881113a0f1c03c807300ea17c47b7438181ea365a111c4fb06e64cb2013c27f1f9900062d68001004e088c4a6807900ea129c25584ea8447009c409884500e601d4451864b04fe0e040b28c31118203bc171886d11c249d411183ce8703009c451864b1076179c131838110da17443ec86db039a089a1c0c64b004e16743c383811f4a150c2ed92428bcf009c4098845015e029c2f381a905c6228c13f864b00e601dc42b885f26da090c99991c5039203bc61248579076009c05785e71146133c0588515004e179c43682070ba2192c4b080771312141488c860f207d20ee013897c9027133c01385e712c202c405780a700e6009400a80750282068c4c485150a0a3a547b98143020a3b4a281c683016202bc03c80750a05009e0008029004a00540138813098a36da409c5e7014e204c00a80af107606a4039807502ca009425f810a90531a4434991c2902712fc409481980e601dc34786930495204e00a8025020e20ec05780a70bce069c414865b00e601dc013859d110e219442b86810d1e1a4c13b88131031215e41d80a704ee20ec16585e7002a00940838887014e1c3c05781a70002129c74882a51afa07d40fe8ee2903301cc03b82431afa215c40c8df290cb02bc05381a700ee3b0a41dc59d1bee00dc1e248298712000240cc21d04323b622f3c4c30bcd17e62ee90c68bcf1e1c00083890b5e24021e7c07300ee01d474082d51d150e062e6897c8413175468640bf823e3bda00ec27f24e5000e2ce839d1d95000600080a7000602fc1e7801d04ee3fa200ec01d017e029c13881fb03fa014c03c807300d2005403b802700ea074c1048fef1fea3ddc7f98e971fce078c15782a9085e0d041ce80bd0ad23cdc7f8838102e6096435f43cf83f607f400e865f017e029c00a8077004e01d42ce86930d020f3c13881d304123ddc7f382a905aa3fc21e7c1fd015e029c0398025002a01d4172810503420f3c11a85e7103e3b1474681431ed1179e0fe85e7002a009408280f51d890f3e05780a703420054012810503f601cc03a83cf103e3a247b281431d7d0f3e0fd83cf0bcf019c2628828879f00540128105041703d475f401d817e0b2c00e4209814e0054013827103a6020200ec01d015e02c405385e7017e16740538277079d02fe2ce8df7006e0f140ff408183ea07f40fd8fd8800725f400081fb0b9a18bc45140018416009c0f18819000602c40398025002a01d42fc87870102132c263810b017e000429a8165041220ea05fc5af11ed02062ce8df70162) (ReplayFast.packedGroup 6 0x20fc7aa48c1918203dc07a8ab881430324050441b884613c4952841a996710c46814bbd82d601140b448c58096011c0b641a7814e02bc0d347c7840e1b8a16cc5c31e5a0b622d2c55f0a8a3d4a285c50b1aa114c6659912c89b70324022809c827313bc27d84db0b4a469409c83c7234d04e627d84db234a343c24e849f09de13d425f8c01097a2e6422a813921da07a42988f1501ea2b7209ccb990f8e04e40f447c79732019c6e54139816e02b487883e1087600b400d8ed11f863f2409c809d072e36aa2d2d15709b7343c27784fb09ea136c5ff8bc117e616943d386ff118a44b22d2d2d3097a2e5a26dcd0f09de127427d84f50d2a136c96887c7175e12f45b985a50cde1f7c3f386ff0f5a146c26984fb028e03d455947c7878e173c27783811591136e68784db09f61f1c25e85cf07022a9a3e3c4bd16e5136e3e385cd093a13ec2778baf0c8e1a542d287e10cd61e6c312812b09b516962ce85a50abe150c5de47c78b9e191c3e34d0f940e343c25e89d49a1f12fc504864709f6277c2e787c69a1b4b5459449778a0a25da226c63108991c2e3858d0d1b8207b47cd4d0d83ee07ac6df470b9f2e36f40f88f948d7f1c2c21b86be9a0b30ec2b1483b8c9643221bac3752072400c0f68e5886eb20ec6fd81fb1fc900461ba801086e3150c2da837099ff03d469f4cf385ca05a22a4c549071616422bdc64f17d2193c564864f0b5a19bc3ef912509762f3407d857a8e931d243094cd981ea444a65bc34d25493256016801b020930f607b80fb133d30e661289e101ea2ad2612c0f701f62672606ca6708b2293a577c3b70b0a338a0b3c1671d4a3a6410b8ea295d31a3c34b832e926b3d3c77e811f1c451fae0c590fa8f2b1ab41718cb68f27167c569435180ba0d423b7c0d321ad1c2613e93348dd703fc78f84948dc717348e9458f8bc21684308458b8bb6159225ad0e722e511ae1039368880b033404d43b58bba4b1a1c1c6410c660afa158c42b02fa1da20eec1091f3d06fe2029158837b0b8c199416782ce410410e8ff682cf088410c8fec801710146a040079cbe059c0678e67000e094c73582511cc6353c6b34007800e059c6ea800b1cde10ac6c5400b9a0a059a003c0071cd2397c18a8c3d02cd001e0b3800b000e357c0fb81f1037a39840da8e62837b357c0f881e11cc5001e73581dd1cc6059c003800b9ad2399a003c00700de39940b38dd51abe07f473b81bf1a85001e0058e5b02f2059c05d8d5f00a646b43af82b11a46001c7338e6d03fa07dc73b8e6119b244fc737856903790ac66ea8166800f357c0b380a9014e001c61c8d231cce39a415282b106a207dc7304351836a0d4212ac4c505a5002e0b38d691cce0e0c003800b19e604720b3c1671cc607766af81f108d5059e02e846b19fe357c029800b02ce39cc8c58e7100e20ed4737842f068207f40fb81dd1cc239a473c913f0f2a11dc15782550ad239ac72d8179219d0ed60b38e7300ba002c21e80b90052000473b8585076a30ca0b3c46b04c6059c6878e7682cf11ac0b381bf8b022ba20b3c1bf1cde11ac131800b1aca078c0b3879288d7348c73340d588d60354237844d8bba231a127d12f03c506f621483931819059e73c84471ce2113473a8d0d068201c402c8da7084a06f4732824f0ede059c0bd817d1add06fe0df86ea8893047425484b525bd077673b8e5f031b03442208d7281ab11ac27b846e8013034c9044007889239bc2c78e5d000e10d421784291cea39c473984df219a397a003c0091cf2035473180071cea007c0128e5f1d3a3762004ce5f000e39d43718e67031a396c06a8e6303ba162c2248e6f0aea0022371c0d50707309473140d58dc61124737818d1cb603540158d5f073636dc2b483830eba1ba40f08295126a1c22371c0071cea007c0128e7306c2397a0eec01f004a002c05d8da7017210fc73940078056001c73181dd000e398c0c68e5b02f6162c06a86e3233601bc6048e648dc700ac3f5856903c5001e0c68e5b000e0a645778e6a800f112473786e31cf215d40c68e5b02f6162c06a87eb000e466a577cc251cce002c14a8aee8013002469e8e6a8dc73094733818d1cb605ec2c580d50016375c371919b052a37aa371c02b00de35aa2c7c0250b1e399c00f800b19fe1b8c05c84491cde3254682c4291ba932566f48e6b0016494c036818d1cb605cc2c78e6719fe34122c7c58f1cf2007c012800b1bae37cc371c58f1cf2063472d817300da112473780550b16109422384410dc639c473991d9068234341bf458f889239bc2c78e630aea063472d800b192a379467f87eb1cce37ae14c8e6b15df2bbc7344de58b1e398c6ec818d1cb6163c7318de51cd20a647358c9500162bba6f2c4491bfa39ba64ac4491cde10dc2c78e630aea063472d817300da162c06a829523361fae2248e6f031a396c06a801f004a002c05d8da7017239cc21f843b1cea1fac738458f824a163c0c6802b1bca07922c7c02b0b1e32540f0458f831a0494991802b0b1e369c67f8e731cce0784614828905820c9472f458f8b1e39dc2c08deb089239bc73c8dfd886e063472d806d02e6341606a858b2335163e2248e6f003e0094005858f084a10a46ea80b88b1f063422481250b3a163c6eb8e5b02e601b402a858b07c61ba46f587f28b1f4c8c14b85910c7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc64344db82b2136a0c3c18722a12a8e31886390bee086c2cb4a93819a4dd2540c48318a1285e17093309347192c63649778b9a45f24b5c64921cd253600b92ee92531a348ff48eb8baa48ea44ec68311d522662a2918c8faf0a1c8a5435586960d5425147c1819231723b1c6470c962b1a201c0c9080519f60259122861f0c3c18d869a8c2f18d43eb44eb9e4e41e2238c36d08310756238851a828b07540a28adb15b22a4c1e9c5ad0cde369c3f441d589d62b6c3b185d30baa2abc50b81d5154616e47318ad30bee17a42d1867d211107561e98acd08ba075456985a115b617a40a28a930f8209b430b47c187a62b343d5c7d30f5a14820eac6870d1e05145498899113a16cc2a186cf1a3a368c1b48031090e4bac0ea4763a1620f4c566845d097e495c55d44eb87a62b342758aaf08b213ac55785d3097e2aec32483d31a022b32275c4c509d62a8c1e98acd08ba17640a28a930ec6285c863868315b62b1486c87939b4e1ec23b1caa30baa0f4c5668145152611742ec852124ae1eac55d86c506e6429436785a115a513ae26289a307a62b34551845d0a421e9c3c484bf157603dc275849119f22b14312812509e2321428087928d6325ac28d46a184da45c21d6c5410d610ea62f48f44828b0ea43508ad91cce1a8456c864715b613743ef81452092285a0a2c6a115b2366c0a289a305c60ea456d84dd0fce1eb43b18ac50906253496783d709fe13944948899113a177404c933f075a0744126476387a6335456646a1898a1aac0a289a3075213fc17183d3159a2a8c25f8abb0d420d742ec869b0d9e1a0c56985f715b62b1432a85e90a0a1e4c6ad46a187a62b3422e86ab09fe0b8c01f87890dbe2b142ec931887532abc1d48ad915b61a8428089770f251a8656d8aaf07522b641e98acd0d422b1428284c51546447425f8aba8d432abc1d48ad907a62b342e9814513464b3c1e084c5097e2a8c55d864906be1f021d4c5d30c8e32820a2cadb07522b64633814487531a841e98acd1a1613140a28aa30f5211743b183a88d430f4c56681450f4e1eac3d286c5215e319c56c8d0b1cbe2abc35089778caa195c5698e4915011a8637f83d3159a25dc3508ac50a0213c46428125028e03bc07b90eb1575342e2d790b098cf319c3d4414587a62b3428d85210a021414228845d08b22b145518aaf09e212f455d84c515b2193c68587df246a1bfc3c481449cd7078c89f85470ac11f2e1db82f68bbf17a43e541d595023ba47358adb0cae0f4c5668505158a1a0c24192370e8e1d0c91a872b215e1a8c8c785df15a619842a1864504f643dc0ea92890b3a16cc26e8ad89cd72a049548ada9cd3196c73d847722c9398e2e98ef5155d08062d381db0401366e2808adb0c9e1e4a685cef91e0e2a8c77a8ad2900f3f4433f8fb6870b177c1c2479395b60f4c566880715b21e4c2ce8d9b15a616d46854e5f8ba647323c9c80715b22b6c72f8ad30f26366a72fc80715b2198472f8e618a86482c2c84e5f87a62b341c48d0b8e522a8a403cadb1a162b4c72588070f5a0f4c56684c522522a8a685c4ab0a8616cc9058e40838f077c0e3471d85921e521e9c3d309862b6224ac12b24610f4e1e98ada889f342c33443d38b5a191c24a850109ba45fc3ef82e705d62a4c356871d033e06f46bc82e3033e13e424a88990b9617542e98e5f142e2abc341809907a6113c0b5471d8c8e1c7472f87ae9cb703bc93c46a98a86330224ac4950d522b6456d864f0d5a2a4c13691110fd21d3417a449595b6396c2618ad90c9e39842e585d50ba6285c55784f7098212ec55191cb15763be43ef87e50fd21e243b2874d1cd2398c24a4e69a18e1a0c0078ac507563e441ae80ef18d614d463e4e6195b639a42618ad91cd62a4c7308e6d0bb639ac54982e109f2067c1ef869a9cdb130c56c8e5b2476285a734c4c31cd139ae2618ad91cb6496272fc5d31cbe13dc55743a98bbe17a4569806707520df472a4e618e3a191c7358a170bb6231c27b8e611af139ae2ea92fc9cd316b456c4e67a3963bd43c94e638e3a397c8194e5b9cb6114456d8e63155e13dc29d84c309822b64551864f1df21f7c3f492350dfe1e243a681451346067c24ad2f11525051632480f71cca12447c88495142e11cc562835d0bba1394211812500f60512732c5d50fa9398e56d85d308ae2a8c2658d6115b139862e98aae9cbf172c2ea88c7142d1c764d1868312b21c740958ac49cbb076c8124e5b89762aea724c5b31bed38fe2e692389c7703fc24a4e398b46273a71ac0ff028d372e5508a871b9629d2716c5e30bd2300a715cc050bc2301a70ac4f10bb20f5c1b484209c1b11042374e0581d2022a700c7f5023915e629f85ed0af137f65a780ff138d1f2e3e586109be73d6c2dd4deb819e06a26f4d34b06ad37962d1926e9bb3013425090f50215375e12782c2947b130c51e4dd58ba6476a651c6491945372e176903a9b83194c3354dbf88b24a526dec659053936de14085ee9b5720246d3c74d25e1362e3d7874525e135ce7c68c9c9adf17b493f4d6b8c96445a35fc0590d7d35a67ed8ffb05323ce26b3c3bd08cd359608184a12375357e07a80fb1379353e2c081e69a7b0db49b24d23a256135e40082dba42248fc26b82da996f111465b4137826e04f40c584e29a1f38ec1f58e389a07) (ReplayFast.packedGroup 6 0x40cc3d392d2895b12fc13f864b0a22179c25645118c9635ac4eb91db13c508ee32e801705ca0b8434686930d2e215c25f8681098608ec28888370c5e072492248378c9240cc3a287a7106e1a1438289e715a24bc454749e78d3203dc28d8cf1028d20de4d392f1132d14460d284830a222a2c55f82eb130632d417e8e631d21144632584ad91fa1a143a680f513d64bc44de423b85ca12fc00b84c50cba1a6467c84c3116a140411d8d51078212b441b825d1ad6144241bc14520e220da256c4ad134e26c66b589ea895b12b455f8bd50c0b192c14144ad8c92038c11fc28315a108ee42b84c30cba1a641728cf9098a22d428984bf09061a340f98645095a08fc11d9365081e17dc17082e50c09259e76a8d7d03fa3b12302c1a502121812256c4df05ca1a6434b8c4b12ce15543b784ad21ad181630289539daa254c79946058c0a3ea43038fd28c0b183c3028fac915719243258a8a90af0b841728699097e33e4261867f021206947cf4837959620dc55c451193ce41c44f2425d84fe3362105c0ff1d61038e07f88fc802f005c26289b10a020b9407185d305c2082c12e8d090b3a22ac2888cbd167514462ce88ab20aa356a12ec20b002e26c428082e510ae199407185d309061a6499582e11a3a144412e4d0d8b9a2e8220dc6410512488212ecd5b04ba450c88887df224a106c99e8a888a231a3434b82851d2239fc144884e883734346cd8b6484170b9434c801710ae199424182e10d1a1a5c6bd836d083615943208cf90415106e00b836d0d1a1a6417283d513621444349869704820ef420d4d7b85c20b9442b89b10a26005c77a869909061a3434b8d991af635441fc855f19f21904332820b85a6082a6bdc6651af5366600b86990d1a1a4c34b836d1a7a09042114d7b989a07cc1698dd69ab726ec4ef8d9b13b934366cd8ab2802f26c428780e3002e1332684c9dd04bb2e8c55880ff04b932f61e98b6593be41545d248ab95122acc55882eb22fd082e7488dd6802f1a641728cf91362143c071848305c21a5c08481a5002e00b42a283d5026e32f4455401785ca038c08489b10a1e1404264869919f2215c33285d309064cac170868d0d261a5c00b92db260e30ec7488dd701da19fc09284df041607241208555084217340a28b411af62f02105c6970ace0d7417282e10b9a0694084814516ca082c4e186eb1695082e105801d140d082e1058ed503f635f200bc69905ca33e44d888570cca120c3468697002e074409b92451a1219046eb91fb0cfe0ddc9b24d0985c226c428782e5034a038c084869919f21a5c2b08cbd8cfe3e7a577c26d15db117433b49b190ae1994241869926560b943468697190a138c6268cc700be0d4c4d884c5116a3a4465e9244936326c4241869909c6215c1728c85189a331c1708aed15de0b4c15e4aed89061a6427182e5190a3134663835300be4cac346869715da3a448b28cbd83a24b6a576c4830d32138c1728c85189a331c22183530cca0b8434b838f1ab60b4c9574ae79e8e4c42539c68d0b120b1a4d8c699190a0b84653485781c60b941708a7315ce26c417482eb136e215c07f8edf1a1a130c08481a505963b1a4d8c2e501c62b9c13f8a7309061a6418487450e96449490887ad051e3b9c092915f09ca140428d8aed01fe27f495489b095db2f549548b0e95cf29cc17082e501c60bf45738a8505d62bb44ca8e6f14f12bb64ca8a79098604245764ae794e60ba46418a7305c20b9407182e905fa042457384c3134a2bb455e4ae785ca0b840d28a7305c20bf41748e7494e70b8417280e305fa2b9c54b8a73132e2a2c1788cbd152a130c7374cbd85c22b9c5398a970cae0bc434c8d15222214043ef8c8524223422576c2cd01ee3bda573c2e105ca038c2418699197a0b8417280e304fe366457689a915c6130c07f8ae71cee1404808851a9cef131432e82e10d320b9467c8693116a39ce2d992849b330b847398e7709862d9c96a8d989cef1a647398c85024a0b9407182e105fa069473b8b4f138e38d607d91051c6939de17082f11ceb0b2c7d74e7385ca038c08482e105fa143c0d282cb1ce60bc47d74e73834a2d3c07d8ec69b330b8407182e512f22bb413f8699190a04946cc934c997b32f44d4905515c532f632991111dde1f7c3ee8dfd242242bc1789213197a447a738cec70cfe3b52737c109034a03dc7644e678b9a0512678c5011ed920462c482c284bb2ac45a1801d1785096612e82592009038e071869905ca12fc25d8cf909420b8417281a505a63e7a256ccf10485038e24182e50d32128c4088633095a038a408c699097a0b9425f8483094633e44088e671cdb0b943468d9d26ad399e2a185ba90230b9417084830d1a1a5c2b3855f046a1dcc319854305a6375c408888c81c7367407181049cc70a8c17e4da19eea0a426cdc2eb1a29356e25c83b7075e157a699c18903e5342e54790c315a133e62578c4d190932f60928cbc994318dc31e8643256104de09b84e8990f03a409e43a78b560e9a636c45d08ae2e9a633c5d5243d15e632a8578827313f409c48138732204a1eac3d707a931462e6927a844f17441134529830a14a24a6c02b12992b6e0f88d3295b310bc7a54ad381a63832226c4f708992b362148da08a9319842a44ac5830247521b3c4fb06cd2aee330913a955f)) (q (ReplayFast.packedGroup 6 0x3ce346869905c20b9400b80e30cce03bc079841d059906263328c8722d23bb405b818b257a0624539838e859b069425e8d6308f6128c98790eb06f20b341e784d8859b069425e8a7d14ea29ec53b82cd132a11540958f6b1f6e497c8b4441d81e603bc00b82e505c21a64346841d109611ec25184bd261e0de42de88d109b203d44d445bd81ea209226cc47b25b623bc7488c3b0c4645a405b818b071e4af216fc2df0b7a211c26c484b85c210741728d5e8b7b16f45a548478a0a2d3a20ec0f5083920c62da9164886716d445a441d81c60b9421982e5002e20c420e80f30a1e211c42589b710ca19bc888859d0ca2280c45ac68d0d2e347414285432595219632387df0fce1fa43d787ad0e9a36a2418c3d313e918362a1858a8a1f14146cd441d8a1e03d420e865110ce194488887e70f5a43cc3068520883b0b9441380f301de199c32380e3002e1a6434684cd08f6128c98790eb06f221942a1841d0f0e20c496d89ae90cb27648ed85cf13fd107634c847b09460de498782e5104e0b8407181a5002e1a342a182d30f0e3e7c64384af09663dac7dc84d31f6a01e420e92eb1d6e26aa287c0e305ca03d4219c3d313f90a862e691c881fb11742d58dc481e7194c323801705c20a0442b843310ca0e4476d911126ee174c3ef87dd0f121c9c28782a101e603fc07e8a8d10ee2a2423a86df1dea36dc19f83ad1521219617080e310ae10cc329911126ee1f9c3d6850f01fe2a3c79f8a868a1f0b9417089c28867038c00b82e105ca215c32980ef0d323b6c2e9843308f622d44324433852a2d1c5a289bd0a1e10ca488c5cd1695143e95f85050a1d22d632991110fbe484414088b524264cd454b48b582564cd45464865937a33244dd485785d2320a41bc5cd20652046184924b09b91ac6563912d13491a9643289eb01ea2afa336c025020919362f185cd1e89188e3208e028c4317348894605825638d228fcd1d2441143e0958d2288672d6454b8b4f1bfa04d21c0c43323350a0e546910b151508ee432813481c7005c17284c30976038c11d828307020f4c4f984ad026a27a21c0c3d313490a0e11d80e3098612ec00b823f0506442c1e98ac685070f4c55e423f81ea007211dc4bb0986005c11d823f050603fc76f910b17e90a0e07a9339179908fe55f910b159108ee17289a709860b9425d801713d6145c11d89f30af63094777423b826a437c25641359e3e3e42071c4bb0986005c17282e101c60a0c25d8a97026a41545a7413589862d9a071c2e105ca038c09a8a8d15162a5407b8910826b038c09a8b5722162d3209ac0e30c9e4cda071c9bf137a27143368996802f0b941708017047604d425d823f01c60a0e4e389c5132e09fc6af91ae81c712ec0718d8f0faa440c6b0885681c7038c1c08a96847f04d425d915f024a0b9400b823f0506143c07b80f51ac22afa287c50f01f62b9c4f54283847e04d411d84bb1b1e005c141450f87a6269a141c4bb1b2e358448b8abe847f0b9411d8699026a12ec260915f189a143c17080170906038c11f8665198e22d41698282895b4dcc07b80f515790a0e0848c4d0c4238147cf423f82120bf416692d51dee31347a4811f1c3504d609a866505c20b9400b823b0c9a3b6c11f8add16ce2ca43258604847f4b5417e823f0506260c12e89c48507260c54a423f859a347a09ac23b05c20b9400b8283026a038c11f8381136108fe41b8abe826b0a0c34c8483026a13942808d5104760b841728017095a191c28f8381047d147e32383c113fa269c4e391db13be281c8c392291a7e3bbc39087230c461eec3d685c10c12147a302c2e9130512b6280881085071a64241813509ca08ec1708017095a181434c848309ca140411d82e5002e0bac141861b0c961a943588ace850746f43138283159e33644fd46058a022d6c3028a94895b191c34c8483026a139428082e1002e12b455c91331a152ae634c8483026a139428080170c8e0a0a256c017215104d609a84ad002e358209ac017095a191c3d787a7026a140455c851b15a12ae6256864705ca04d4280801705060e044fe44ad826a140411d8017095a2046600860515b912b617281350a02049411d82e1002e12b454a827f102112b62568acf0f26146a256c2eb0c9612b242bc97924522a52071ca0915ba038c5f0413585ca313409a84bd05c2069411d82d303b9204632587ef23ae336498889c4848709b45b341358d320b9462688b5026a120c25c823b05c2090c16986208487120c1728c4d09721a642718f5f026a1a3445a87d706a6017c99581f301d24b6c65080ab012e090c24184b90d32138c221846e84870b8434c86970485188634688108487108c13b8e0f048504d6241869909c60b9462684b91ebe18840bf82e105ca313411d8135097a04241668f9e826b0b942418621026a1a642718c4d09720d4c221823b0d1a215c2c1828b26f2133242bc69905ca313445a84830c4204d427184b906a6017c995869710ad279e174934c90af32bc2a18d1d1c1e157a310c2e105ca069411d82cd112a31347cf44ad8e223b9a11dc4c305ca08ec00b82e10d3212b2288cb3f06be2cc2256c4bf095a215c262862120661d149788ab3154e14445684621957e0bac97889830e8a1d0c30d8621242242bc3528cf12611215e5448a8f151614442628a868a23) (q (ReplayFast.packedGroup 6 0xfac231925b0111136685384a289271e5c7f1443780b210dc8d4448989161224018441d907e340c73e83f11eb9043636c810d0ac908362508108836706cc12b820c817f02fc70d42e98b6a14b216dc0ab016e11ba166cf8d0cd105960b28e13030d0a0e08e81811f6d08ee069846e846b38b4715420395b2310c90341898e1a080a0a4c0990bba3d4a079cc951825038e2e987ee803b049491e401785ca1a64346801701c603cc0a48189003a08d44fd828313d20b34077823a859b12f44e9847b0946210442290eb261e0de44ee84d925a626d43d882e912fd0a0e00e80f305ca123425680f305ca007411a8149031208ee91491250e8a09b417a8a08846b06240a4826d19fd00760a4801d0866007414182e5097e06240a48235072220940a482e5097e007411a80671f8e03ec3794235804e13144e4401d802e038c1728235097e0524170801d13de08ec26289ca847727840d2810901f608ea00ec4bf0292005c00e84c50a1e2dd200ec189002e0524262850f01fe00745c24283802e038c17284bf0312052414189ed178a41a499d4283897e10cc3024189829203cc071801705ca0b8434c869703122d444e08b5b025612fc5a384c5267603fc23a871b0e46441c381878f18ca31e424983c100f60d7421085108313062400b82e105ca03cc5ab89bf0e0205220c4c2e101e608d41418189169a2d7c0a4864b097a2cdc2d0845d059a3d142f08b62859b17345b1418985c20b940798283059a038c00b8149097e04ac16d80f5034a042475c84c503110b6e17082e501e608d414182cd097e04ac5a4814915c6196416d8ee70e661cac69542db85060b8425f92bf169d0b3620e89c48507009c0a4c01705ca0b840a484bf05062a2c546910b132d0a0e1728149097e038c00b82cd04da0c2c3a286ff05b6131414142db958216f4896428395de0a0c54e42cd85ca08d44d0826d06161d0c85792a3134d08ee2d48e7081d704f48b48eed01d600b405b838f09710526071801705ca03cc17086990d1a1a5c11d89a5158e04ac56782cd0f4e1474228845d08b22a9455884bd157a11d40a4807b19350b364d28ac702562a5437f9211247e1ac44f38d1301de0b3455e423b81c603cc00b8ac705b62b3a11ac0f301c6005c11a8623159e2b1c11d82db8a0a2b7211dc0f3046a188c11d8017158e04ac1708a95105a0b6c4aa482f831645a2416ca9505d62b72311c0e301e60b9400b823504760b844168b570256188c4bc8b4d105e3294689482fa5762d9a311c2e101e608d4416823b002e2d5c09580e316b619845b3882f0ba62d0c31190ea905f0b843258c730fc21fbc3cd9095195a16fc5b1482d905a03cc00b8235105e00745fa482f84764ce4416c0f5047510ce07a9338846b10cc11d8235267208ec07a82348507442c54d4235886608ec2628235221612fc54d42358476005c1708235097e0a0a11ac2e105ca038c34b8aef0b66491425f8235021206942de8966886708ec00b82e108661c165468701898a2cbc287c0f5245249c48a444338476038c00b82e505c2143c0d280f50866131434b92450d9e12fc0e4835d1a5a2dd2219c0670865143e56084c515de2a7211dc01705ca08ec07989f3098a272c17080e300ce0694219c4bf021230e46be423b81e6038c17286970476267c4fd92450d9e12fc0e4835d13c630f4696423b85ca03cc380823b098a2114420843284770b8417280f30a1e08ec57789d284770b9434b82e101e6143c382823b097e209657789c8847708ec3d387890dbe0d74367423b8a36141411d4705934a131457789988e030b8417280e301e6143c3808705134a265426282e913320c243a587ad1e7d1c1617082e501c603cc380850f0e0a26d41749269061227a43a587ad097a3cfc4e947058d260b843308e728e03267c4fd84bf0c0b009c4f1450f932e271413f89971f9a107625f89bc85bf194c89340f3883a03cc91487250fd242b420e80f3002e0b9416f850f0c0a12f491491250e8a0c2417589d48c0b48a489287450e461c0c978912d0b4b12f45c2450f883a03cc16f92290e461c0c00b85a5225a143a2d2c0f3083a0b9476f85a524521c943f4882f105a27244d684331e0e27922d2d2290e4a1fa4855450f9dbe48a4892874525e22f321f7c4590c310b7e00b82e105ca0fbc20e80f305be12f44dc850f165d0b7e76f92290e36475c883827f22262d144de812b05bd0fbe20e80e3002e0b9417083ef16622d444e084bd0c0a2d1a1f7c41d04fe03cc00b83ef0e0204ac2d24701883a03cc07182e5139a12f476f89e287df107407992290e36475c07182e526221c041f789fc8e031074079827f002e16962bd900887df107407992290e36475c13f93110e461c0c88380e32226052c03d8b8d097a16941f78c6517a9169620e80f324521c6c8eb827f2622441c00b82e5097a2d9434c869706da1694625859d0782468c89346238a8639b2298c6272061107620e80e3002e0b840798531151e2b0489687030e964bc45684531883a005c17080f30a1e2a341e98ac88a1f191c89685310e021c1491a87b10cde182c290441d85ca005c4ce80e3133e0b842874189827a03ac016818881e703cc00b82e5083a188c61c441d883a03cc1708a8b07a62afa311c41d05ca038c07985bd05c203dc287c9970a1e269a2decc3d156d) (ReplayFast.packedGroup 6 0x42ac3ef912500c64a1c8b98d6280c700340028051115a12ec35b8653016a02a4237807f11ca0dcc635806280ff42ac3f387ad0be1018e41387091ac501460028051001a017c02d847b198e140403182e71a2a240a031c0050cca016c028805f097611ec663805d057a0b1c13d86411ac6140423d800d000a02d405989030a2a0e146b991af09de07240e680ef094621543fb900e80a3003468389031ac6193c07d8eee800b0014260801f00260b3c25e810b00a2018c44486b7016a02cc03f88a480c7130400282cf00a2004c00f84bd02161adc05a80b300c6248449b807f8a2a14141008dce80c703ec76f81351291014625e807f098203e427980be800b13044b1807f0d221a5435b8779016a02cc054805d00b60144011801f002612f40858fa10346055400284ff09e60f6c0ea81071192227c4988919129203ec6c28ee51d6a3bec031806103b2075c08981150785041e05a802307b612f411c888310e221fc0838888847302d401183db00b6004c00f84bd0216017c11c90ab0fbe1f9c3c487ad0a36140425c84731d0617c44824239916622dc07d8c971df63aec269851a83ab02d405985150c2d041e85587df0fce1e243d686df207a1482078c0f11b8501fe25e807e81e301747cc81ed1f3901fe03f80f103aa007c00981070152130405981a3059e206c76341d5803e004c083825500be017402d86650c2e331c321881b058e0c5c189831b109503c603f84c1017f007c0098107103602a405981a30a021adc02e80bf113e146c7608d7d0f4e07b42cc40bf9036007c009810703aa1674790407f80fe130435b80f1126e32743f387ad0a3603c414d8937053e02fc45940f189821adc03f829b00be016c07882e90c9e451c2808505053e08e445b420184aa017c02e805b04010ba635b88cd053e146c64b80fb11490a7e12a805f00ba016c28082018c2e19946638315068d03e602f805b1f0103c626086b700fe191c32990ab228e1f7c3f287dd0fce1e2436087270f5a148421580bf05020ba407c80f1040103e608a817d1c0d03c640a84510722017c02884751f221b7c35e80f101f20d741df829f0b6a25d214fc33f0a820eb422d86ba84032054215850100be016c028894f0a1a120c3cf84b907c6198403180c7040225d205fc2f1017d08e62418963097102fe26086b700fe141485587dd0e4e140405982950606194c14d8281053e211c05f8c2723223214177407f84aa0a6c03f8325065208e20d5c1db0b4606aa11cc931003e004c085831b113e03ec425407f84aa0a6c02e805b00fe232415e8319063a0c6c742407f930a09543bc80b30152017402d829505e20c0c80b8e1b03da07c46b4823900fd0a6e00f80130536042c1678fa08637004c010885103a50bbe02f805d0d920bc449f866121690ba614081d905de0a7214dc4c1003e004c085829b077a02d4054805d002600842368c7d04ea210214dc25505c6004c00f810b098249ac35b80b50166017c02d829b18fa0c6c0e490fb0906331c28085fb05d20c9c407870b0b4e11c2385c93112324ccc22c92b488e319441664327913e2294786889286370954171816f00ba0c6c3858779183d0c6e12a805d00b611c4193831b057911c63478dcd04890a6e12a82e30026007c085816f24d602a404f80b300be016c00f90fb0906331c14d85d908e1212e02e884b10ca36040f58d8290cb07b40fb8ee290a30954170877919c1212e02e8ed71afe07c476c4847852a0b3a422c3971f9109c612a82c9001a017c02d84c912c6140426284b91a0e22b46b1848324d223b212ac25524c609c22cfc4ef19a109c601080130b3e017405482711083074c040459f80ba02a413b825505a622043bc80b3015206a418081a0891b167c246483f8bb630fa246c651091920b62f08144901f24ac48792d912d112362e685e1089d0b7e13e82de86130b9404c85dd04990c0617285db1e310956184801f00260954246810b0982203a12ac3090602095425e893084ab0c2412a84bd00ba016c49b864f22223cd43f488b30e9a31d415e461780be017402d8617198d0c2618088ff04aa0034184882d11590c2602e805b057a249c173800d00be0174184890d0e8e167491a931d2222194447a482d9ac642ac3f4874d1b5e0c2c0e482631049204e25092c086034a7c1804805900a3ff23d8c5e311f10c0641680b306021ec412a80a904ee204c79d482d8f6240a2412c05d1d091ec6054827704aa02cc02e805b060220943d885b7016a17f40548277105a22fc2f48eb320b120b612a80b3060202a413b881385da204a412c8cd04da01fa409c26d209d1ec626280b306020954006805f00ba22b448182ed111e1ec45b088f484ab234412a84c511b9095640988d504aa02a402e805b04ee3c1c74287df0fba072489290af104a22a415e82e71b1a238a412d0a310e9204e2da82550152017413b888c900b15d480047b180ba016c81746118b9a1784308425584aa23421c2c05f00ba3654662859d07091e5e0cd929a8e670134912455d8aba394c4b890968e1b190431b863d0c8625142cb455d8aba204c7234701850209fc53e46ff8bb20dcc27d8d888de725ac147862d19ad1b662e988508d630794311c547036a1582302c3eb0fc516f674981431da114b603a8d868a3b38ec07f8da08a23178c402450f884e)))) (q (q (ReplayFast.packedGroup 6 0x261622e806701ee260e8b5852092ff0cdc1989223060525e67288dd092eb1a0c2798ce092e30a6c407482786f2040c2cf40cd84460dcc41340058556088c1b984fb0bb24c3c7a98047000a4de404d80ad019a4a9487f496b87aa07524b4d2b100b5258e2e98b0692c301dc0398ece92bb0aac1b9937903a2001202ecf910dbe03bc02e495580ee01cc12548a98b6a22a24a7c017116d253633385ba9293178c36c493f86e6167a490c5cd0cd5240e2ec915526c923b61788da490af17346e046c392321b0c57585ad0cde1fa43a692f1164d1b0e42b891911da16b432986690fba1c9c3ef9125028a1b0c176890291db215c2d686530cd21f7c892891911da270a42bc857124124de17e8d20924316b432986690fbe449448c8921146245cc0a24921923216b432986690fca1d943ef9125028a3c6c7c790a3169603bc0e484fd26860aac1ae836f1682248459a49318b9a1eba495c5430f0d24a62ad8c6a8d87194c85186c303d6478a493d25d06112496357883e9243019c22b83aa923316b4150491785563304487c10302020a6a486c2ab1982040c08082230535241e0f8904e920b31ac0ec83b492073f7450348ff88ba184240dc81b15a123e61cb8e2691eb03dc07d899891db3f740a248e98c96233a30bc6370c2d1e5e1708796826b11fc09a48e58b6a43e228cc5b50a310f5627883d48a53034429448e3805a2532438c68b125111fe2a2887086cf11fc1b348dd82ba127c08448d58d1a1a2499848d18c961eba18ec49906392256323917a8e1316cc734458f8b9a163a360c6530e11142e2ec856087bb142c1ee80b7112a1b02466c38b0b35232605290f1196e12e245fc26b05e921862f187cd1002218430948b78d5e4dba45ac19f09f2314c06f935a80bb0d7402e4131815604c211bc23719d122ce077859e915b483c87c48a983c21462452ca111439209e31f88270535227e23a8fa68a33198428c458386e6160a40ac8150489227607f8f8491270b3c16b488f819209222a0c5010a8122262ee8c1c9107150c42840038006324471b839f1c85144e9718e23073a41e2271c47b09de138c27486b70a2607ca440c64f0d4521fe2e685d5148121e6000859d0942040418d487585ca3382438c36918bd21962e98d0c90ab011c025816e90a30dcc62f458389fa16742ec86ff26ca04042c14239913a151c11c484f89f21ab48804385870a138a425c5cd0ba62ee219fc5db067d211e2aa8360861b0c346084841988e38322b3c5670b07167499080010abe18fc31c86330b0519f633e80a4904f040493b482592ae1744644481b85d62a3a40acfdf0491203e0ea88ee901714145bf479f8c821e7a2b3c0010b3a159c2b087f786f20a6a3d8c6410f611e7e319879e8f6349942b0479f9cd60b0a3bcc5cf078e4232385cd3b04891b8e276869a8d934c9412746c18a4a11142854131832a0b8c2798131177a027c9ad46bd832a0cc2285c47d09de142a35dce1b03f63fea35bc68308fa191233ec129233d188605a829e8c2f190c15b84b88be3005c12545a7857a0afc259880a8b33193c2828e448b070d1c251454187822aba296c7a119ce0bd228fc2530561147624282ee80a301445b4450d84c6257226cc2630925135e22c8b6c8993178c72f449385ce06f2244c2f1265e141409584d688e70b94238c09909fe05aa236c2f1215e475c88f8501269a049429241bd8d5a067c0de405d89fe0172079c0f323f50d5e1ab858288b72cac22c8b3087db02b405b81a086870fb41a183eb07ce3a9a1a1d07307e23aa2003c00706860f9c1f88d7487db3aac83f83ed20e90086010816c88a743ec9ad441b840e17843718f1318cd0f6e877830880b70b9402d43c384fa1882002c00509b10eb6002852c870b00142444361800a124a1a3c0050cf90cfe002851e864f001420d431d800a359218dc0051a090c5e002845285df001493e4009800a0022174c00512c10a7e00292ea8537001461d4271800a4cfa12ac0051d3908e60028d528403001454041d9800a4bfa0ebc005260d075600292da826b00146574115800a2972089c005109d042e0028d18820f001469240f9800a2c7a078c00506c102fe0028b0a8173001405c4031800a00c205ac005214d02ce3de87b4815303d485f409d800a02dc9a8890680c70c1c102826310bd017e2ee8f4080bb0b9404c916d02da0f048c0405b8bba0264125405188b22dda011c379124a128a010d31702dd004e0bf814f034100360699296800f343c6b84005800a130c00284c5000a001c12a80b500ba016c44780130042003441288f501e20c6415e89030bfa22b43d88e5c804319fc0024013800a13242808007015201748c88081201e09d2003c00500a2001c25f8270800f0014447800d000e131447a4007800a1314009877900420954002805103a60c0405486ab063613dc04e84f51e0a206c00380b5004613b41ed800d0592072402e8d63115a209c47488e504fa076c28e83ed1dd5014602880630392001402f805b098612fc32e84c90a0212e4239800d11d222b443c80fb1d0601fe7ba8f1c80a30014261800500a21322031c4c5000901462808616803f1ab417191b2800b001447f807f0d6e00140318d0700a2095400f80131ac60b3c08590551f42067c413407f800a018c28b84cc80c700340028051115a) (ReplayFast.packedGroup 6 0xb84122824d0b163fa462e8049015a14ec1b591b503aa311c3c383e9014a479463f453ba3e6084a1eec3dd0b3d1296252853a838f0a1c0e3451d8a3a00c4321838b0971123e344836b06f2154c40743f78cce2bac2ed82e107ee0912246c5bb201d114e2b086390d35113e97d80a486f716ec797804906f50fde2dd830f9a3a084a15fc79f0ac10a860cf84f9116a114a028c30f05f60afa007c9631416003c36182e300a2123432985ad0cd21f7c3ee8777215e1c9c4fc85db25f61cbc41f881908be0dbc15083f71db617345e089d917550a86007848d00a20a8450585ad13f2176c97d86530cd21f74393872f107e206422f836f089e176c36182e30cce091460488ce88bf13f42c5890f26850fde2e9845907ed113e131844f176e23b45d9444f8ba61ffc227845f08ae178c5c442a1897601464fc80510b16150c29e85ad0ca619a43f287b90fbe1ef42ed800f05ca0a8443285c313ca08147c5844e854316b432986690fbe191c246827d13f201442c5853d0bde150c505847505422eac4338ba880a30d74505800f0d8627e42ed848d25f616b432986690fba1c9c397884f00a2459468e85f703ca123c43289e5089e400c0f59038891f194c33487e50f721f7c3c486df05422ea46f28baa8543194c94740518b5a19a43ef87770bb6003c172848f10ca28a4418805116d22e945ce845d0b3101461fb82a100a128a633383bb0b75123e1ae85ad0cd21f7c3de87890bb6003c172848f0dbe18a49478bab175e38fc80a8c508e5f029417391e305ae479c39783e89443176c2a3829b0126285a505c48d0b5a003c4fc84f305ca25d42ed86c31416194c33487df2422432c0778cf3024a484c76d93770ba62f02505c2e506560914604832b06523a124fcc48d149a3d824ecc2f1265d263e07f88bd1dba19a2007c00f12c7175c360c5cd12c5175e2d691c8801f16b4329800f0bae219433545d78b5a194c33487df224a12347818ef30a1b17342e989da891b05141f7c5cd1de50a8622b83f6801f003c1b788e9097616b433385d70b1618fc31c8633256e233c131866f0fbe1f9489286c50d82123428682a1160e2a041f7450d8a1a2c12246ca7f091a0512360c66f0fca1b143ef91250eca263c4fc85cd10ce0fbc36089d893f329ec4fbc5d307dd263e36089f710ce27e23b2c2a10289175e2d684bb001e0dbc3b288e90cce175c0f388ce91d316d48fc4765949a191c33787df0eca2ae451388e914411d9650591150289175e13186530cd21f9436287df149a1d942eb8ab90c321164360898e919f0b3c74247658c8e1d9455c8a6511d2292a3b2caad119e0512286c8e916390fde333850c801f2bac2ed86c305c2199c797837913aa4d1c1ae84bb08ce16b433787e50eca18440078b0515e229dc2e68b06801f184457585db0d860b843338f2f06f227549a384bb07ee28a40078f6094ef11741d587ff03ee07c47f0400f801e17345b7400f8b5a19bc3ef912521461f943b286670bb63cbc1ae846708ba0eac00781f703da407c57190129453194c30884bb26ee2eca308c5ad0ba647221fbc6c315d60b8425d861114ee29f453a90ad08aa1f7c3bb85db0b5a199c2e987ff04c60fda308c6110b5a194c33487e70f5a4774290450d8a1a0fde126824500f64d1c1fb9249010118462d686530cd212ec57586c305c22ab43f286c50fbe1ddc2ed85ad0cce2acc56c87ff04c6051412682450c2201ec9a38acb07ee02041ae8a2895d716b4573ca4d23912b8e24e82fa95b3115c8ee8a9e957307344d145d78bae4722559c5d315592abe2ed824c95232a9c22b8ab287bb32541ee4a818b9a174c53dc14513b63f745834a738c8e1eba22fcb8d08ae2eda12fc25f08bd297634c824c8b87279443285c3162249b45eb45638b76158a371c6ad0dc528762e691989423491c7fd4a03811a3562270cc2909c20ed20e0c1c103c527ae03b8073014e3de214cc2991c65231646291f6846f011c11b4869850221a24f4c6470f9d21ce0778004816721cc0598de490cf42ac86d8de4800b24fc002440584da219a0a4c4ff02910d662ea923281373d4c02284050136106405683588f471e8c3f74599973a16645cd48459aee36441d0884492832e545b883c7170523864a08f90883b020c44d400791c2001c08f841c88433d5c21049e593ca178c71e49e78d063d0a4f2cbdb17bd277e2f18be093ab4df412249cd840e21b24d3d0a1134d1bd61a984b88dc71a0c37145df8caa177a0c8c6f5239e064425c49cb8c6e190c1db84b891cf01e4039834311cd157634586830d1202949b5855c8477498411d49c78cc20c5c2cd49c389563d7c55749c19e5600b41f049bd8bee0dd247bc4d31c9d1476708851d0061238647088f71e1126ee1c680b893730c5405249b7830a48124dac5571f75269e5b8845917150a666d682991bf1265e4cb8dec934313d4463456b8ad615b42b7907c8ad7406c2b590249197232c6f8856b1bf5265e80d839b203d232e2b688ca843b3f6c74d821d2009157621181e88007000c2ae43938eae1cf41c9873e873f265c4d083a5073e38724d0ce27074241da289c513134d13ae27589a12116388a4d8c37308cd26a62ec8c1c934f389c842839b20f50f162d983c49343420c1c98e1c933f41f4812856f211126668768ea0932f421471183a320e9)) (q (ReplayFast.packedGroup 6 0x3382466c5650d12191242ac5cd0ba62dba076c63f0c8203b218fc019063d20962d682348d4b22d425686a5104a16b48c4460790aa074a1c9c2d70d06292c53288cd00361a0c31c8631005a00bc30381290eda43c40ec876b0b360e4c39e839514ed181e53288cd07d2181c53dc0a505fa0c5618a83de8c0f0f6434186390c62006c016802f21e207642cd83930c0e29de61186f694cb00bc0f048cd805e078434188cd1497480c8fe8c4718aa0292466c6390c620f644668556946318e431881e115460f642c98556945317549264a218d0a438c33548038cb6330a14ec657053a200c88f42d985e20b6250bc269044d11ae23582f119dd142e285800e8dbb17342d69238844f073411386dd25d1282e3d08aa693f32e641758b3693d70bac543470d83a2073c018458781923f7a2c0d35f0b0e1604152870c93b71a3c92249d98b66403a20fc07300f2107a4eace21121f38942698db08747243c1ca83a31b912736136852c9387192c2e685e30a221ebc3f7880123ae1a9c269931092eb192c84749639bca40b47c743e787ce4a041a248c5a572318a1f3c42707ce1fc21fec24111890fee1fd83fc921f3f041ce8dc691ff324c75045078bb2141a476c05300b2387a04fc09f11cf0dcc9b248e38556027a467c6911a8d10d680d8435204122d635285e9118122b64e6897c8a2b30a442f4485890a0d6c25c84450a29225640a83308b7b16f47b843318bb64cc2197c32f0661223e31f86390a8a0aea43ccd1d0062074409a48678bb600640e88097142d213e2dc8df6857719940ea82bb0061212e0f185989033176c0e883791e5d20562ed8547039e159205ac63f1b3a02d2407c88f10291ffe34184f100bd1fde66a911b1f211666332859888bf0dcc22f479f851237ba13bc5a104ed1dde2ea8a188e6714fc743412b81fe3294095472f8baa2252371c47d0dc51c4e1b989028dc71a0c8a091828a8344642a090908db317542d185e90db11b7e2ea86d99a964932364c6490c962a6a35fc7f701951af62a780ca8d6f17342ea8a3086c3157c2b0804f06c1072e27f85d9039504362ec841f021a1a2c95c46118c92192c554437786d20ddc0ea45ef940a03fc5ee432f8efe0cba26acc6b076a0d741e084d48843108423345c38cbe1b2415e459985124c9a2c2c11b030a4c946634563992a0d9a2a9c4fd02061ccc93b42f985c60be435e454b8cca0c5c0ef851c8a77178c0a244df80ee01cc124416b81320b9427f8c7d09be05aa287cc8f1c19137e06f92c0898347f4004913d07690eee1dd83bd18d5126e9148e5b1dcd02760c5809c891f428c0a2412b825635520d9c7130365071e2a581c6891b029498f919e8903174c8d540f3888a03ca18ec101063911262e6905687ef16d445643d1872a1afa1c2c10310f10dee0a08c38864f0a1c193432da28a0cca13bc5e90db1023603a807909cd014617189e6801f199c0078051013e2bac04685431b3a162c1b589eb03aa4b5c495408d813e150c575858b0bb620c4028801723e64cc4024853b13aa09140468276857f0b944ba426f89d6239a0dbc5850c2d04c60ec8384813f04c402881b704de2bac172809f06de471c22f42bb8232375a137c1b70262014433386af04de2bac27e85db05ca16ec229426f8cce06dc02885ad02621abc57382e512ea19bc3ef87890bb64724425865104de0d74797426f90ca1b7c9bb85d3175506de25d84c1036d08e6060850e836f04c42d6866715ce176c79785db036e0b9427c90f525820dec01041b785ca176c27c8c3712ea14dc7978dd919b605ba098c131097a06dc02885ad0262184433386af0cde1f7c539866f0fca1b142e58a4d1096005c9b7823917822edc47f8b72847317345d98b6f249e2eaa0dbc4bb0261063e31c8564826316b48e488651cce212c4c786510ba64ddc4ed405180a212f404f40cb8c7e243c93b409f8b5a154a049c37906d625c2028c26f05c6024c00785ad0cce0fdc27e809f0bb63cbc1bc836b01964bec0288073045e07540988119036e063c49541b78b761bdc17d82be82632884018900f038e16ea028c5db049601442dd81b68197176c797836b06f21a0c4718f8308fa288414f848c813f199c13783f70126003c09882390196350404f8103065908e6911926104720aec0c38481262a0f4474886651bad0aee27e935b033609d211cc4fd05c60c949ad816f020243ea098cd4d104e08e41b58f2f19d635349308131047211f41b588e3104e0a6c27e89c306b6158c3318f2f0d1e4c3c341915d05c611242478c2709be0cc415d84b8891f4d6c0858c848473209c0ea82388893238c413829b08fa1a0c27e832505f64d6c24785630cc6071c14f84491386147426f835a831f063c05243f78cce09bc57585db1e5e43d426685db05c613e40cf884f0dc621c40df80a522c249aa137c093001e0fdc2a18aeb04de162c62e859900a3176c170824b00ee150c2c586631b3a0dac0ea8a1718121adc97d81291a76126c028459995d6176c17083f70a86162c049826f18ba14ec1254553a392219486f8e6687ef024c3338aeb0bb60b841378f2f0b7631740db824a8127003c1fb85430cc6154c1718aeb0bb60914126858b1fd2024c29d836b03aa1adc8ac85990b860b5c47745c386520c54052883e8b330f7c4774553801e0fdc2a18aeb0bb6) (q (ReplayFast.packedGroup 6 0x85411081978432065c7ed421b815602b40c5901f1f3a03e474d8ded019e40343f186d10ebe2b6c7428acd041f156c80c41cba042032474d8f9d019e06760df819d203906fe6f680cf201a062c80f842b027602ec0df84630f023a148e087e3042a08640cb41bf8316407c05683e507e246c480c40c981923e720cecded006640340c5901f027608e410a8219032e3a1209dc18b203e04ec81183a51bd904ee0ce818b015a06fc2bf813a837f06fc80680cf1f3906fe812818b0c12407a0d9c3a11bd906760c58996832f31bc802418b81a23e720c3d021095e3cf20b5c55b1d0904ee6f6901f132e0e841d89018826b188c0f041338bee4222094c16d040a31c2076c8151a3a16e48f940bf8bb2197c34186cf0a860ddc90040b9805a141c2ed802f01de1bfc23f888710f2024405c8543017e086c26692c91cd102fe33092c908ee164a05cc0ef0dfe00bc64485db005a1a6c2788507018e11fc4438879118217842d180b90abe02fc20880030896396484983a12139031e47a89c901ea2a6a05fcc89118217842fb88c10b463abc72c9093018e039405f40c781de03b47c984af0966050c84f9099072e4d2205cc02f01de1bfc46085a319121784016847f110e21e40488555017217dc243864501ce396405fc11f1ec502e601680ef0dfe141c32e84cc8123176c68e802f22ca239c04881e30bee22d41ba40918bb645949b2802f11ce04241ae80910bb645947708d9303da39ac77840918b5e168c71c8b790dd62a82032c5cd1d0d015e17589c2807707543fa402d8c72176c016847f0abe0db434186390c621bdc33e83c121e20fe4952876b0eae111c1cc85910aae0f62016c02d0076073c109403b805a3024017895907ea1a34341863d0c7218c431d83e50bb60854466836d06d24d54398873b00ae01941268707025200ec1fc88bb0f921d5c1ec817704bd0196604873b00ae01dc34183e5037e0244207822f014a01943ab83e9084e031c128860907b20bdc05f873f0eb60d0465981770bd500b631c8da30d1a1a0c01785db005a092c67a85f3037e04a2016c68d0d16176c2ad932d005a04cc1248c4b084610ec06980b88267156c341802f07ca08548db83df0266456c86680a50e7a4d5401a80650eb6483c624833d1966459c39d87710b7e06ca099c5db0d16156c20c8135005e04ca09ad13d07b104ce8db820e805b02dc099802d25ea060c1ef41338bb61a2c2ad932d0e1a0f7c0c18185030218ec31886f5014900be172809901aa00bc63e847101be04cc2fc82bf03964c0497b80b70aba084c28a4133805e31f4172847101be01d406a8099026604d4343802f18fa0b9423880df00ea026409d870d06d238548b6893d1e1e33ea09dc02f18fa0b9423880df01aa0c240b5830905ca00bc23881350d0e035427092b0826b1a1c0178c7d05ca11c406f80750c6a18dc3198da3027604d42c5867106da0bbc2dd416b98b243ea09dc13b005e31f4172847101be01d404c870d06d238548b68f0f21f504ee0178c7d05ca11c406f807501aa0264099c05b10be1c3462c8e1521f500be099813b005e00b400d8535120904ee099809905ca176c09d84650a7245dc97a413b8132176c74f813309fe107c0b582e501aa4a0c42f813b0a6e054a0b5c19d032e0b942ed8c5b13ce14ac6ef870d08f104ce06a8c9302d6026409986af0bf24c2c953855d08fe0eec47f413381aa324c0b5818708fe04ca0b5c3b501a2087a099c4ff122605ac06a8c93254a4a9c099418781aa16e47508929124d05ae06a870d124d04ce06a809909fe0b94099848b1bbe05b4294818501c219746358deb0c8a155418440d5861e05ac2ad916d18d610ec06a819f07763a8206ac16b061e156c635916d08760c9427f809905ca176c63e847101be1c3470a83bb21f6061c98080ab0316108406a844d0f2a18f41c9875b11720b1a0b5c32509fe0264184845f09820b9404c816b1129130617285db186a18ec31886390c7a235497b88cd00564b040b6430f861e0c9603c80a70162377410f430f88fe0b9443c830f18fa037c238430f89fe176c0ca830f10be30d4195832504e2130431886390dee0f6498f868108861644412421f876a45b41b6846e80c70f1c288401d803a03bc914871b224a475c3a280630ce9007627f809905ca00740b6407b980a2b5403d87a1224a1d1449f407b843e01ec5af88910a5a09ac535452d80f62d7c175852d0cea087c8eb81c904c6192c18480e3177514b60e4821f04c6081410b8a6b11220b942ed8244843f01ec5af82eb060e1d34325807b16be0bac183852d0e8a07249088675040a1a1410f8a6b12ba016c448495d8ba62eea49fc07b25e22d7a448c07b16be0bac56a80a914011bce32486f2903f13ec4ae46578b9a195c28290fc80f72b54602864b00f62c8460185cd0cae0bc471691348903207c997446b8cae11aa03dcad50c9601ec91491030faa1734601407b980a03bc9b88bd9149613f423d84a314ca2fe403d8bed15aa192c282848106e62eea03dca6517f203bc9b88bd915aa192c2cf835d127e2eec4b9807b097a2e4422a85d3112125ce077937117b2292c27e82e302da04cc2cf868312e6024a49fc0ef26e224fc5ec4a65a6e212ec5ec4a4b94022b5413f8c030b9a336245cc4f90a020aa435682e3033e06f445c8ae107be) (ReplayFast.packedGroup 6 0x3a6c6f680bd00d6021456d900d03de49748b78039045a065480b8f7b04b200240a790251dca0f4408f817d030d00e6000901b004a3a6c6f680bd00d6004c80f8f9d24ba45bc0ca9017001205d4812856b04c210da012cded0026407c01c83ff203a104c1f28f9d004a05447bd81591dca03640b0814119be047c79e8ac5007a12bc1888c352042405c806843109a6094c06186b4807300e4009901f08ce004c80f83bd007608dc46c403b8026407c1de888c80733e740098535203d0096009901f1f3a02140128535034500966f680530026407c54990191f3a337c0b8817f030a060c0c08f7b2042405c79e806d023e3b940b184db201a0f941ff80c304a6407419e84310bd632ca009cded004a00e47ce8085002614bc0d14013804a00e40098f9d19be060c0c080411e7a069408f8335188a3b92012c08500723e7401d8041004a0682020cf9d03023cf401c8ded023e3b9425d8108804b00ec28b8039004a406c214801308a23e746f68997018a010405090dd07ca0124231901901561e0a020ccdf010a3e740098039007606643568241008208f4742403b804a406c7ce80850072068c0c08f3d02fe3dec0368183202e05c487681a508520164009845119be37b44cb80c5023e3b94622900d0c12094c81291ad0bfa1d7c6d94039804a406c2148059002611447ce808519be05040ac815102c23b947bd80d91bda265c062811f1e7a060401c81a9007a00ec80c833b095e4084026901706fe01b43ac875f22f236d4097902509a603e4223901c809b058418887fd111a1564742403d82ee12bc810403b99be00ec61a80e480770124042803a8073004c7ce815f02c2021466f85370d3600e480c80490077254420b8ceb1d0900e60098f9d02a23dec6f68527204214dc28b8039203a134c1f3403999be3e74009816102be1a6c0ac81511ef6102411983fd200a3a1416a916f202d009600984511f3a021466f8ded004a00e477284db02b245342ee850900760d4c2038443008205fc69b403ba29a01140ac84db0ae615c201cc0391bd900960098f9d004a3b9401cc11f043d00960ac820c80273e7400980251e7a00f480c8ded023e3b9425080dd0212065492e401381ba009479e8f9d010a337c6f6811f1dca45bc80b803b034237ac009815b02ba14dc7bd80390d3500ee7ce803d203203740128f3d1bda047c772916f0942013401d8795021d00ee06e8f9d0656009479e80851bda047c772916f202e337c0d1814f19723dec01cc2d5200a08c48ae4025807203747ce818118563dec08e802b004a022480b40258302047401283191e9a041a01cce9b007a406406e80bb011605047728039018201ac2288f9d1bda014c25984a9095e406c4cb9021086a315c80e8079069a042c8b79017007605f412c804f0ed20874096410b8cca337c958408b8b323e740c0808503420c6480b8e0101160a1c7bd808985aa022205dc03d01764062072c16b1119037601e9019201a183c0b5902281770374409403d83663a6c7ce803d017645bc08540bb9f3a02ec6f6805307e203040358cdf22de405c09d821504f21b5c8e087850fe2145c92e832b064603943bf81710302448479e8259023e08c477288dd0d3503967ce83230656085413c86cd202e02ec66f819504e2039412c82610462409434d8cb904aa111c0aa8ee5204240740888f7a81cb405c060806b1f3a02143b482b102f205d48108f3d1ef611140728201262d04ee04282748217405c03a80771ef60b54802403d9bda3a6c806810b0ea637b48068e9b007a042e1f886d10fc6303c10a8196807b40346f683f1007a1d7c56d8acd2036182481287cb06720d8a064c6ed024502ee216842b204a095481040ab8ebe0ab2044c213200902167ce810b015a02ac07c80cf1d3640340428215043240140e18210810b032436880ab015a03e474d8ded006602140c5901f017609e43028089203240741f28c808193032477280ab015a03e474d8ded0396408409d875f023e3cf4259901b0436481c0df40c9815602b407c8e9b1bda00cc067810b0c6e190c09d818b203e029c66f80e10192050c0dc8347067222340e9855b042a40641f882790eaa0d8a0a1c0cf1d090326067820e810b133c042819d1ef6032474d81431f3a3b9406781f3041f012c74241f38216133c042819d1ef6032474d81431dca03840e58525058906760428141021602ac0f940858316407c0e59021085602ec0648e9b00d63e740678ded201a014c019819d0436406c11084b31e7a08e49ae8f7b041e08bc04290170a3e1b3211cc03300a601ac37c86d307c60994042422f9bda042c699814f023e3b92110c1cb0436406c810817b043f12cc79e419d9f3a033c0648e9b0396067481041bf837e4072107c2150432083a0e5c1cb2032062c80f8ded0956406c5668759238202b40558f9d01f23a6c1f8824a841f486480241cb895e3cf40858ded023e3b9407088128217032474d82212036072c05680a71bda3e74085900d045e087c742820f1f3a062c80f824b04721b42125c0a7015a042c80682690fc508e63af8acc845f0f940e580c91d36062c80f83eb203a0fc49a29018844312ac0e5c0ad19be072c7ce80cf201a086c80d821f076e12c42538356843f062c80f860f2045086e0c5901f08b202ac0568f9d01f23a6c067900d0436))))) (q (q (q (ReplayFast.packedGroup 6 0x17c01e80851c92057456740858076017c2e6803d05c22b2c2f085a3010a2b3c35582c915a217dc32a8d2f0f5e2182042cacb0b4619440aa405f80be2b3c1f78a7c80bf00ec2ed84bf00be02cc367808500ed02ce56585e1016612fc01d805f01da29f40ed85a303ca02e2059c4bf0076017c0768aad14fa16cc2dc8acb03ca2b6423385e103b617dc81b405f897e0074324803d14fa00ec3ff8ac108ea017c2ce85b3159614fc2f0865910d1017e01d85db14fa347402f86cf159607942f081db0b4602e202fc03b1a3a02cc1e084bf007a29f41b68a9f0b5e017c56581e50bc2076c05cc5f72071017e355802d00be1054205836d01aa0b8432d8543021a02e408940b3807a1aac01d802d00be035425f8a7d05c20364059836d0816100420a8acb153e196c2a185b30b5e043405c8f1681b300ec2ed8a7d0d9e02cc565403d951e0514568826d0dba2b3c262803d15960514547826d15a21b7456785b30bc603645568a9f15b2119c2d79061213a4a0c2fd413b8c36465202dc789247e016a06cc0d9007a2b2c2d78ef5153d036656881450bc6173454780d910361d2206cc26d151d00f62d18569007a2b3c47987dd215e2b449518a8e807b2b4454792a3100212fc06c801c807700f40ad8acf02c22a3c09d8a15028a392453e870100762b4201ec13b142a051456585a30f8e1ef401e4161942a05140b08acb0b46106a0b0c15b159e05842d784c5153d058650a813b02b62b3c2d9830504e609a468b86de827704ec0a2415f8b52019c6fc415b942a05142e8815a82bb399c0adc5ad25fa2b420aac6690fbe050e7338a728277178c568412f939616ea096c53511fd04a613481cd0312464a089c0671b2504460338d84821f382c33f8e1680ff03ec03f906e8217286407d8a58820f2dbc51b8a17153103967e58fc5072e374206ec4590c96150413f835d1166444a06dccc1001d036641b8144818b0b3c15191f08187012c3e840c1a26e02f69818560817702c42ff40ab920e386a054c1ed100900ee112861d0075028642883730446032a045c0f701ea29e2044c5cd0bc62422034c1db001101763718cc080b711d402e405989fe0b9404c812900b5011e4198e28803b2adc02c8a550c96004c5a3804704da02a486489e30ba600745ce404780262d1c1758bd48027192c00980471bee3924427859d179e2ddc5ea8069173a174c22b83a880d3004c02c8a55008e0b244278b77005e278c084806701ea3612009cab700b22954587801325f2011c2628b7700ce022407681e500d10226587805914aa2f440098bcf005e278c07a896280d32e745bb846708ae37d2009c069008e016452a80130bb601de36792450e12013c36a401380d22ddc2d78077008e196c02c8a550bba1b3c92285b3008e1aac02c8a55005a2ddc17080670172004c6c940878d9e02161d7870880ef2c3c5a3826d00ee2adc02c8a550bb6011c60d827d03920c1c9228747179e4be43958dbc80ef0bb45ea4069898a011e5e985ad17a21734023405997a2285c55b40538c9612d2023d2fd17a900f63e68a2880771744103828105b100ce019803d0012131428c85ad00f615bc2b681f51c3e38a41c385fc8067016416b800d006606ec0dc92dc8067014c01e85990a32003401981d1111e0cfa019c03d0a3201640048e2703e2223416b800d039213140e9827324c2011c02585fd097a3bfc35282e302ca0cac2598153006600ea02cc03d0012389c0f8888d0a32003402985990cca131447882c3057a0cfc143832703a630b434a86970096181c25e86a51dfd014e01e8009052a01d403b806900e601e40008ead1c4e411c8408f87017a095c02980591ea242240b980db0701014e01e851900a6002402c84b300650166058803d0a3217f2029c079000202c403b896d0bfa1ae201ec00d072206d401e8569071222a414a88ed00a601d403b807300f200047568e27208e420483d8f87017a4d4c217875d0ebe1ba43f98f51057241b40ba8cf680a700f42a1800d036a22a416b92c90712044c1fb83be807b44fc006c00d11d234f4262800f00a619841b885430a3223941b288310d1200f42438059071239842fd91fd24c212a42a58303010a262416886bb20d902161678ae8807b0a7c4a2400d9a7a003c262800d0d06120c11a85f706ea079c332824e801b34f400784c5046a00342fb8084801b34f400784c500f60164029922324c217f41ba83d903ce4a5c735800d0cca033c3478695049e12f425286110b4600f2042c085010e39640fb9002810f07f40fc8de6810b418c70c81fb1ff101662628d3d1a3a403c2a181e3001e08d44de405380ee01cc024804d8bb617c2024c00100e601dc6a6816710d9010600b8aae807b29347a286df181900ee6c78a4d00f616b43d787df09ba268c56b4039801200ce1e5899e804b1434317899a802715544624009804a3a6c6f680bd00a601ac009901f1f3a021429a8009034614240b88183202e00cc1c883bd07660ee4811901b086a406419d837f0ebe46b41298259201a08b40f740339f3a0214009901f0a6a002416d81a280133e74009901f0a6a009474d8ded006602f40428141001223fc2378467084a10f421d844107ca406c80e808706821b343a783cd10b603548ae40098026407c1dc90190766406c19d83bd204600041c88f9d004a) (ReplayFast.packedGroup 6 0xb5c3c3807383ca2232020c04102a2485c945403989fa12fc00182cf05ae176c61a8f9e8053000c36184bf05a20bf44c48d21004b12fc25d892480230a4c7334003804a12f400185db002e25540088119012600e2008c0170022009447780290a8e11ec7ad866500e6127467081e3182e0b1a039c4bd0006176c01cc4bf1e5d000e008802511de155425d855103a212f401485450a8e11ec7ad85db097e005c039803921d6167c03c870d21d22264053800109be11a400182631c9a08642ab89e880f31994075879e80e715542ed84fd019617d426f4039805212fc1698011004a11ec7ad85db0cca1fec24f830d227e0b1a014c4bd0022009447785450a8e11ec7ad84bf0cca005c6eb8119005213d427d803910320aea01cc5db002a029c0588955113211a42aa826e8053009400b801108f63d6c47785470a8a176c25f881900520aec9b0896080531994008847b004a3d6c6eb811911de151c2a284bf0b76206415d817711323e0c4898943017600e2012c4bf004a00a425e802d0d06176c25f83e10b760712014c639005a1a0c25f866508f60b5c012807907c20d4c92881e9257a12e40568447055e07ca012c2d7014a0c541694011897e12f432080730bb6157c6ce801109760a2431e80170b7600944b089710716084c45b8096804b01cc32085db0aca12f42af85bb1b3a16740e48011097600a4144827b0c7a005c23d802524ee30c407789710716084c04b80af0112269c99980c505221c8436291f5177e03745fe40c5a666269c2338145154a178c0338c2f1e89022633787df224a0a4401e814523ba0222057c467015e19bc3ef9125108a282a057d3330c5e2b7204bd25103d2111c057402580e619042ed8565097a157c6ce859d0392004425d8029051209ec00b847b07ba041409e84a30d22025c0128138812f1a4406288ce804b098c9bd80970cde193c3ef87e5224a1b1410d844913ee051499a8024812f119c4d385bd13ba27ec5028a6f13e500460398289050e025c27d85dd265a004424b8031020a0d4c8b6409780e600a414482870c8211ec27d85dd265a004424b8031020a0d6c23983d7043d01ce144863d012e01cc0494097894243ac1438289019e076432086650052005c250849d02de138c31e83310392024c1e78e4d0c5d004600b847b0bba025c008804b266100a601480cf8c823672014c4bb0bb600a2057c287051200c41c58549036e271a014c0af0c7a00a461f81a4815f19042ed80af051218f40498565002e00a4444883f0b0e0a1c0189321097e45d40678523043a059c09740af805218f400b80af01f2176c41f877f09bd03e631e8017005213d4670402989761a3c00b802903aa137c19581a680531a44347863d002e00a461a80f90ac6328440740f98d224c3c348868f0c7a00a461a8665002e11ec0ac92b1049100a61438029045a1a3c14486410c7a005c0d280f904420564107811b030a060c15e8167227d088634881a5045a1a3c00b847b06ce0d5411081790806083e6f5820e81f31a4414381a50d1e18f4332801708f64cc44b484db01f20d5411041a7a38e069a116c329245d08960d686ae84434acc95e91be843f0a243f592bd21f5087608d82b5054e0cba10dc28d007908665c18aa50866274a054c377108d011e0548046842715141ad420f99420922106d0df0d39080696e8cb083fb4ccc017916283f7042400088871dfd07de0848c6318c200b42fc408b811626b407d899483e726ec2cd41f188ba135a0f7d1350f5e21720f6c5630135072e13492548387076c58241c184fa3104176904303d60a720dfc0fb0de506ee90d8bf681f303e40a883ec836b0b2416b41b3839a18ba0d4c5d500a5068e325883b0c5e1a1413181c90e724c3412241a18b9a35820cec2e1005a26a20ccc26d0db9065e17891e88317153c95c41898f5e1d141e4418789f221d20c0c1c901de0aac007417f801e239c35484bd0b7503961d180e482fb3ef47c740f982fe03e209acd4f026905e60c1858482ef150c0e0417585ca280a0b9c54313b105c60b9935c82d7088c40f41678cc21472098c5cd10c103ae41780ea811b023409841658b9e0fca0b1c5d518f5058607a814682bb16cc8fc415b84c636fa086c68307264c6a06cc5cf0173191c51040858baa174c521802f16e1017e57f805f0b3a021457880b915fa003c26e80d58fbe449405940b98ba6167432585b315f2130c57b8459075102162ce864b017226ac04285b315f217a406c8a1f01aa2b7c1368afb0b9a1f3a06cc64b0dbd035635582e1005a26a457980ff01b1021605c89ab0b3a2bf42dd84dd0a861f7c91a91250f1202140e4890301b60d747b38af2810b26ac457864b052603bc07f8af3103e399450f405f95fe017c57e82cf0c9e16b488887df224a021400780b383921e82042c085005e028450f8af3039a443a042c9ab01ea3bfc14981090392220c04f405f95fe017c04280b3017226ac07a80d901aa287a06cc7ff005a0b8457a88890a0e2bcc3fb8af681ab192c73281cd1c6102e60178a1f142e2bea059c08515fe0b2c4018af90bd2168c09940858c961aac56f90270e8a1ebc2e68afa80bf192c57885d300be1aac3508ade80bf2bc42e9805f04ba26aa02fcaf100be287c0e685d30c5d017e3258d1d057e28c457a883f199a4854579403d828a)) (q (ReplayFast.packedGroup 6 0x2444545812902262d2431781c902e504a6516811f1515044e08985e9169d044e2d1812f169a04a44558569169617dc2e681330cfe357408980d5098a2cb2089ca8b09960c0459681091abe044a099cb4b0b9a15a42fb85a3025e2d340948a8b115604cc69885b9165a035418081091abe3c02094ca2d0b4628a409487cc825f2d3c0d08b4a825344949748a8a823f17540d9411b85ce126a07cc27d01f649a459e8f8481ef444c3168ca281d72be44e78aa116f2378c59940e989ee00b49b040dd9436283c4a48a0c81b306640a240b9839202e206ac80d0039034e1788aa68027004c35940cf977e081c52740338b6a00ca066c6630bf61642065d07711f241ea062c37d0ed64bd43b683e90bf64792038c5d30c96116403840b38bb600b422740b18c9616bc22e826926c502be4ed8802815b27c482a8bc8814f168c514409b84d209b4517403f81362fd401f84c51709026e56485ad0136298c2ea91c8813716b404d8bcd014e00bc4c789f4814f003c0e48baf01b22fca04dc5a5007f00fc5fa85b10cde1f7c892809b014e07248518ac8814f026c01f8bf50b6219bc3ef9125001e2b248b98a63005e3f744fa409b807e2fd42d88b1b014e2b24056800f0bb202bc4fa898f179a036c471837309f61514001809a815f00fc5fa80ad001e029c5f785b10cde1f94362802f14c646e451440ad959200fc5fa85b101aa19ba053cac9007e2fd42d8866f0fbe44940598543007e2fd42d8866f0fbe0e4400780db12062f341ae80fb0d8e14c48f0409d8b5e04a201fc4c3097e00fc564409983b60a54358815e812f003c04a80cd01b500fe5e68be908ba00fc049c0fb19a5022625990788107198473d40799bf2391c2ba8e5880e728142f18a0880e318bc4688f450f9a07e430a406f833e13e4356935b013a0a8202cc0ef00b101b6324868480b7016c26a87a7191501ae44d8ce50b8a1b1482e404d956226940418a18807317446b74013802600e4020c5ad0cdd00e602087df00720512020c7df2422216201cd2110112004c038806f0f7e3272009c013007221240098c690dfa475c0444013807201c40378013107a0134020401380da01bc0098c690dfa475c6674013802601b403788db0b9a01ca020c039002601b40378ccf104500e6009803911be2284325804110d601b403788591b7248448eb81c90e8a0f6c071891a8083010401cc013098601e401c806d012601ac798884c812700e4429806d00de024a035c26700d601bc38b816281274b0c43b4079807221bc036806f2586229a01cc02f097e01e401c806d00de242c4b2801d0ba6333c324871081132164453407980da01bc46985d300e731cc43b4039807201b4038806b00de32343ba91d700e6236c667898080e701c40358c8d0eea1ecc8eb85d300da01bc31585c6807301b4038806f11a6247c48a8cbb0f8a1ce466740138026130c009803900e612ec499403992f601c403787c3007101ce039884300da01ac3818c79114101ce4bd807300261ab4036807100de0afc0fe861f129501ce435804192f622842e8806b00de0734020871504550106038806f0f6600e665d8986802700e40098041130e00e40098041129601b40388cad0a0a25ec03887ec808301e4020807300e201b40448cad097e24e2044c79d0e722162020c22900da01c40378c651c121e641ae87bb0082051445385c90d9e0b7203cc88b097e248c07d8cbf10b1004e01c895f127612fc01e8013008303ec655403980821aac036806b00f208a40288039007a2074262887b01ee3cfc431814a807301b4035806f10b21cd439b877b0e0631e441a8ccb18e6175401c407980e201bc03988590e6a1eec25f892f197624e2039c4bf1109013646b873480832284325898700e201bc63b897a807320ac3ff8816802b005433640298c963402012c003097e0094014803909fa005c026816d013212f423d927702d212ec25f80410bb6150c23382d7186a1e1c03c80e700e6269c49a4073801e156c2d68e271dfe047c7a84041897e0102014c4bf00060b3c014803909fa005c02684bd02d212fc00185db0b760b5c68e8c3500e501d62598934804b0b4416b8024809b000c03a804d05f901d603a804d8bb601342508101000602242a18787102a0a2a044c039002e11ec2a98101000607fc14d800303fe12840268101097e11ec00b80390aa612f400188150abe00c4145895b0b7501e6001801708f619843c3828b03721c2a03ac4a1097612f427e803908f6013407784bf00060b44361898920ca386c03a83a1072e41ac8338175183210f425884ab1bd237848b64075966e2e6457e871f1549013625f803909fa12f4001847b0976128402682d10d86262449b404d8d0618e43188797009a064405289c108e605240ca86e70909013639e83490d0605041be84b3095643c43b587190fb645b40b88c190df61d5c09f8344807312fc01c81570202040c03a800308f6010403c8661062e0b5c3c3828b037234ec026407980f202240208039029e12f404b8092811312ec0208039029e055c08084fd097a000c00b82db08ce02248988889242e089204bc4bd00f216ec020839e812717dc4da408981a6119c2ee842080f3128401c404180060b3a01cc47b24ee0dac014847b24ee12fc0018c2b00ea00e402081cf0e1a156c2aa80e9059e) (q (ReplayFast.packedGroup 6 0x2140418c6100a601bc9228e490cbe0b5c2d986cf04e63dfc93283511119020e029806f248a017c2a18e49010a0b5c9648c6310061a4c34886cf009e16cc02881cf12c20d8405481d50c861b5404185490c2e087c15b89b702d20772042c05300de491402f86cf009e16cc72480510cbe02143d882a5002e020c4b08376810b013c2a1808503be0abc15481d3002e25841b0863b1191021673d8abb071a0312028c08d00a20214037805f00a613cc28186cf248a16cc2a180bf01810146042805f00de01443418053011a0b944f3867b00de014c3678543005e02f436a834f1caa160498e408d810a01bc02f80510592014c08481a5018e023492285b303923b544b389750c1630a4768408d810a01bc02f86c9007a21f46ea80bf15310216037805f00a20b24042407f8126417a028c05f00ca014c037808d0d5639240288aa116f2273c13f811f0bce28fc2e9807e811b01bc02f8053010a1b3c9228803009e1a4428180bf23e61b5487a8e5524160232042c6c900ca2ccc03290270e8a24c45c7407f8ffe2db202fc06f01d6021432d805300be1b3c92285b30a8602f4384835d097e129c36a807f154e00f454d80d309022a7434187ff230501fe03780eb010a014c92285b3097e150c05e86cf0e121b540e4835d00be06a403f8a390ffe01bc04280530b6612fc02f81a90a8602f436787090daa2dd451c802f08662722075c0eb010a01bc029924503922a1c31785cd166903ae0758aa7020e17345cb41078c961a82075c05f010a0bb4037805304da48dc7888745224a49140e4848e810b01bc08384bf00ca01bc3558aa100ca2e4c57c8b3305da2de43248209147e02142e98b6d005e09b4075410780de01945c38af9020e12fc5508b7904fa06a451f81311f9a2dfa098c065154201bc3ff81f116da174c014410780de12fc0328b9315f22ccc1768b8716f219241048a3f04da372c07581c1057e202a032c065020e01bc355816d02620674364406580ca059c2f6806f0ad204c42fb86c9098e060a098c16d00ca1954083816705c201bc35589310b461ed40988de502e9059e03281450c96168c0b7885516de0ea422c8167171105be0378107028a05dc4e8816d05c21aac032802d01d232640ce8b8917022dec28280ff11c2392a083c06502de041c59a4161824a05820b7c0650b9a05bc32589310f9a1ed42b485570b4615e430981eb0c5d05be0b7806482ef05dc2b4816d00ca195403785f70aae168c0c382c902de06042d185690aae05b4325928d005e21520c0c17700de15a40b680650caa17dc2ab85a3030e0b2402982e507b23c640c0846708b6061484e867b13cd061e037805305ca0f6478c8d2f005e21542339087251a116c35581ee830b2cd45978b3114de2caa0c1c4670c96058c6ab4181805e05b20bbc0650ad2079c0bb805f030206ac1768b34830301942f681db0ad217dc2e68de519da1e8a0bbc0530ad205b40f3806500de1aac0288177028a29d454e81db0e7625bc2fc86c90ef22a620bbc05f0c9601bc02986ab00a215a40b681e703b61cec4b785f902ee2154906417780ca2dec5b4877916e901965cb853f02da15a40298aa70c96155c2d185cd1262019434287cd040a1c94309826304da2ce417082450392282a0bac2c900bd05b60b6817504d60c142b485f70aae168c36f82731a3505d60b68305148a17a40e585a3141a192c520887f126220820b6c16d0d9205d450686d9154d05d60ba806f097e15a42d181770c96155c36f417780de1aac0298a3901f605dc2488f910c5a28ec028898d10fe179a0bbc0fb1e3d05d65438a2b1672192c36c417183b601a433f8ef082df2a1c4f5903a80a7176c029816f0b96176413981cb02ce119c5438a99154e2b646888d8a82df014c0b78b350d2e1a3c344869519c228ac0e5822682df192c2e586a0820f36ac95140538bb6041c0b785cb02e22bec0298a4082e3041c0a2416d897e01ba083c1070bc6176c0b6410780de05bc34b86950d1e1a2402f8ce10bb20a040b68107032e0bc44009211260a28340388a3c82df176c0b6806f1bee167416486970d1e172c40185330bee34bc36f81ef0caa28fa0b6cb97154e285c5224167898601ba0b1d1dd0079057e6a2818105bd01be037815f0c8e21fc3d7816282bf01bc323891902ce2bec02087df0f5e215401789d102ae057a0b3c1450b5a37046a282df10aa0724077802f055627440ab8b7a82c71f7c020415f80062dea037c06f15490216325818880df058c4e9808500de2cdc0af82e50bb627e40d1416380de2cdc3258b991b4e4a745b88b9900de2cdc6d38809254601ec4fc8543139a48dc0e487451982449499d8b7c80df2a940af8b9500de274c552864b0b9a1a14392933b16fa2e642f192e100062bf2037c06f17162a940af8b95005e2dc4870807082bf047c521406f954a1ab44808b951732285c52182bf01d22504037815f05ce14420afc0e90d5a0afc0c381bd046e02ca0accfdd1f9e3cfa0abc5ad20aa1d920a7c5ad0ec9052e33a803c829316b410691c8827f07243d7813d8f42399a09cc005018604ce2ec86a901b613ec471837303d9020e2a180830daa157a097ce671b5e287207cc0f9150e2a34544878d028901e64658078818b150c2cb80c51321017e02f8a74813f027c35e80da8253044c0978b4c8227) (ReplayFast.packedGroup 6 0x860478083097e02cc00f8027161a2ad4529827d0041023e04184bf001602cc00f8027012a0d741af8b0d0bb61b3c0f3808f178d02562ed80b300160f94041801f097e01dc01f408f80d219fc04c403f8166009c033800b00a611542d783ab0ece1f4c72f803f0bd225245f54053810a020c25f800b0166007c0138b15007a007413e80fb06be3e12010c0670139002e04184c301061aac03082e301d6014c27f8153005e176404a863905ae19fc2af845303ee31840e9802125ee023c00589b924d50306275802680a702cc0138ba7010603ac5558b6b08ce007c58185af016229242ed80ed00ee07945d4806903b619fc81a401f80c2020c05980c1036a0b8c355815305920be400f84670236192c08885691bee16740138c6d007e1934029411b80c2020c05980c1036a0b8c3558153022237dc2ce80271556174c22b803f0bbe09dc17387d30e3a1eb4969803c8223018404180c1036a37dc16486ab05f20b8c0a985b317522b0c3258dd517c6007e00f82a10602454a060c09b0182041e5a980b3151a009c041808516a203ac089845d01261f342c78b548183020c04d80c1022602cc01385af0a8616cc546865f00ce03ec37b8d932572318c960815c8183020c05980270b5e16cc44184c708ce31b40338e528137020c060809b010a2bbc01e40fd86d60de40ea40eb897e020a06cc5a1004d034e33f86f6815b0bac0d1409b8106130c056809b0166009c030802f01a62e9c325826d0b5e4a82069c061004a018401780b316d6192c2908dd50f4e024c5cd40538bee2fac02990868137020c04d80c1898a009a04dca5b060a026c57640b3898a020a056c5d504d6192c8b8408d8e9a0c2a042c4c3010700fc046808300c200bc00781c900821f7c89287a10106021406c8a8c811b023405680831f1a0102056c08d010a026c041803f0dba073452f408d810602145468145142609ac36e803e810b020c01f85ad09ba48d4042864723421f52042c083007e0184017800f039216b49558083007e16b426e87dd215e1f94362864f00c2051455584c91c7e20e426c803c8107020c5d685d317e22b1c3b1808d0bb601841728083175a1fbc3ea862f23ae440c0e4808516ae00fc2f1807117ce13e4463819f023602ca042cd8b007d020e030802f011901be22b802680c301840378517010615ec202406180c200fc04181a116a9020e041802700de132c563803f00c22d5c11f89f2810702140418061015a2a3456383d3007d02b6056806f0a2e03042bd9336818303041ae80ad01061bac5e540c1815a0dec04180c11796024c3769148818b173407b40c1815a0dec03785170af6020c71781c90722240c00740ad810626744f9808501823b7c4f04085897601ba041c4c300df00fc0378061151a09fc4df808316ae193c99a408380c201bc38289be80df00fc03792f105d61d0c85780830ec62b1c6c588110c022202041c0ad25e21d2c3d684c5018901be0428083010a00fc03789e11ad617344f8406f85d6000c0378992815b00f40308b5113da021611f803e810701844df826d135e27c4788803e80df26743258061041226fa030c06f0106018402087df0ec624c2037c085015a020c03080410fbe4684069806e815b02b40418061008248d43b180e901d6333455540eb8106018405680e9001e07246b9803e815b02b4041876300c201043ef893117c9034e0418061007e193c2d682cd039204cc00740ad810a02b4013808301fa0182056c08300c201043ef8763126212f404180ad00c102160418061007e193c2d681548107020c16484c5097e042404280c1018f04440134085897e2674261803d098a021401340c181ea03ec4f0406180c202344f98ac70ec603d49148725253a03a45d64061958e09fc046821513e6020c01f80031796179c5e5933b0e461eb438186f10e3642bc2e980ff17ce251c0a38521117a146c091812708561184301814d0d4601841798192811b29842ea87630faa440c9748ac68107020c0468ac716321d8c0608a610baa12d2060c03f010602340608bad0ba6176c5638b1904fa27cc3b187d50fb2440c3db86c5018e03fc5e5828d03922fc46f2807b26264594013859d1291031e041808d01822eb42e98ac70ea22c62060c083011a27cc56380c101de03fc0b58bca8183020c0468b19158e0f0c5f8408d811a03044ce815715690306046803f0b5a193c33585cd01590236046803f0c9e16b4060816b01d203bc33585cd018e0b7c58b40c7807e16b426e87e70f5a00f425e80c59e7e009a060c00f039219ac2e98aab1a8a2c0a05fc5db11262682046c5ad007e02342ea80830ec635e2046c08d1426437c529408d807e023425e8026811b193c2d5808d02be47ac512408d8e5e284a041c4c3098a009c25f803f010600f44f68b15003a0dec78d827d0e421c8c44e87b90f1e0d741af8491174e18a42ec86cf0b5e02fc5f14083807e12fc2628027011a13140138083135e278478d827d01f6024c07b92670e461ed42e5835d0f1e1244367862913de16a405fc5e924d902364ce8085930a2ad2041c37b22921bb489280931f1e2c32037d033179101962d085ab00f5017e00e80fb0079016e4ef8bdc80a717a45f9402780de130c03784bf004d0146282805a804f0144032805315422de40138b7e80a7017c0378053248a)))) (q (q (ReplayFast.packedGroup 6 0x534341805d09de11f42a18e910fae0a2407e8137022a0f742ec802280bb05bc05f800f08d604ac02e803980f600e478980a680bb209c7c184ef08fa1a0c2a18e910fae198c14f828901fa08440e9805d261e0c6c47483851ace059c67e86de80a3004428285cd14de046c09e8d8f024e11d4017849500a1046e537813d097a009c22e80030256195c2ce888323a10136325804d189d044e33f8fb281cb0394013409da1ca0a2a04bc12b012a1b6c0974085824202fa008c085012e176c04e80110976253a042c09d0976025c04e8011024602140ab92a90006044a04ec17702aa05dc0088123010a0104175811b0022048c042809d22061e2c0a2816919520a4c1ae81c90c1a40ec03d41778022046c32486850246369c042409d8022048c3a39236800b001404e4099800a026202dc00500b501860028060819f0014067404d800a0132039c00500e5042e002810a80930014024407b800a01ea0bac005115905be00292e482db00143bb4169800a17ba0b3c005134d058e00289de82c30014121415f800a12b20aec0050469056600292e682af00146e94155800a458a0a7c0051239053600288a2829300145ad4147800a2e8a0a1c005161104fe0028a4e827b00145584139800a2d0a099c005176904c600289dc825f001454a412b800a2a0a093c0051579048e0028b62823700145ee4113800a2c92088c00514cd04360028a32820f001453840f9800a21b2076c00516cd03760028bc281b7001460040cb800a2f8205fc00515b902c600289c4813f00145044095800a2862042c005180d014600289a480230014008805117b9004625e801080a3001404b808517fa027c0288a050c921f5488180be810b0014042800b00a228140088c07097a2f740958144802300140a2827f0c96025c04a801117fa027c3ea9103097617bc147409f81d201d2008c095010a145c0084095800a05143258027010a025c603809b03fa2ff46e9845d223101d6002933280a300140a280850016025c603809b17fa00945ee807500a211645df4085800a025c603897d013e2f740588a05028a17bc065933307aa13c44338483267622f439180950e0602140eb829b021205843cf40cb800a027c05881450bde23f202cc7d50fde440c8eb80588163001404f81fd17ba35ac0a2409f812e00940028097140a027c5fe8003097a2c9401381590289027e04b84ef0d064d8204bc005028a047c5364041800a07f2008c00517fa002c0138c07140a1224592814502562f7400180b114d9003e002853b15b900160078005012e072402087df224a48d4323813d0fa90016002800f0006003c065801101da036c0768139001d004602087df224a003c2d6809f03924bf406e8873002103b60028003001d001600784bd0009003e02087df001e050c892864712623224914400f829e003c0a440eb8056212a007c0410fbe4494323802f027e003a06ec00f039204f206dca510bad03562f183c7216e18a42e040cb897a001433286e3013d02fe99d8144813f199c0bf4097812e003c3548f83013d02e69c0800a816b3d7c66340b3820649da052c35f004d02768ce8a1925ca26945588269083900d601a868905c602741228c0908720fa204ec4b707bd00d616b81c9005e027401a8315014900d61c886830d120f0492081e91ebe45641f084470ed60efc142833907b2434489f85b9059e00d439d829504b5027604d84670eae058c3d087250fd20c5408682c90082269a04dc4f9033e0f7c9b0409991fa2af204aca352452049438d86cb09c9021659282f1180d020e34a8a5c80b31e8491481c900b101d607d936680c309fc56e4015804e157c1cf80cb0a8a150c6194005802a001457540158cce0b3c16b86c3000a02140418027017e119c04a855b0b7613ac00a806100e900560e780150ee602d42be409588ce16b40309084800b02140418667004e17641b984fb0ac616b4002877309320b3c16b8f5b0b764ca40654061810607240b185ad0cde1f7c8928daf00c21b04335408f9efe074c2dd81b905dd02160128085149a16b4361808f028a19bc3f286c501ba025454888ea812b19bc3f286c51c7e47d46d282630926058a047c085149a020c2d680b8810b020c0e4802f0b0604bc8e44083801e020c04280db11ce088c35e4085801e020c01785ad239208347334083801e020c354894d11cd020e00785d90b5a199c0138f2f06ba020c042808f0cde20dc3ef408f804e16b4333800f0bb23cbc1ae8083010a1b0c323808f162617342f1934101aa03a4511408f804e16b4333800f0bb23cbc1ae808310ae0216361800f0b5a05148a786690fbe44940428b1117be45cc52b80e9003a493c22e872900160e9c280837d1a6a19842418c9e810b16b48a786690fbe1e2483740838b5a199c2dd91df0a1614f404181450cd21f943ee87b90e4e02144c789b3140e27fc936910d0d3e3c32042cb1117ae279493640838b5a477c490406589e2002a030c6270c9e194c1468a8480a70194013403f8cbe1a02010d07b03ea387a00fc02708ce1b54289400b8016026c08380b30136002c0428b510106007c57284bf022600842ec80f88043020c03080b3003e002c04d84bf00ee491401781c9145e17543178a8c8017002c059802700420d7c1f2808508ce014c22a808300ce00fc2d785b31ca5) (ReplayFast.packedGroup 6 0x5949844027800a04a46b5812e804b009408f812e804b009432580052165009609388bf0e9a0014036400f9b1e00140078059002d003e6c78005001e041c6c5810c801f004450b800e803704e4908874503020bd200cc2e300a21a6a00ac5db0c7e017419f834e8017002c08d80271c45002e04a8e26800f01ac8fd800a800b173400840038a02029a000c4bf00060b3c25f8005097a000425d90eb02ce119c84289351c46046c0444005897e000c16784bf0002001423d84a30a9e12f425d90eb02ce119c0018d29126a4b740738282800b12fc25e8001097643ac0b38467000600142ad82cf126a12cc04240058d2a167425f84bd000e00147974007800212ec87584bf007612f40b3800302860042002c0190b3a001c00a835d097e12f400084bb21d6059c2e98005007a192c0308cdd04c6020a002c4bf097a000401d84fd097643ac0b38467000a005c041864b02b500160268004803312fc25e8001007613f434a859d097643ac0b381311e5e0d7404f802d0021005625f84bd0d2a3cbc000869909fa1a44875800306f21f0462e937b0659001e25f84bd000213f425d90eb02ce119c001801a800b05dc8484001897e12f400180010bb20dcc0028007059e0052003c001000a0dcc25e8c5f097e05aa002c019000a1dcc25f84bd000611ec16782d71be5001600084bf0032012c25e800308f6009408080a1059e0292000c4bf0032127c25e80410202128400380010ace1afc344800500a5001e25f84bd0976059c233847b0082040401880190096001c8428d29011d010600c80c3006312fc00c84bd000611ec2ed80250ee60b3c16b8f5b00f616ec06c84a10029006625e84bf0e26006200dc2d1034a3eda00cc4bb097a12fc23d846702ce001c69480191eb6006a00cc019063e000c070828a8033243425f84bd004a000c0088041097600641688467121a059c0778d2711fa025a00cc10302020094001807d097e12f414d84bb122e119c0b384a1008a001c02480310aca1a3c171847b0036198469d897f229a0062024c4bf00064d2c4ad801b82ba465a003c00324390016001847b0cc224ac95c809c800712fc001847b000a001c25d837306d60dbc09181670eae006c2a187d722ba18840e9814d01f205d40e68fea8037059c03d85bb01b2019c7294007800e12ec0028665000611ec00d804500921a542ec84bd094604149ab811901be150c0569359016a01aa024c47b000619940028007003612f479740458d12063a00dcc6103a60414872868b0945001e001804108f649dc0778005000e07244ba8022800f12ec00184bd008211ec93b80ef0202199479789030d12119c0b39359000e15342dd8645038e01d4018801b0716021415382a5230a4a44662401b820200c41c5831c800f012418d400588f60de405984bd06f2001c02589030976000c0aa80ef008a119c0b3804d11fa001200cc085208a3d7c1a180ce800f000c00c8211002212ec1bc801b08f643ac25184670d2a1a2c01d80d5016a150c4958565030a028c1a182a7000d02d62dd80e9030502b623d80f3016902160429074814b0b5c04740859c4604ac83c407591fa0532030c1570265003627f8075010a014427e8d8f0fde441c0068061113e0042030c08509fa363c00680510252032c1758060810b13f46c786850e9a1fbc8eb84ff027a04e406e862f04fe1a6434a92c505ea02b410b813e80c346f43128186801b13e402884fd001a141400e864909fe04cc34a85d30fde475c0a482eb0d3200f40a5883b034618bc10b8110801b13fc06e85d309f213f4065805100c2192407684ff01ba02140e480a5001a036c0bf40a5819602946a44187a18200420c2c13f142e04f20c1c01102ce119c826909b078e033a06dc45901b5050e09981430cae03720c0c26d027105fe2ce8d3882ef0f1c0084165824a029a016c1650efa00b20b7c33305c2255c1348faa81a7057c16b80e901a505b672b88f71b7505ae06c854300f505a639f80270ead055e44b811082470dbc4d8409582464212011c095001f003c0114137802e025473390b2804f0e64013412b872e009a091c39b004d04861d2802682370e74013406780ce009a08ac395004d03f622e802681d316bc01340d5899e0f8205fc4cf21f5002e272800a814f139c005406b89d2002a02ec48b00150146279800a807713bc00540398906002a016c5cd23e9005e0168683017e399c01c8d8f002e13b49b0803a802f00e400b813d007a11646c78e671a0100e625d803d005a02fc00184bd0256009c23687a51e7d00b6005802d017e014401c402d824e363c00b813d0016399c67287e10f761e6c016403b9b1604ba016c0bf1cce0044007806301aa0b5485e4017817e005c074812f0976399c6c78d8a802f00f400b84bd02d6009c0778f3f0f521bbc8a44017817e00f4028800b001e0044017802d07ca399c0a68d8f002e04bc24183d510ce4b843d787ef02561ed43e687b312d6075c748853d00f6170479185a3040615da00bc0bf007a0144005802d060a1abc00b8c98807312ec01e402382de004405f803b08d604ac0118038807705bc008816d1b1e049c134806b027a176485d86df0e6607242ce916500f5008e25d801104d202fc0b7816d0076008c00588b114de0f0409e84bd0d5243fc0e4823b1082346c85d40238022)) (q (ReplayFast.packedGroup 6 0x14c01f4011808e0042028c02700a20772023c5e9037500fe0048a11008e01d2006c2a50b11001e0068006800700fc001408f821e000a046c0af0005022e006872c811300340964087801a4c2a042c00d11fd020e0068c5881030034614407d9006000a03dc5c3000501e600686b680ef00349564075801a2292039c00d131501c6006882880db0034653406b801a324a034c6cf0005019600691d480c7197c00140618cba000a02ec65b0005016e006812880b300345a04057801a0bfa029c00d05f9014600681a4809b003454b404b8b6e000a024c00d04e5011633f800280831a04001403b8cf2000a01cc02f10c900de00682ca806b003409487930a4100b6001801b0cfe131401640238046000a018c5b3000500a61c780011e49008640980030ce6062a00dc0050071006603380151c4d005e00180e50b3a19fc089897902563ec2008c0010006004401e801d002e0d748f7802f0bb229a43678bfb01b200345ae864b06b217845ff40178022005c00e81bf0079005e2ea85d314d200bc5db4011807a27f4000801101fe03145ff401180061314261800d025209b400e80fd0ced003600180110002006400b867f001a008435582e302a6219431781c911f61ee401481a900362e845238de502e62e7a014c003002e19fc00680210d560b8c0a980190002009c00e82c900222c040388b110bc62c4a010c0030036005c0008019004e007433f8011004203d44eb800501fa03a4033802d006a00c462f40218006000408484c50041008e2628066803700640008027003a11642e980290021006600880fb0006005c164803b0baa173400d8a270006172c00b867f001a0044355817d0032293403280228037000c00b80010cfe00342e58f41002217342e9804102fa014408480650592347401b81e500362ee2020c011008201947c887910e4a0a4c0e48003002e19fc69e80908083000c00b82c9160d00ee07b8010806f000c00b82c9000201dc00180170592021a010c003002e19fc0104017800600dc00b80010212131406340378006131400b800100ce00dc45a85f71c5100de1e28002802f010400182e30d5616e416b815300ce00ec0008037033e00447118017003a11649134041a0b6000a01dc003098a000c01b819f03361aac233846f08760b8c24681528073019c7114037800a019c6e140278986000a00dc5a302e1004600184c3098a00f407e8003002a004425484c3098a1974033801b004e37dc729846705b6047437080e71b261914018c0031bee000435585430bb2079c8628df91182076c04540278006130c008801b098a019c254865d00021aac33f8e2308ce0b6c013811d0dc2039c6c28645078a17640f390c5118201a404540278006004433f84c500ce388c00184c5098619fc7248027017606346478ad309a206b2013ce290a7620b456b401b8006003433f82d68023000c0088003004e131432e8067006e066c01c800d1bee091c72980310e8210f4220801b0b2a01e414c8a7e8073000c0ca865d0cfe388c018843d087e10ec25c8e210072121c05f890e806f000c01382e3098a130c35580370076000c01b84c500ce130c32e8df7048e254c02081e1008a02041898ad31f7e0a6472c8a850d3e1dbc72b40458006131426180010d5607dc2334041800248aa01dc67f05ae0cdc11d85f91acd00de40380028063000c26284c31d41009e00184c3098a00040848031059200ec8768037002a000c190867f001a1aac0338e531b26034446180f1004e0eb41fd816d00c900ee00180310cfe000408484c501d2254a01ac0030cfe13142618467081a102c0114031800204247cf80030002042426284c3133224d2016c06701d2394a013c0030022000c26280030002008c34b800d0d5600b41348026805b000402f80fd0046172c3d58618804f33844ab40238006003400086ab061a0bec4968321000a008c074816e804b0424010402380020424002802180ce03a46c9400d8006131437b8023006a0084006873f022a1cf46058b23091a21c2011c0010212034c3874021800637dc318824706fa1dac1e08a7a8037000c0f389450c7e3902006c1690ded002e0058e1f0016003483d401781f6024c06440158006004626280e8801f000c32d86810d1e150c01986cf075e165c09a8e40801b048483c4007801200844468c29001500162628003800200140018022800b005c001c003000a057c47e4003801a001c001809b005e03ec00e805b00e2051a006c00501ee0262003c0070022285c0854007800a23f2001c00f0006001c058812f0c9200141054003800a001c006800f0006192409b40038c92004434287390e4a24c4400933b0022027c039813105d64c4402b85110d4e049403283c10005003e0078010801b0044006800f8196058c094800502b209b409d8d8a801b0014003800d0c921f540368ce522061ce43dd800f01624cec097400f802224c440085e305d620e44bb80630d4e189c1e085012612049405c400d8c920044076809f00da1c9400681072676005a006c26b040e1072003c005000e032c0b080ed011a01b2003c0110bc6363c0138025001e0034002802d027a053c09f801b00ae4c441758125000e16740c08748800f176c00a8007038a01aa016c5e3001a038c85791d70f660bac4bb913500c61a9c1e086270a02) (q (ReplayFast.packedGroup 5 0x1a740034005800a00040048abf004e00f407e8034801300340078009002a00140338dd0801f05142f18027007a17dc00a8fd5000a022407e802c801b1924026826d1cce45c2005c0050016019c013803d01fa260a005c001001a002c02d80f7018a174c02c8005005e0092006c0010016016c03c80f680170004013800b00fe0072005d0270e961eb4290800501f9000e0228002801300c4004400780b6001c8b840098006009c01b806b0a86017404380cd0bf6129c1c5859325ea0032003c26d00b5000e013800b0012001c0318031000612cc73d400b800e002c00180570579000e004800703be00c400982d70012003c000800700061a3c0fd8543011a01a405e80a9003d003e0078008801700240038017006200cc009800905b6006c005858d0021005e004803101062232009c01305ae002400b8019000e008415b85430402001a010c00700c60e0c259859a8033002400980170062001c03182c1255e000c14b868f00e20e2c05e82e8802f005c0028840802f002401880130012005c00380630b4d005e004858d000a002a009c0050026001c16b8009002e000c00586910d26006415984b321720a24043806d000249aa00cc017094e002a00bc0310011004e16d80568023000408480fd007a007402f80f70c063c02004c023000a00040088d850026008c00280090112370a004c023000e001400482d7002201dc00b8063094e439400c8e1d052a36142598d9f01ae12ac712817b022e1b948e0876119c638840a0801b068a17944ea8d6d02a2370a00cc0010696013c05487f8802f002400280190046005a00cc0c10ab6002a008c007001200040758c628013008c00280090022002c00bc02b1b85004600482d7000a0044010801680231674008401380be22d407e8e290a1e006a008c0231b0a008c2fb8e290002279400280111842004c07d804d1cce03f469c40138bee38a429d80fb13c9002601184ab096600146ed82d700323054003829500520e3c19c8e1d1b3e38946c2804300aa05ec06b81170dca004c0d781b10012350c6ff402b800e05e40324019800e022c03d400780320014013803b05b6047401584b303c2001c00c8005004e00ec16d811d01ce0b5c96e8081005607842a88e8480770064259800505ae002c06080310ab6153c0f392dd01ce047405b85fd007d005e0608085002d007e03080410d1e01a4000801e801f012c0074019800a011c03e803b0031011e0028027008e119c00d805103ce0022023c04703ce13fc017800900a601240559293111a3a1403985d92272156c9948269011e414c095905080a301bc07e81c31761011e0008050807f) (ReplayFast.packedGroup 1 0x60004005800501f6016c1368001000e002c00280fb00b6192c8b885cd000200e464440078002002c00280fb0c96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35853 : (runProg 6 (evenMask 217) (s35853,get4 s35853 0) p35853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h20 h28 h29 h30 h46 h56 h64 h68 h76 h84 h87 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s35853 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R Z7530 u28 28),(R u1 Z6 1)⟩,⟨(R (R u20 Z995 20) u28 28),Z5049,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1955,(R Z5852 u127 127),Z1955,Z1955⟩,⟨(R u56 Z2879 56),(R Z6820 u68 68),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z265,(R Z4272 u90 90),(R Z7757 u28 28),Z265⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5323 u90 90) u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u121 Z2119 121),Z6208,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u122 122),(R Z6917 u16 16),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z473,Z4508,Z473,Z473⟩,⟨(R (R Z1604 u87 87) u127 127),Z5454,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,⟨Z3454,(R Z7136 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4719 u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R Z5683 u117 117),Z1788,Z1788⟩,⟨Z2646,(R Z6735 u68 68),Z2646,Z2646⟩,⟨Z3690,(R Z7333 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4064,(R Z7594 u28 28),(R u65 Z26 65)⟩,⟨Z1088,Z5211,Z1088,Z1088⟩,⟨Z1975,(R (R Z5989 u28 28) u68 68),Z1975,Z1975⟩,⟨(R u57 Z2937 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z297,(R Z4307 u90 90),Z297,Z297⟩,⟨(R Z1365 u28 28),(R Z5358 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2177 108),Z6272,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6976,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z567 12) u16 16) u28 28),Z4558,(R (R (R u12 Z567 12) u16 16) u28 28),(R (R (R u12 Z567 12) u16 16) u28 28)⟩,⟨Z1644,Z5501,Z1644,Z1644⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6536 u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3568,Z7182,Z3568,Z3568⟩⟩,⟨⟨(R Z805 u76 76),(R Z4947 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1831,(R Z5713 u117 117),Z1831,Z1831⟩,⟨(R u56 Z2672 56),(R Z6755 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3756,(R Z7418 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,Z7641,(R u1 Z44 1)⟩,⟨Z1121,(R Z5254 u117 117),Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z6048,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),(R Z6862 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4352,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,(R Z5390 u90 90),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6340 u16 16),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3331,(R Z7069 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z652,Z4631,Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5604 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6612,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3613,Z7224,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),Z4984,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R (R Z5749 u117 117) u127 127),Z1871,Z1871⟩,⟨(R Z2740 u61 61),(R (R Z6782 u16 16) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3806,(R Z7461 u16 16),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4226,Z7725,(R u20 (R u12 Z155 12) 20)⟩,⟨(R u7 Z1149 7),Z5290,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2050 56),Z6124,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6887,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4464,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),Z5432,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,Z6416,Z2339,Z2339⟩,⟨Z3388,Z7093,Z3388,Z3388⟩⟩,⟨⟨Z693,Z4668,Z693,Z693⟩,⟨Z1734,(R Z5646 u127 127),Z1734,Z1734⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6715 u68 68),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3651,Z7290,Z3651,Z3651⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5013,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1922 u117 117),(R Z5788 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2826 56),(R Z6799 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3860,Z7496,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,Z7572,(R u1 Z13 1)⟩,⟨(R u29 Z1038 29),(R Z5056 u127 127),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1960,Z5890,Z1960,Z1960⟩,⟨(R u56 Z2888 56),(R Z6827 u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z270,(R Z4282 u90 90),(R Z7768 u28 28),Z270⟩,⟨(R u121 Z1277 121),(R Z5341 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z6228,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),(R Z6932 u16 16),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4526,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5462,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6500,Z2425,Z2425⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R Z4732 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1799 107),(R Z5689 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2655,(R Z6740 u68 68),Z2655,Z2655⟩,⟨Z3708,Z7364,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4076,Z7605,(R u65 Z30 65)⟩,⟨(R Z1100 u30 30),(R Z5221 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1984 7),(R Z6004 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4318,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,(R Z5363 u90 90),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6292,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3302 126),(R Z6995 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z606,Z4564,Z606,Z606⟩,⟨Z1651,(R Z5508 u127 127),Z1651,Z1651⟩,⟨Z2489,(R Z6552 u28 28),Z2489,Z2489⟩,⟨Z3574,(R Z7194 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R Z809 u76 76),Z4953,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1843 u44 44),Z5727,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u20 Z2676 20),(R Z6759 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3760,(R Z7439 u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4119 u127 127),Z7659,(R u65 Z68 65)⟩,⟨Z1126,Z5260,Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R Z6064 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6868 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4362,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,(R (R Z5396 u90 90) u127 127),Z1427,Z1427⟩,⟨(R u108 Z2282 108),Z6356,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3339,(R Z7073 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4642,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1678 1),Z5612,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2547 121),Z6644,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,(R Z7248 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z864,Z4992,Z864,Z864⟩,⟨Z1888,(R Z5764 u117 117),Z1888,Z1888⟩,⟨(R Z2745 u61 61),(R (R Z6786 u16 16) u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3823,(R Z7469 u16 16),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R Z4240 u117 117),(R Z7735 u28 28),Z194⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5297 u127 127),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2078,Z6144,Z2078,Z2078⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6891 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4474,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u29 Z1554 29),Z5438,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2346,Z6432,Z2346,Z2346⟩,⟨Z3427,Z7100,Z3427,Z3427⟩⟩,⟨⟨Z701,(R Z4694 u117 117),Z701,Z701⟩,⟨(R u114 Z1744 114),Z5653,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2613,(R Z6719 u68 68),Z2613,Z2613⟩,⟨Z3661,(R Z7296 u16 16),Z3661,Z3661⟩⟩,⟨⟨(R Z969 u87 87),Z5019,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1927,(R Z5822 u127 127),Z1927,Z1927⟩,⟨(R u56 Z2830 56),(R Z6806 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3864,Z7503,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3947,Z7582,(R u1 Z18 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5198 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1965,(R Z5960 u68 68),Z1965,Z1965⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6832 u68 68),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4288 u90 90),Z7810,Z289⟩,⟨(R Z1312 u28 28),(R Z5347 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6244,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3202 126),(R Z6940 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,Z4535,Z493,Z493⟩,⟨Z1635,(R Z5469 u117 117),Z1635,Z1635⟩,⟨(R u107 Z2438 107),Z6513,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,Z7155,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),Z4927,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨Z2660,(R Z6745 u68 68),Z2660,Z2660⟩,⟨Z3715,Z7385,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,Z7621,(R u65 Z34 65)⟩,⟨Z1106,(R Z5243 u117 117),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R Z6012 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z6853 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4328,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R Z5371 u90 90),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6308 u16 16),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3317,(R Z7038 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z629,Z4582,Z629,Z629⟩,⟨Z1655,Z5591,Z1655,Z1655⟩,⟨Z2495,(R Z6568 u28 28),Z2495,Z2495⟩,⟨Z3591,(R Z7199 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),Z4959,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,Z5733,Z1847,Z1847⟩,⟨(R u20 Z2686 20),(R (R Z6769 u28 28) u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3764,(R (R Z7445 u16 16) u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,Z4196,(R Z7689 u28 28),Z88⟩,⟨(R u7 Z1135 7),(R Z5267 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6084,Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z6875 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4422,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5402 u90 90) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2308,Z6376,Z2308,Z2308⟩,⟨Z3375,(R Z7077 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z680,(R Z4648 u127 127),Z680,Z680⟩,⟨(R u65 Z1695 65),Z5625,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2590 114),Z6668,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3632,(R Z7255 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u114 Z909 114),(R Z4998 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1897,(R Z5770 u117 117),Z1897,Z1897⟩,⟨(R u62 Z2781 62),(R (R Z6791 u16 16) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,(R Z7481 u16 16),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4254 u90 90),(R Z7741 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5312 u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2082 u120 120),(R Z6176 u16 16),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3102,Z6895,Z3102,Z3102⟩⟩,⟨⟨(R u12 Z444 12),Z4486,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u29 Z1566 29),Z5443,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u126 Z2382 126),Z6452,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,Z7105,Z3437,Z3437⟩⟩,⟨⟨Z705,Z4703,Z705,Z705⟩,⟨(R u114 Z1754 114),Z5661,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2625,(R Z6723 u68 68),Z2625,Z2625⟩,⟨Z3668,(R Z7302 u16 16),Z3668,Z3668⟩⟩,⟨⟨(R u20 Z976 20),(R Z5032 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1937,(R Z5833 u117 117),Z1937,Z1937⟩,⟨Z2839,(R Z6811 u68 68),Z2839,Z2839⟩,⟨Z3874,Z7513,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R Z7589 u28 28),(R u65 Z22 65)⟩,⟨Z1079,(R Z5206 u90 90),Z1079,Z1079⟩,⟨Z1971,(R Z5976 u68 68),Z1971,Z1971⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6838 u68 68),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4298 u90 90) u117 117),Z7832,Z293⟩,⟨Z1358,(R Z5352 u90 90),Z1358,Z1358⟩,⟨(R u108 Z2166 108),(R Z6256 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3209 126),Z6957,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4546,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1640,Z5486,Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6528,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3531,Z7164,Z3531,Z3531⟩⟩,⟨⟨Z794,(R Z4940 u90 90),Z794,Z794⟩,⟨Z1824,(R Z5707 u127 127),Z1824,Z1824⟩,⟨Z2664,(R Z6750 u68 68),Z2664,Z2664⟩,⟨Z3738,(R (R Z7401 u16 16) u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4103,Z7632,(R u1 Z40 1)⟩,⟨Z1115,Z5248,Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z6032,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R Z6857 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4340,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1384,(R Z5377 u90 90),Z1384,Z1384⟩,⟨(R u107 Z2241 107),(R Z6320 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,(R Z7053 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z647,(R Z4587 u127 127),Z647,Z647⟩,⟨Z1659,(R Z5597 u127 127),Z1659,Z1659⟩,⟨Z2500,Z6584,Z2500,Z2500⟩,⟨Z3596,(R Z7205 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),Z4979,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1855 108),(R Z5743 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u114 Z2706 114),(R Z6776 u68 68),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3789,(R (R Z7450 u16 16) u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4210,(R Z7696 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2044 56),Z6108,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3033 57),(R Z6883 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4452,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z5413 u90 90) u117 117),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6400,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,Z7084,Z3382,Z3382⟩⟩,⟨⟨Z689,(R Z4659 u117 117),Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z5631 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2599 114),Z6688,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3644,Z7273,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z922 20),Z5007,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1918 u117 117),Z5781,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z6795 u68 68),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3839,Z7490,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4266 u90 90),(R Z7749 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5317 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z6192,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u108 Z3114 108),Z6900,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4498 u117 117),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1585,Z5449,Z1585,Z1585⟩,⟨(R u126 Z2390 126),Z6468,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R Z7130 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z4708 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1758 114),Z5667,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2635,(R Z6729 u68 68),Z2635,Z2635⟩,⟨Z3674,Z7314,Z3674,Z3674⟩⟩,⟨⟨(R u20 Z983 20),(R Z5038 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1951,Z5845,Z1951,Z1951⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6816 u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3878,Z7521,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7566,(R u1 Z7 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5050 u127 127),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1956,(R Z5864 u117 117),Z1956,Z1956⟩,⟨(R u56 Z2881 56),(R Z6821 u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z267,(R Z4274 u90 90),(R Z7760 u28 28),Z267⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5325 u90 90),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6212,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6918,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,(R Z4510 u127 127),Z484,Z484⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5456,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2403,Z6488,Z2403,Z2403⟩,⟨Z3456,Z7138,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4720 u117 117) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1790 u43 43),Z5685,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2647,(R Z6737 u68 68),Z2647,Z2647⟩,⟨Z3691,Z7347,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4071,(R Z7595 u28 28),(R u65 Z27 65)⟩,⟨Z1092,Z5212,Z1092,Z1092⟩,⟨Z1976,(R (R Z5992 u28 28) u68 68),Z1976,Z1976⟩,⟨(R u57 Z2939 57),(R (R Z6843 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z298,(R Z4308 u90 90),Z298,Z298⟩,⟨Z1368,(R (R Z5359 u90 90) u117 117),Z1368,Z1368⟩,⟨(R Z2187 u122 122),Z6276,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6980,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),Z4559,(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,⟨Z1646,(R Z5502 u127 127),Z1646,Z1646⟩,⟨Z2484,(R Z6544 u28 28),Z2484,Z2484⟩,⟨Z3569,(R Z7189 u16 16),Z3569,Z3569⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4948 u90 90) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1834,Z5715,Z1834,Z1834⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6756 u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3757,(R Z7421 u16 16),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R Z7646 u28 28),(R u1 Z45 1)⟩,⟨Z1123,Z5256,Z1123,Z1123⟩,⟨(R u71 Z2016 71),Z6052,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R Z6864 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4354 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,(R Z5392 u90 90),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6344 u16 16),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3333,(R Z7070 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z657,Z4632,Z657,Z657⟩,⟨(R u1 Z1674 1),Z5606,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6628,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3614,(R Z7238 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z854 65),(R Z4987 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z5752 u127 127),Z1873,Z1873⟩,⟨(R Z2741 u61 61),(R (R (R Z6783 u16 16) u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3808,(R Z7463 u16 16),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4235,Z7732,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1182,(R Z5291 u127 127),Z1182,Z1182⟩,⟨Z2052,Z6128,Z2052,Z2052⟩,⟨(R u121 Z3059 121),Z6888,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4466 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),Z5433,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2342,Z6420,Z2342,Z2342⟩,⟨Z3390,Z7096,Z3390,Z3390⟩⟩,⟨⟨Z696,(R Z4670 u127 127),Z696,Z696⟩,⟨(R Z1735 u50 50),(R Z5648 u117 117),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z6716 u16 16) u68 68),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3654,Z7292,Z3654,Z3654⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5014,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1923 u117 117),Z5818,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2827 56),(R Z6801 u68 68),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3861,Z7499,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3907,Z7577,(R u1 Z15 1)⟩,⟨(R u29 Z1041 29),(R Z5193 u90 90),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1961,Z5918,Z1961,Z1961⟩,⟨(R u56 Z2890 56),(R (R Z6829 u28 28) u68 68),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z271,(R Z4283 u90 90),Z7769,Z271⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5342 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 Z2128 121),Z6232,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),(R Z6934 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4527,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5463 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),Z6504,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3505,Z7147,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R Z4921 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),Z5691,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,(R Z6741 u68 68),Z2657,Z2657⟩,⟨Z3710,Z7370,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4079,Z7612,(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),Z5235,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1986 7),(R Z6005 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z6849 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4319,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,(R Z5365 u90 90),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6296 u16 16),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3303 126),(R Z6996 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u29 Z609 29),Z4570,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1652,Z5587,Z1652,Z1652⟩,⟨Z2490,(R Z6560 u28 28),Z2490,Z2490⟩,⟨Z3575,(R Z7195 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R Z810 u76 76),Z4954,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1844 u44 44),(R Z5728 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2683 56),(R Z6761 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3761,(R Z7442 u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4120 u127 127),Z7672,(R u65 Z69 65)⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨(R u71 Z2022 71),Z6068,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6869 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4364,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5398 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u108 Z2285 108),Z6360,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3341,(R Z7074 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4643,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5613 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6652,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z7249 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u20 Z866 20),Z4994,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1893,Z5766,Z1893,Z1893⟩,⟨Z2772,(R (R Z6787 u16 16) u68 68),Z2772,Z2772⟩,⟨Z3826,(R Z7472 u16 16),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4247,(R Z7736 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1197 56),Z5305,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2079 u120 120),Z6148,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6892,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4476,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u29 Z1557 29),(R Z5439 u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2347,Z6440,Z2347,Z2347⟩,⟨Z3430,Z7101,Z3430,Z3430⟩⟩,⟨⟨Z702,(R Z4695 u117 117),Z702,Z702⟩,⟨(R u114 Z1746 114),Z5655,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2619,(R Z6720 u68 68),Z2619,Z2619⟩,⟨Z3663,(R (R Z7297 u16 16) u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z971 20),(R Z5020 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1928,(R Z5828 u117 117),Z1928,Z1928⟩,⟨(R u56 Z2834 56),(R Z6807 u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3866,Z7507,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3966,Z7583,(R u65 Z19 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5200 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1966,(R Z5964 u68 68),Z1966,Z1966⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6833 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z290,(R Z4294 u90 90),Z7817,Z290⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5348 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z6245,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3203 126),(R Z6941 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z496 12),Z4536,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1637,(R Z5472 u127 127),Z1637,Z1637⟩,⟨(R u107 Z2440 107),Z6516,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,Z7156,Z3524,Z3524⟩⟩,⟨⟨Z754,Z4929,Z754,Z754⟩,⟨Z1819,(R Z5701 u127 127),Z1819,Z1819⟩,⟨Z2661,(R Z6746 u68 68),Z2661,Z2661⟩,⟨Z3733,Z7397,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,Z7622,(R u1 Z36 1)⟩,⟨Z1112,Z5245,Z1112,Z1112⟩,⟨(R u7 Z1993 7),(R Z6020 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6854 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4330,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1378,(R (R Z5372 u90 90) u127 127),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z6312 u16 16) u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3319,Z7039,Z3319,Z3319⟩⟩,⟨⟨Z632,Z4583,Z632,Z632⟩,⟨Z1656,Z5593,Z1656,Z1656⟩,⟨(R u108 Z2497 108),Z6572,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3593,(R Z7200 u16 16),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R Z4962 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1849 108),(R Z5734 u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u114 Z2694 114),(R Z6770 u68 68),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3784,(R (R Z7446 u16 16) u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4203,(R Z7690 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5269,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2036 56),Z6092,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3022 57),(R Z6876 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4427,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5408 u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z6380,Z2310,Z2310⟩,⟨Z3376,(R Z7079 u16 16),Z3376,Z3376⟩⟩,⟨⟨Z681,Z4654,Z681,Z681⟩,⟨(R u65 Z1698 65),Z5627,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2592 114),Z6672,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3635,Z7265,Z3635,Z3635⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5000,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1898,Z5772,Z1898,Z1898⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6792 u16 16) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3831,(R Z7482 u16 16),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4256 u90 90),(R Z7742 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5314 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2083,Z6180,Z2083,Z2083⟩,⟨(R u108 Z3105 108),Z6896,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z447,Z4488,Z447,Z447⟩,⟨(R u29 Z1568 29),Z5444,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u126 Z2384 126),(R Z6456 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3439,Z7122,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1755 114),(R Z5662 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2630,(R Z6724 u68 68),Z2630,Z2630⟩,⟨Z3670,(R Z7304 u16 16),Z3670,Z3670⟩⟩,⟨⟨(R u20 Z977 20),Z5034,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1945 u46 46),(R (R Z5834 u117 117) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2851,(R Z6812 u68 68),Z2851,Z2851⟩,⟨Z3875,Z7515,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4058 u90 90),(R Z7590 u28 28),(R u65 Z23 65)⟩,⟨Z1080,(R (R Z5207 u90 90) u127 127),Z1080,Z1080⟩,⟨Z1972,(R Z5980 u68 68),Z1972,Z1972⟩,⟨(R u57 Z2933 57),(R (R Z6839 u28 28) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z294,(R (R Z4299 u90 90) u117 117),Z7835,Z294⟩,⟨Z1361,(R Z5353 u90 90),Z1361,Z1361⟩,⟨Z2167,Z6260,Z2167,Z2167⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z6961 u28 28),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4547,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1641,(R Z5487 u127 127),Z1641,Z1641⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6529,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3563,Z7165,Z3563,Z3563⟩⟩,⟨⟨Z798,(R Z4941 u90 90),Z798,Z798⟩,⟨Z1825,Z5709,Z1825,Z1825⟩,⟨Z2665,(R Z6751 u68 68),Z2665,Z2665⟩,⟨Z3739,(R Z7412 u16 16),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4104,Z7637,(R u1 Z41 1)⟩,⟨Z1116,Z5250,Z1116,Z1116⟩,⟨(R u71 Z2007 71),Z6036,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),(R Z6858 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,Z4342,Z334,Z334⟩,⟨Z1386,(R (R Z5378 u90 90) u117 117),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6324 u16 16),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3324,(R Z7058 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z649 u93 93),Z4623,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1663 1),Z5598,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2504,Z6592,Z2504,Z2504⟩,⟨Z3609,Z7210,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),Z4980,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1858 108),Z5745,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6777 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3801,(R (R Z7452 u16 16) u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4212,Z7699,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),Z5285,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2045,(R Z6112 u16 16),Z2045,Z2045⟩,⟨(R u121 Z3046 121),Z6884,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4455 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6404,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z7086,Z3384,Z3384⟩⟩,⟨⟨Z690,(R Z4660 u117 117),Z690,Z690⟩,⟨Z1706,Z5636,Z1706,Z1706⟩,⟨(R u114 Z2602 114),Z6708,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3645,Z7276,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z926 20),(R Z5008 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1919,(R Z5782 u127 127),Z1919,Z1919⟩,⟨(R u126 (R u114 Z2816 114) 126),(R (R Z6796 u28 28) u68 68),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3854,(R Z7491 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R Z4267 u90 90),(R Z7752 u28 28),Z247⟩,⟨Z1235,(R Z5319 u90 90),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6196 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3115,Z6909,Z3115,Z3115⟩⟩,⟨⟨(R u12 Z456 12),(R Z4499 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5450 u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u126 Z2391 126),Z6472,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3449,(R Z7131 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R Z4715 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z5668 u117 117),Z1760,Z1760⟩,⟨Z2640,(R Z6731 u68 68),Z2640,Z2640⟩,⟨Z3675,(R Z7322 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u20 Z986 20),Z5040,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1952,(R Z5846 u127 127),Z1952,Z1952⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6817 u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3879,(R Z7522 u28 28),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R Z7568 u28 28),(R u1 Z11 1)⟩,⟨Z1023,(R Z5052 u117 117),Z1023,Z1023⟩,⟨Z1957,(R Z5868 u127 127),Z1957,Z1957⟩,⟨(R u56 Z2884 56),(R Z6822 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z268,(R Z4275 u90 90),(R Z7761 u28 28),Z268⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5326 u90 90) u127 127),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6216,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6920,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4514,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨Z2404,Z6492,Z2404,Z2404⟩,⟨Z3458,Z7142,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),(R Z4730 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1791 u43 43),(R Z5686 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2649,(R (R Z6738 u28 28) u68 68),Z2649,Z2649⟩,⟨Z3696,(R Z7356 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4072,(R Z7596 u28 28),(R u65 Z28 65)⟩,⟨Z1095,Z5214,Z1095,Z1095⟩,⟨Z1977,(R Z5996 u68 68),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4310 u90 90) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,(R Z5361 u90 90),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6284,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6990,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4560,Z599,Z599⟩,⟨Z1649,(R Z5504 u117 117),Z1649,Z1649⟩,⟨(R u108 Z2485 108),(R Z6548 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3570,(R Z7191 u16 16),Z3570,Z3570⟩⟩,⟨⟨(R Z807 u76 76),(R Z4950 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1837,(R Z5716 u127 127),Z1837,Z1837⟩,⟨Z2674,(R Z6757 u68 68),Z2674,Z2674⟩,⟨Z3758,(R Z7428 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R Z7647 u28 28),(R u65 Z66 65)⟩,⟨Z1124,(R Z5257 u127 127),Z1124,Z1124⟩,⟨(R u71 Z2018 71),Z6056,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6866 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4355 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,(R (R Z5393 u90 90) u117 117),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6348 u16 16),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3335,(R Z7071 u16 16),Z3335,Z3335⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4636 u117 117),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u1 Z1675 1),Z5609,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6632,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3615,Z7242,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z5761,Z1876,Z1876⟩,⟨(R Z2743 u61 61),(R (R Z6784 u16 16) u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3809,(R Z7466 u16 16),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4236,(R Z7733 u28 28),(R u12 Z159 12)⟩,⟨(R u20 Z1183 20),(R Z5294 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2058,(R Z6132 u28 28),Z2058,Z2058⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6889,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4470,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),Z5435,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2344,Z6424,Z2344,Z2344⟩,⟨Z3424,(R Z7097 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z699,(R Z4671 u127 127),Z699,Z699⟩,⟨(R u114 Z1741 114),(R (R Z5649 u117 117) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6717 u68 68),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3656,(R Z7293 u16 16),Z3656,Z3656⟩⟩,⟨⟨(R Z967 u84 84),Z5016,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R Z5819 u117 117),Z1924,Z1924⟩,⟨(R u56 Z2828 56),(R Z6804 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3862,Z7500,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3914,(R Z7578 u28 28),(R u1 Z16 1)⟩,⟨Z1046,(R Z5196 u90 90),Z1046,Z1046⟩,⟨Z1962,(R Z5956 u68 68),Z1962,Z1962⟩,⟨(R u56 Z2894 56),(R Z6830 u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z287,(R Z4284 u90 90),Z7798,Z287⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5344 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2136,(R Z6236 u16 16),Z2136,Z2136⟩,⟨(R u126 Z3199 126),(R Z6935 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4528,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1633,Z5465,Z1633,Z1633⟩,⟨(R Z2427 u43 43),Z6508,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3512,Z7150,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),Z4925,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1808 107),(R Z5692 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,(R Z6742 u68 68),Z2658,Z2658⟩,⟨Z3712,Z7377,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4082,Z7613,(R u65 Z32 65)⟩,⟨Z1103,Z5237,Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z6008 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z6850 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1374,(R Z5366 u90 90),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6300 u16 16),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3306 126),(R Z6999 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u29 Z615 29),Z4571,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1653,Z5588,Z1653,Z1653⟩,⟨(R u108 Z2491 108),(R Z6564 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3579,(R Z7196 u16 16),Z3579,Z3579⟩⟩,⟨⟨Z811,Z4956,Z811,Z811⟩,⟨Z1845,Z5730,Z1845,Z1845⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6762 u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3762,(R Z7443 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4191 u90 90),Z7680,(R u65 Z70 65)⟩,⟨Z1128,(R Z5264 u117 117),Z1128,Z1128⟩,⟨(R u71 Z2023 71),Z6076,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z6871 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),(R Z4366 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5399 u90 90) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6364 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3372,(R Z7075 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4644,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5615,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2587 114),Z6656,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3619,(R Z7250 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u20 Z875 20),Z4995,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1894,(R Z5767 u127 127),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6788 u16 16) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3827,(R Z7474 u16 16),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4248,(R Z7739 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5308 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2080 u120 120),Z6168,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6893,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z436,Z4482,Z436,Z436⟩,⟨Z1560,Z5441,Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z6445,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,Z7102,Z3433,Z3433⟩⟩,⟨⟨Z703,(R Z4696 u117 117),Z703,Z703⟩,⟨(R u114 Z1750 114),Z5658,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2620,(R (R Z6721 u28 28) u68 68),Z2620,Z2620⟩,⟨Z3665,(R Z7300 u16 16),Z3665,Z3665⟩⟩,⟨⟨(R u20 Z973 20),Z5029,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1931,Z5830,Z1931,Z1931⟩,⟨Z2836,(R (R Z6808 u28 28) u68 68),Z2836,Z2836⟩,⟨Z3868,Z7510,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3971 u127 127),Z7586,(R u65 Z20 65)⟩,⟨Z1076,(R Z5201 u90 90),Z1076,Z1076⟩,⟨Z1968,(R Z5968 u68 68),Z1968,Z1968⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6834 u68 68),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z291,(R Z4295 u90 90),Z7822,Z291⟩,⟨Z1341,(R Z5350 u90 90),Z1341,Z1341⟩,⟨(R (R Z2162 u44 44) u46 46),Z6248,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3207 126),(R Z6943 u16 16),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4539 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1638,Z5481,Z1638,Z1638⟩,⟨(R Z2451 u127 127),Z6524,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3527,Z7158,Z3527,Z3527⟩⟩,⟨⟨Z787,(R Z4937 u90 90),Z787,Z787⟩,⟨Z1821,(R Z5703 u117 117),Z1821,Z1821⟩,⟨Z2662,(R Z6747 u68 68),Z2662,Z2662⟩,⟨Z3735,(R Z7398 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4095,Z7625,(R u1 Z38 1)⟩,⟨Z1113,(R Z5246 u127 127),Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R Z6024 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z6855 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4332,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,(R Z5374 u90 90),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6313 u16 16),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3320,(R Z7043 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z638,Z4584,Z638,Z638⟩,⟨Z1657,(R Z5594 u117 117),Z1657,Z1657⟩,⟨(R u108 Z2498 108),Z6576,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3594,Z7203,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),Z4964,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1850,Z5736,Z1850,Z1850⟩,⟨(R u114 Z2695 114),(R Z6772 u68 68),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3786,(R (R Z7447 u16 16) u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R Z7691 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5270,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6100,Z2041,Z2041⟩,⟨(R u57 Z3029 57),(R Z6877 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4450,Z387,Z387⟩,⟨(R u29 Z1461 29),(R Z5410 u90 90),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6384,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,(R Z7080 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z682,Z4655,Z682,Z682⟩,⟨(R u65 Z1700 65),(R Z5628 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2596 114),Z6680,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3641,Z7266,Z3641,Z3641⟩⟩,⟨⟨Z917,(R Z5001 u127 127),Z917,Z917⟩,⟨Z1899,(R Z5773 u127 127),Z1899,Z1899⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6793 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3833,(R Z7488 u16 16),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4262 u90 90),(R Z7743 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5315 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),Z6184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3106,Z6898,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z452 12),Z4494,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u29 Z1569 29),Z5446,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7123,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),(R Z4706 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5664,Z1756,Z1756⟩,⟨Z2632,(R Z6725 u68 68),Z2632,Z2632⟩,⟨Z3671,Z7308,Z3671,Z3671⟩⟩,⟨⟨(R u20 Z980 20),(R Z5035 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1948 u46 46),(R Z5837 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6813 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3876,Z7516,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4059 u90 90),(R Z7591 u28 28),(R u65 Z24 65)⟩,⟨Z1082,Z5209,Z1082,Z1082⟩,⟨Z1973,(R Z5984 u68 68),Z1973,Z1973⟩,⟨(R u57 Z2935 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z295,(R (R Z4300 u90 90) u117 117),Z7848,Z295⟩,⟨(R Z1363 u28 28),(R Z5355 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2173 108),Z6264,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3228,Z6964,Z3228,Z3228⟩⟩,⟨⟨(R Z540 u76 76),Z4548,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1642,(R Z5490 u117 117),Z1642,Z1642⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6532,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3564,Z7170,Z3564,Z3564⟩⟩,⟨⟨Z799,(R Z4944 u90 90),Z799,Z799⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨Z2666,(R Z6753 u68 68),Z2666,Z2666⟩,⟨Z3741,(R (R Z7413 u16 16) u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4107 u117 117),Z7638,(R u1 Z42 1)⟩,⟨Z1118,Z5251,Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z6040,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2960 121),(R Z6860 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4344,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R Z5380 u90 90),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6328 u16 16),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3327,Z7062,Z3327,Z3327⟩⟩,⟨⟨(R Z650 u93 93),Z4624,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),Z5600,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6596,Z2507,Z2507⟩,⟨Z3610,(R Z7217 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),Z4981,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1861 108),(R Z5746 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2729,(R (R Z6779 u16 16) u68 68),Z2729,Z2729⟩,⟨Z3803,(R Z7455 u16 16),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4216,Z7705,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5287,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),Z6116,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6885,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4462,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5417 u90 90) u127 127),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6408,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,Z7088,Z3385,Z3385⟩⟩,⟨⟨Z691,Z4666,Z691,Z691⟩,⟨Z1712,(R Z5637 u127 127),Z1712,Z1712⟩,⟨(R u114 Z2605 114),Z6712,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3647,Z7278,Z3647,Z3647⟩⟩,⟨⟨Z943,Z5010,Z943,Z943⟩,⟨(R Z1920 u117 117),(R Z5784 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2818 126),(R Z6797 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,Z7492,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z261,(R Z4268 u90 90),(R Z7753 u28 28),Z261⟩,⟨(R u57 Z1239 57),(R Z5320 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z6200,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3116 108),Z6911,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z458,(R Z4500 u117 117),Z458,Z458⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5452,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z6473,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,(R Z7132 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R Z4716 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨Z2642,(R (R Z6733 u16 16) u68 68),Z2642,Z2642⟩,⟨Z3677,Z7325,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z989 20),(R Z5041 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1953,(R Z5848 u117 117),Z1953,Z1953⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6818 u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3880,(R Z7524 u28 28),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7571,(R u1 Z12 1)⟩,⟨(R u29 Z1032 29),(R (R Z5053 u117 117) u127 127),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1959,(R (R Z5871 u117 117) u127 127),Z1959,Z1959⟩,⟨(R u56 Z2885 56),(R Z6823 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z269,(R Z4276 u90 90),(R Z7762 u28 28),Z269⟩,⟨(R u121 Z1276 121),(R Z5340 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6224,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3195 126),Z6926,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4516,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5460 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2415,(R Z6496 u28 28),Z2415,Z2415⟩,⟨Z3501,Z7145,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R Z4731 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1796 107),Z5688,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2652,(R Z6739 u68 68),Z2652,Z2652⟩,⟨Z3707,(R Z7360 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4074,Z7599,(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R Z5218 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),(R Z6000 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R (R Z6846 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4311 u90 90) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1370,(R (R Z5362 u90 90) u127 127),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6288,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6993 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u29 Z602 29),Z4562,(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z1650,(R (R Z5505 u117 117) u127 127),Z1650,Z1650⟩,⟨(R u108 Z2487 108),(R Z6549 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3572,(R (R Z7192 u16 16) u28 28),Z3572,Z3572⟩⟩,⟨⟨Z808,(R (R Z4951 u90 90) u127 127),Z808,Z808⟩,⟨(R Z1839 u44 44),Z5725,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u20 Z2675 20),(R Z6758 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3759,(R Z7438 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4118 u127 127),(R Z7650 u28 28),(R u65 Z67 65)⟩,⟨Z1125,Z5258,Z1125,Z1125⟩,⟨(R u71 Z2019 71),Z6060,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6867 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4356 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z5395 u90 90),Z1393,Z1393⟩,⟨(R u108 Z2280 108),Z6352,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3337,(R (R Z7072 u16 16) u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4641,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1677 1),Z5610,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6636,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3616,Z7243,Z3616,Z3616⟩⟩,⟨⟨Z859,(R Z4990 u127 127),Z859,Z859⟩,⟨Z1879,Z5763,Z1879,Z1879⟩,⟨(R Z2744 u61 61),(R (R Z6785 u16 16) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3820,(R Z7468 u16 16),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4239 u117 117),(R Z7734 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z1193 20),Z5296,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2077 u120 120),Z6136,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),Z4472,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨Z3425,Z7098,Z3425,Z3425⟩⟩,⟨⟨Z700,(R Z4672 u127 127),Z700,Z700⟩,⟨Z1743,(R Z5652 u127 127),Z1743,Z1743⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6718 u68 68),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3658,(R Z7295 u16 16),Z3658,Z3658⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5017 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1925,Z5821,Z1925,Z1925⟩,⟨(R u56 Z2829 56),(R Z6805 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3863,Z7501,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3931,Z7581,(R u1 Z17 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5197 u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1963,(R Z5957 u68 68),Z1963,Z1963⟩,⟨(R u56 Z2897 56),(R Z6831 u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z288,(R Z4286 u90 90),Z7801,Z288⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5345 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6240,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3201 126),(R Z6939 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4534,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1634,Z5466,Z1634,Z1634⟩,⟨(R u107 Z2428 107),Z6512,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,Z7153,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),Z4926,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,(R Z5698 u117 117),Z1814,Z1814⟩,⟨Z2659,(R Z6743 u68 68),Z2659,Z2659⟩,⟨Z3713,Z7383,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4084,Z7617,(R u65 Z33 65)⟩,⟨Z1105,Z5239,Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6009 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6851 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4324,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1375,(R (R Z5369 u90 90) u117 117),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6304 u16 16),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7036,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z621,(R Z4575 u117 117),Z621,Z621⟩,⟨Z1654,Z5590,Z1654,Z1654⟩,⟨(R u108 Z2493 108),(R Z6565 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3589,(R Z7197 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),Z4958,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1846 108),(R Z5731 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6764 u16 16) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3763,(R (R Z7444 u16 16) u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4192 u90 90),(R Z7688 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z6081,Z2024,Z2024⟩,⟨(R u57 Z3019 57),(R Z6872 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4367 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5401 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z6368,Z2295,Z2295⟩,⟨Z3373,(R Z7076 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z679,(R Z4646 u127 127),Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z5616 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2589 114),Z6664,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3620,(R Z7252 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u114 Z897 114),Z4997,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1895,Z5769,Z1895,Z1895⟩,⟨(R u62 Z2780 62),(R (R Z6790 u16 16) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3829,(R Z7476 u16 16),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4251 u127 127),(R Z7740 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z5309 u117 117) u127 127),Z1222,Z1222⟩,⟨(R Z2081 u120 120),Z6172,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6894,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨(R u29 Z1564 29),(R Z5442 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 Z2380 126),Z6448,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3434,Z7104,Z3434,Z3434⟩⟩,⟨⟨Z704,Z4702,Z704,Z704⟩,⟨(R u114 Z1752 114),(R Z5659 u117 117),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2623,(R Z6722 u68 68),Z2623,Z2623⟩,⟨Z3666,(R Z7301 u16 16),Z3666,Z3666⟩⟩,⟨⟨(R u20 Z974 20),Z5031,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1934,(R Z5831 u127 127),Z1934,Z1934⟩,⟨Z2837,(R Z6810 u68 68),Z2837,Z2837⟩,⟨Z3873,(R Z7512 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4055,(R Z7588 u28 28),(R u65 Z21 65)⟩,⟨Z1077,(R (R Z5204 u90 90) u117 117),Z1077,Z1077⟩,⟨Z1969,(R (R Z5972 u16 16) u68 68),Z1969,Z1969⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6837 u68 68),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z292,(R Z4296 u90 90),Z7825,Z292⟩,⟨Z1355,(R (R Z5351 u90 90) u127 127),Z1355,Z1355⟩,⟨(R u108 Z2164 108),Z6252,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3208 126),Z6948,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4540 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1639,(R Z5484 u117 117),Z1639,Z1639⟩,⟨Z2454,Z6525,Z2454,Z2454⟩,⟨Z3528,Z7161,Z3528,Z3528⟩⟩,⟨⟨Z788,(R Z4939 u90 90),Z788,Z788⟩,⟨Z1822,(R (R Z5704 u117 117) u127 127),Z1822,Z1822⟩,⟨Z2663,(R (R Z6749 u16 16) u68 68),Z2663,Z2663⟩,⟨Z3737,(R Z7400 u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,Z7626,(R u1 Z39 1)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z6028 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z6856 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4338,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1381,(R Z5375 u90 90),Z1381,Z1381⟩,⟨(R u107 Z2233 107),(R Z6316 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,Z7050,Z3321,Z3321⟩⟩,⟨⟨(R Z646 u93 93),(R Z4586 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1658,Z5596,Z1658,Z1658⟩,⟨(R u108 Z2499 108),Z6580,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3595,Z7204,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),(R Z4965 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1852 108),(R Z5737 u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2700,(R Z6773 u68 68),Z2700,Z2700⟩,⟨Z3787,(R (R Z7448 u16 16) u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4208,(R Z7695 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5273 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2042 56),Z6104,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3031 57),(R Z6881 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4451,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u29 Z1464 29),(R (R Z5411 u90 90) u127 127),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6392,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z7082,Z3380,Z3380⟩⟩,⟨⟨Z683,Z4656,Z683,Z683⟩,⟨(R u65 Z1701 65),Z5630,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2598 114),Z6685,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3642,Z7267,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z919 20),Z5002,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1902,(R Z5779 u117 117),Z1902,Z1902⟩,⟨(R u62 Z2792 62),(R Z6794 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3835,Z7489,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4263 u90 90),(R Z7746 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5316 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2100 57),Z6188,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u108 Z3107 108),Z6899,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u12 Z453 12),Z4496,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1578,Z5447,Z1578,Z1578⟩,⟨(R u126 Z2388 126),Z6464,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z7128 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R Z4707 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1757 114),Z5665,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2634,(R Z6726 u68 68),Z2634,Z2634⟩,⟨Z3672,Z7309,Z3672,Z3672⟩⟩,⟨⟨(R u20 Z982 20),Z5037,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1950 u46 46),(R Z5843 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6815 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3877,Z7520,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u90 90),(R Z7592 u28 28),(R u65 Z25 65)⟩,⟨Z1083,Z5210,Z1083,Z1083⟩,⟨Z1974,(R Z5988 u68 68),Z1974,Z1974⟩,⟨(R u57 Z2936 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z296,(R Z4306 u90 90),Z7852,Z296⟩,⟨(R Z1364 u28 28),(R Z5356 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2175 108),Z6268,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3231,(R Z6972 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z548 12),(R Z4551 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1643,(R Z5493 u127 127),Z1643,Z1643⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6533 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3566,Z7176,Z3566,Z3566⟩⟩,⟨⟨Z800,(R Z4945 u90 90),Z800,Z800⟩,⟨Z1830,Z5712,Z1830,Z1830⟩,⟨(R u56 Z2671 56),(R (R Z6754 u28 28) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3754,(R Z7417 u16 16),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4108 u117 117),Z7640,(R u1 Z43 1)⟩,⟨Z1119,Z5253,Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R Z6044 u16 16),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z6861 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R (R Z5381 u90 90) u127 127),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6332 u16 16),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3328,(R Z7068 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u93 93),Z4630,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1669 1),Z5601,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7222,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),Z4983,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u68 68),(R Z5748 u117 117),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2735,(R (R Z6780 u16 16) u68 68),Z2735,Z2735⟩,⟨Z3805,(R Z7459 u16 16),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4224,Z7721,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5288 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2049 56),Z6120,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z3048 121),(R Z6886 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4463,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5431,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2336,(R Z6412 u28 28),Z2336,Z2336⟩,⟨Z3386,Z7090,Z3386,Z3386⟩⟩,⟨⟨Z692,Z4667,Z692,Z692⟩,⟨Z1723,Z5645,Z1723,Z1723⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6713 u68 68),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3649,Z7285,Z3649,Z3649⟩⟩,⟨⟨Z958,(R Z5011 u127 127),Z958,Z958⟩,⟨(R Z1921 u117 117),(R (R Z5785 u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2825,(R Z6798 u68 68),Z2825,Z2825⟩,⟨Z3859,Z7494,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z264,(R Z4270 u90 90),(R Z7754 u28 28),Z264⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5322 u90 90),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u121 Z2117 121),Z6204,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3117 108),Z6912,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z459,Z4506,Z459,Z459⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5453 u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2394 126),Z6476,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3452,(R Z7135 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4718 u117 117) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1787 u43 43),Z5682,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2645,(R Z6734 u68 68),Z2645,Z2645⟩,⟨Z3689,Z7326,Z3689,Z3689⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5047 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1954,(R (R Z5849 u117 117) u127 127),Z1954,Z1954⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6819 u28 28) u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3881,(R Z7529 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35853 ok35853)
