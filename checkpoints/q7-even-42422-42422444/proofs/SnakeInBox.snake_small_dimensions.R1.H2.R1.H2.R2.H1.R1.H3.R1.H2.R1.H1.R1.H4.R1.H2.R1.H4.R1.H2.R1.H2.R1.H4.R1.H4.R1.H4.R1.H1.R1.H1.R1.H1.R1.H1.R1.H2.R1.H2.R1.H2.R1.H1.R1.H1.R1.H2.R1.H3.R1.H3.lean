import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29150 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 112161730035756) (lf 548869) (lf 548869)) (node (lf 19864518664) (lf 900825484362317888) (lf 19864518664) (lf 19864518664)) (node (lf 6375989319) (lf 1130511271360757822) (lf 6375989319) (lf 6375989319)) (node (lf 210014103650366) (lf 1071984265669754916) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 95118293049477) (lf 1035953269090599012) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824099) (lf 125359359623268) (lf 12550824099) (lf 12550824099)) (node (lf 15034163400) (lf 882793492458504200) (lf 15034163400) (lf 15034163400)) (node (lf 3277119) (lf 1044953873959813188) (lf 3277119) (lf 3277119))) (node (node (lf 3691241495) (lf 1026920777309929524) (lf 3691241495) (lf 3691241495)) (node (lf 864796144299327662) (lf 138001997414408) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 56631493189671) (lf 7674611223571009454092) (lf 56631493189671) (lf 56631493189671)) (lf 3473785)) (node (node (lf 12819095707) (lf 9150449851752004452406) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 1130496975293464602) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 7969732112650693017622) (lf 2023669) (lf 2023669)) (lf 102260353220619))) (node (node (node (lf 1597579) (lf 126454307012660) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 105560230510656) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416017) (lf 1130517869235929162) (lf 5436416017) (lf 5436416017)) (node (lf 3260685) (lf 1044949473899970598) (lf 3260685) (lf 3260685))) (node (node (lf 1695883) (lf 918834391084875820) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 126458870415446) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195679) (lf 972868784883023880) (lf 123710025195679) (lf 123710025195679)) (lf 3342667)) (node (node (lf 2214764553) (lf 1035933474257109044) (lf 2214764553) (lf 2214764553)) (node (lf 12953526433) (lf 134702523580428) (lf 12953526433) (lf 12953526433)) (node (lf 9076870068535266394278) (lf 7305631310497920057364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 94568469331979)) (node (node (lf 1008894837821505680) (lf 123159933534262) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119311039013063) (lf 138001058627616) (lf 119311039013063) (lf 119311039013063)) (node (lf 2040053) (lf 7969849206241004863510) (lf 2040053) (lf 2040053)) (lf 109960491614280))) (node (node (node (lf 13221601413) (lf 1116994972639232058) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 112163608510536) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 675621309442588680) (lf 14698569923) (lf 14698569923)) (node (lf 3326235) (lf 936856486981271620) (lf 3326235) (lf 3326235))) (node (node (lf 1187981) (lf 900814489246040108) (lf 1187981) (lf 1187981)) (node (lf 16644571321) (lf 1035953273654001764) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214564909264) (lf 891817184522125320) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3514795)) (node (node (lf 120407060603027) (lf 14630436916) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 138001058529300) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 7969759133148945661972) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10469851147)) (node (node (lf 15235113123) (lf 8486367067296275890234) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 1130514568150859812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136356019617974) (lf 7969759136447480545306) (lf 136356019617974) (lf 136356019617974)) (lf 15033090059))) (node (node (node (lf 598025) (lf 125358017052772) (lf 598025) (lf 598025)) (node (lf 16040583343) (lf 123158724952136) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 738672804676943880) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522861) (lf 127558248497246) (lf 3522861) (lf 3522861))) (node (node (lf 12013723795) (lf 123159933452332) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 134700509380616) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 999913472794427400) (lf 1876069) (lf 1876069)) (lf 3375473)) (node (node (lf 1302559) (lf 126450951569460) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 134702523662358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927759) (lf 7969930269934786052116) (lf 7449927759) (lf 7449927759)) (lf 9060401204)) (node (node (lf 1368103) (lf 123157785264186) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1130507971483648042) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445854497302812360888) (lf 1044942876427452448) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 15033491562)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922482765021228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 900825485704495168) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 1130522266477199422) (lf 14027448519) (lf 14027448519)) (node (lf 141303889002688) (lf 891813892429758502) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6346382602072256233604) (lf 1117019161895043174) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328347856916) (lf 1035953272311824484) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354476007624) (lf 999887084514967560) (lf 136354476007624) (lf 136354476007624)) (node (lf 3408193) (lf 7969930297422576746566) (lf 3408193) (lf 3408193))) (node (node (lf 100615985488019) (lf 112162668757044) (lf 100615985488019) (lf 100615985488019)) (node (lf 860289795624386718) (lf 138003205521416) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012121219110) (lf 972878683977744396) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3219847)) (node (node (lf 14966841503) (lf 1008916279908171830) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 1130512368456482842) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007219) (lf 7969741119849947774998) (lf 2007219) (lf 2007219)) (lf 102261695397899))) (node (node (node (lf 7158066364012550996100) (lf 112162401124406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 1035947773948379200) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573321) (lf 1130525566220091472) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244303) (lf 1071984265803972646) (lf 3244303) (lf 3244303))) (node (node (lf 1433759) (lf 9150404810258172526636) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 1117018059967332438) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269275294) (lf 909820588183601160) (lf 123160269275294) (lf 123160269275294)) (lf 3391829)) (node (node (lf 1261056276323024916) (lf 109956934729780) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1153027620231119008) (lf 1130514566540247052) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870067985174806694) (lf 828752501322055700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100066028216374)) (node (node (lf 2885984291) (lf 1117012566570106934) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035269) (lf 1130514567882424352) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121147495) (lf 7969885235038023893014) (lf 8121147495) (lf 8121147495)) (lf 1117002667811340360))) (node (node (node (lf 1105927) (lf 123158188490816) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 112163608674376) (lf 4228243495) (lf 4228243495)) (node (lf 680005) (lf 747678904554258440) (lf 680005) (lf 680005)) (node (lf 3260711) (lf 936857586492899398) (lf 3260711) (lf 3260711))) (node (node (lf 1712273) (lf 8486403088396713525292) (lf 1712273) (lf 1712273)) (node (lf 1414164371814629402) (lf 1117019166458445926) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214162190496) (lf 909834881834975240) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3457381)) (node (node (lf 8043492070650799079562) (lf 136347495612468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 1130514567077117972) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 936849887495585812) (lf 15906676909) (lf 15906676909)) (lf 819749693805658123)) (node (node (lf 3557138469) (lf 981894682412384314) (lf 3557138469) (lf 3557138469)) (node (lf 8043708269824413548682) (lf 1130496976098770982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161176) (lf 7969732118148251156512) (lf 206716307161176) (lf 206716307161176)) (lf 126450683002891))) (node (node (node (lf 352267) (lf 14631010390) (lf 352267) (lf 352267)) (node (lf 12886327468) (lf 1035937872572366920) (lf 12886327468) (lf 12886327468)) (node (lf 1777753) (lf 855766396733407240) (lf 1777753) (lf 1777753)) (node (lf 3473717) (lf 7969876249829001691198) (lf 3473717) (lf 3473717))) (node (node (lf 7748434236364146507923) (lf 1026943871886327852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341807) (lf 134701180551176) (lf 4228341807) (lf 4228341807)) (node (lf 1603336999258325028) (lf 1071975465952673800) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 6375612447) (lf 837769592020877366) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 1130511268676403222) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 8781623037976501747732) (lf 131407076245678) (lf 131407076245678)) (lf 9060565044)) (node (node (lf 6912663591) (lf 1035947773545726010) (lf 6912663591) (lf 6912663591)) (node (lf 936861435992506508) (lf 1130525563669954602) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056411) (lf 882806693040783396) (lf 2056411) (lf 2056411)) (lf 136354475368568)))) (node (node (node (node (lf 1335429) (lf 102265050841140) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 123158994092096) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 1130534361105285182) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 999900283486847014) (lf 3350935) (lf 3350935))) (node (node (lf 81605370723245044590002182) (lf 864785690750517292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 1117019165116268646) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 882795691481792520) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3547567) (lf 1044953874094030918) (lf 3547567) (lf 3547567))) (node (node (lf 100066162565254) (lf 102261695397940) (lf 100066162565254) (lf 100066162565254)) (node (lf 175926223028256) (lf 138004682096648) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726957799) (lf 6124994653782087483412) (lf 135805726957799) (lf 135805726957799)) (lf 3408255)) (node (node (lf 106113677910173) (lf 112162400550966) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 1130525562596212762) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 882806692101259286) (lf 2023603) (lf 2023603)) (lf 105558888153099))) (node (node (node (lf 4630585349) (lf 1035927980323160118) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 123158188081216) (lf 15906218155) (lf 15906218155)) (node (lf 123709085524113) (lf 134705745477726) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227927) (lf 7969876238833885413418) (lf 3227927) (lf 3227927))) (node (node (lf 1187857) (lf 9150422824656682041388) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 15034171498) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179297) (lf 108863999754248) (lf 123710025179297) (lf 123710025179297)) (lf 3359063)) (node (node (lf 10404224882845061103626) (lf 109958276907060) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033746499) (lf 1103464382010146836) (lf 5033746499) (lf 5033746499)) (node (lf 136904835899593) (lf 8191093040436098662420) (lf 136904835899593) (lf 136904835899593)) (lf 109961632866376)) (node (node (lf 11208532131) (lf 9150611981338590085174) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819716) (lf 1130525562998865952) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974935) (lf 8191327228716233981974) (lf 974935) (lf 974935)) (lf 14631403531))) (node (node (node (lf 581639) (lf 109961632464968) (lf 581639) (lf 581639)) (node (lf 1433767) (lf 1026930672914841672) (lf 1433767) (lf 1433767)) (node (lf 565269) (lf 891794094777597960) (lf 565269) (lf 565269)) (node (lf 3457321) (lf 1071965575314260038) (lf 3457321) (lf 3457321))) (node (node (lf 1812127763) (lf 123158993928236) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 1117018059967381604) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778806339) (lf 1071964470836232200) (lf 6778806339) (lf 6778806339)) (lf 3424615)) (node (node (lf 88521223397525) (lf 14630600756) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713432342723) (lf 138004279754772) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449960551) (lf 7305793440084505690132) (lf 7449960551) (lf 7449960551)) (lf 112161729118219)) (node (node (lf 55528357404677) (lf 900822187169611834) (lf 55528357404677) (lf 55528357404677)) (node (lf 981897982089117834) (lf 1130511269750145062) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905775456473) (lf 7969741125347505913888) (lf 136905775456473) (lf 136905775456473)) (lf 126458467762187))) (node (node (node (lf 1400971) (lf 125358956576868) (lf 1400971) (lf 1400971)) (node (lf 12886311056) (lf 126457528238166) (lf 12886311056) (lf 12886311056)) (node (lf 5973401673) (lf 936831191234035720) (lf 5973401673) (lf 5973401673)) (node (lf 3408183) (lf 7674737355146901635140) (lf 3408183) (lf 3408183))) (node (node (lf 85771907383428) (lf 1026915280154820652) (lf 85771907383428) (lf 85771907383428)) (node (lf 96111964126363120197550110) (lf 134701583253512) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307766132901) (lf 7453178237092054122508) (lf 130307766132901) (lf 130307766132901)) (lf 3424627)) (node (node (lf 4228112407) (lf 837769593363054646) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 1103500666028621846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 24696963152) (lf 6051252714582900473878) (lf 24696963152) (lf 24696963152)) (lf 864791188308672523)) (node (node (lf 127005875364007) (lf 123157785428026) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 134703329247300) (lf 1695823) (lf 1695823)) (node (lf 2105589) (lf 127555698196516) (lf 2105589) (lf 2105589)) (lf 1117018059967332363)))) (node (node (node (node (lf 1335431) (lf 10469687348) (lf 1335431) (lf 1335431)) (node (lf 837765199746654346) (lf 119859653034048) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040845519) (lf 1130517868967493702) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 7674728331454972461094) (lf 3383707) (lf 3383707))) (node (node (lf 1433745) (lf 123156845461548) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 126458467762262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 127554354970632) (lf 1826911) (lf 1826911)) (node (lf 3424585) (lf 1044953874765119568) (lf 3424585) (lf 3424585))) (node (node (lf 5972877333) (lf 105558888153140) (lf 5972877333) (lf 5972877333)) (node (lf 141300197744825) (lf 1130491476795719692) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805324288167) (lf 7674521155976508391444) (lf 135805324288167) (lf 135805324288167)) (lf 3539327)) (node (node (lf 123705863938193) (lf 1117004869988712502) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101460473106039078920) (lf 1130493677161185312) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859795) (lf 999900282413105174) (lf 1859795) (lf 1859795)) (lf 112163608395787))) (node (node (node (lf 2483200005) (lf 102265051070522) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 9150611986836148224064) (lf 15906218149) (lf 15906218149)) (node (lf 1008921229187940496) (lf 666609712007053320) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162395) (lf 972881985465417790) (lf 3162395) (lf 3162395))) (node (node (lf 2214731785) (lf 1008911881190506540) (lf 2214731785) (lf 2214731785)) (node (lf 12886417590) (lf 1117018066544164964) (lf 12886417590) (lf 12886417590)) (node (lf 141302345441489) (lf 122058139484168) (lf 141302345441489) (lf 141302345441489)) (lf 3490135)) (node (node (lf 87421711769747) (lf 15034056756) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 1130491477332590612) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093896) (lf 7674593213570546450452) (lf 136355080093896) (lf 136355080093896)) (lf 10470121558)) (node (node (lf 11476983971) (lf 918839889582620730) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766045380) (lf 134702523777060) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7986667575) (lf 7231889373497756303386) (lf 7986667575) (lf 7986667575)) (lf 136353133158520))) (node (node (node (lf 73733) (lf 109961632628808) (lf 73733) (lf 73733)) (node (lf 12819226795) (lf 1026940575230492744) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 999880487445102600) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375405) (lf 1071971072872398928) (lf 3375405) (lf 3375405))) (node (node (lf 10403094675) (lf 1026915279752052780) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 134700106678280) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789603) (lf 127556636950536) (lf 15369789603) (lf 15369789603)) (lf 3441003)) (node (node (lf 87971467575444) (lf 136354475212852) (lf 87971467575444) (lf 87971467575444)) (node (lf 125907571875973) (lf 1103472078725873686) (lf 125907571875973) (lf 125907571875973)) (node (lf 909359) (lf 7674737328758622568468) (lf 909359) (lf 909359)) (lf 94565113888779)) (node (node (lf 125355869642914) (lf 1035940076964331578) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871749) (lf 1130525563401519142) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956185273) (lf 936849888300892192) (lf 141303956185273) (lf 141303956185273)) (lf 125359359058020))) (node (node (node (lf 1206973497100812292) (lf 125359359230052) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959873587) (lf 125358956970084) (lf 3959873587) (lf 3959873587)) (node (lf 991321) (lf 1071939182068416520) (lf 991321) (lf 991321)) (node (lf 3440955) (lf 7969903274725300846660) (lf 3440955) (lf 3440955))) (node (node (lf 85771907383428) (lf 900819985864507444) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691372719) (lf 134702925594632) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003056068993060733092) (lf 1044926382410612748) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375481)) (node (node (lf 10805829783) (lf 981890284097372214) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 1130534358420930582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 1044923084546768918) (lf 811091) (lf 811091)) (lf 1035927978913873974)) (node (node (lf 1035927981531652230) (lf 1035930175990972474) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449747535) (lf 138003608961118) (lf 7449747535) (lf 7449747535)) (node (lf 7449862207) (lf 7969930278730879074340) (lf 7449862207) (lf 7449862207)) (lf 136347495776267))))) (node (node (node (node (node (lf 286739) (lf 119858311430188) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 981894682815037504) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1130512370872401982) (lf 7449731143) (lf 7449731143)) (node (lf 17249018081) (lf 828755801064947750) (lf 17249018081) (lf 17249018081))) (node (node (lf 112710479093893) (lf 125354795417700) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824083) (lf 126458871251046) (lf 12550824083) (lf 12550824083)) (node (lf 16644833497) (lf 891800691847462920) (lf 16644833497) (lf 16644833497)) (node (lf 3309887) (lf 8781623064364780814404) (lf 3309887) (lf 3309887))) (node (node (lf 5838725143) (lf 100062672109620) (lf 5838725143) (lf 5838725143)) (node (lf 864796144299327646) (lf 138002265882632) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029808136231) (lf 8191120057635816423436) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 14966579355) (lf 918844287360761910) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 138001058578458) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056437) (lf 1044925283570057238) (lf 2056437) (lf 2056437)) (lf 119859250815034))) (node (node (node (lf 1335443) (lf 10469851188) (lf 1335443) (lf 1335443)) (node (lf 1351104630041640972) (lf 1116998268757917760) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1513254010252492816) (lf 1130525565817438282) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3326221) (lf 8191327237512327004198) (lf 3326221) (lf 3326221))) (node (node (lf 1302663) (lf 981884785868062764) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 15033253974) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373646) (lf 127554489204744) (lf 123160269373646) (lf 123160269373646)) (lf 3178833)) (node (node (lf 5972959253) (lf 105560230330420) (lf 5972959253) (lf 5972959253)) (node (lf 17248559289) (lf 1130507969470382092) (lf 17248559289) (lf 17248559289)) (node (lf 8781695141208057757862) (lf 7674566191972782178324) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 10470088756)) (node (node (lf 1008911880453079184) (lf 1026940574022533174) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035271) (lf 1130507970812559392) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007269) (lf 7674728322658879438870) (lf 2007269) (lf 2007269)) (lf 123158725189704))) (node (node (node (lf 11074183301) (lf 112163072213056) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 123158994157640) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 693635708220506120) (lf 14698569875) (lf 14698569875)) (node (lf 3277089) (lf 972885284000301124) (lf 3277089) (lf 3277089))) (node (node (lf 14026940557) (lf 981894681472860204) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 125359358820452) (lf 1531963) (lf 1531963)) (node (lf 1013431976446263456) (lf 972881979022753800) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375461)) (node (node (lf 120409073885339) (lf 125351037157428) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 1130507970007253012) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 855785094202769428) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 136349911933048)) (node (node (lf 8338730055520019054755) (lf 9150449853951027707962) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 1130525563267301412) (lf 120410416455883) (lf 120410416455883)) (node (lf 2039929) (lf 972878684917268506) (lf 2039929) (lf 2039929)) (lf 125353386082390))) (node (node (node (lf 1138699) (lf 126457528680550) (lf 1138699) (lf 1138699)) (node (lf 12953444525) (lf 1117015866312949832) (lf 12953444525) (lf 12953444525)) (node (lf 103367511432038939215151174) (lf 747680004065902600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375413) (lf 1071978769453793374) (lf 3375413) (lf 3375413))) (node (node (lf 14161207443) (lf 1026940573351444524) (lf 14161207443) (lf 14161207443)) (node (lf 4362592315) (lf 137999044263944) (lf 4362592315) (lf 4362592315)) (node (lf 195719848542276) (lf 127557308121096) (lf 195719848542276) (lf 195719848542276)) (lf 3408241)) (node (node (lf 2214846491) (lf 1117019159478976564) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878448541828) (lf 138001058545686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040902862) (lf 1044949472692011028) (lf 16040902862) (lf 16040902862)) (lf 15033491508)) (node (node (lf 6912532515) (lf 1035930175722405946) (lf 6912532515) (lf 6912532515)) (node (lf 130306155323533) (lf 1130512369530224682) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445854497302812229816) (lf 1044943975939096608) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 15033253899)))) (node (node (node (node (lf 1106053) (lf 94568469839916) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 9150485886046581620800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 1130525565012131902) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 909828290939273254) (lf 3195139) (lf 3195139))) (node (node (lf 7526974222789667537028) (lf 136349911810154) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387137825643986964) (lf 125358016643172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 127554086502408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440961) (lf 8191291226307494019142) (lf 3440961) (lf 3440961))) (node (node (lf 819742003734659206) (lf 119859250151476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 138003608223752) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 1071957875780075532) (lf 131407277777123) (lf 131407277777123)) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 8412616117599299239990) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453641) (lf 1130514567479771162) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056439) (lf 8191102048734865047574) (lf 2056439) (lf 2056439)) (lf 1116994970222805003))) (node (node (node (lf 1089541) (lf 100066027814966) (lf 1089541) (lf 1089541)) (node (lf 164929764360204) (lf 119859653197888) (lf 164929764360204) (lf 164929764360204)) (node (lf 123709085556937) (lf 1130534362313244752) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260687) (lf 882806693443436586) (lf 3260687) (lf 3260687))) (node (node (lf 1695903) (lf 837764094462738476) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 126450951569494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177917086) (lf 972870983906312200) (lf 122610177917086) (lf 122610177917086)) (lf 3473749)) (node (node (lf 1261056275651919880) (lf 119860189790260) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1597507) (lf 1130517865075179532) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 7305649324896429572116) (lf 136904835916005) (lf 136904835916005)) (lf 100066028249142)) (node (node (lf 2886000675) (lf 1026943872557416502) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906181) (lf 1130517866417356832) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121147479) (lf 7969930271034297679894) (lf 8121147479) (lf 8121147479)) (lf 1117002668079775816))) (node (node (node (lf 73735) (lf 1035933477881299008) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1117004871196672072) (lf 7449468967) (lf 7449468967)) (node (lf 729157) (lf 101165002031112) (lf 729157) (lf 729157)) (node (lf 3309863) (lf 972886383511928902) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 900814490588217388) (lf 1204243) (lf 1204243)) (node (lf 1414164371814563866) (lf 136354475212906) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 936856480001851400) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 8043618172539944263818) (lf 15034171444) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6778560579) (lf 1130517865612050452) (lf 6778560579) (lf 6778560579)) (node (lf 15906480301) (lf 972878684514615316) (lf 15906480301) (lf 15906480301)) (lf 837764092583575563)) (node (node (lf 6778363941) (lf 1008916280176607290) (lf 6778363941) (lf 6778363941)) (node (lf 927853687049044106) (lf 134702523793446) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 25233924184) (lf 1044925284241145888) (lf 25233924184) (lf 25233924184)) (lf 7114244107))) (node (node (node (lf 614411) (lf 125354795368534) (lf 614411) (lf 614411)) (node (lf 11678351504) (lf 1117002666804592712) (lf 11678351504) (lf 11678351504)) (node (lf 5973401673) (lf 882787994900283400) (lf 5973401673) (lf 5973401673)) (node (lf 3506485) (lf 1044942878440718398) (lf 3506485) (lf 3506485))) (node (node (lf 1220629) (lf 1035951071141085228) (lf 1220629) (lf 1220629)) (node (lf 4228341791) (lf 137999715434504) (lf 4228341791) (lf 4228341791)) (node (lf 195719848296484) (lf 130857453862920) (lf 195719848296484) (lf 195719848296484)) (lf 3539313)) (node (node (lf 2080595991) (lf 981886985562439734) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 1130512368188047382) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407076245678) (lf 1044957169273520148) (lf 131407076245678) (lf 131407076245678)) (lf 7113965579)) (node (node (lf 88859811120685952352403462) (lf 119859250544698) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062963875027697804) (lf 138004279935018) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056379) (lf 891813892295540772) (lf 2056379) (lf 2056379)) (lf 1035953265466703883)))) (node (node (node (node (lf 1597573) (lf 105563585773620) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 1026932878112227392) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 1130512371275055172) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 127555698212902) (lf 3449251) (lf 3449251))) (node (node (lf 1187979) (lf 900814488306352172) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 136353133035626) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868826) (lf 891802890870751240) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211591) (lf 1044957172628963398) (lf 3211591) (lf 3211591))) (node (node (lf 819742003734659206) (lf 1116994970222805044) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 21475368992) (lf 1130484879725854732) (lf 21475368992) (lf 21475368992)) (node (lf 131407277777095) (lf 828744804740546580) (lf 131407277777095) (lf 131407277777095)) (lf 3441023)) (node (node (lf 123705863954589) (lf 119860459126838) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166948361) (lf 138004279803930) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056419) (lf 891813891356016662) (lf 2056419) (lf 2056419)) (lf 1026926274868150283))) (node (node (node (lf 1409392645) (lf 100066027978806) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1117015865776078912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322191048) (lf 1130534363252768862) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3408153) (lf 7969903260431649685546) (lf 3408153) (lf 3408153))) (node (node (lf 1140957193) (lf 7379562415175108132908) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 136354476015736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345490641) (lf 111063023042568) (lf 141302345490641) (lf 141302345490641)) (lf 3408215)) (node (node (lf 1270031589404983306) (lf 1117002666804314164) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 5570617411) (lf 1130485979774369812) (lf 5570617411) (lf 5570617411)) (node (lf 136355080093924) (lf 1044925283435839508) (lf 136355080093924) (lf 136355080093924)) (lf 13691486343)) (node (node (lf 11476967587) (lf 9150620988537844842550) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747652) (lf 134705744969760) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 974903) (lf 1044957169407737878) (lf 974903) (lf 974903)) (lf 125358016593931))) (node (node (node (lf 1237127) (lf 119860190478408) (lf 1237127) (lf 1237127)) (node (lf 1564847) (lf 1035937872303800392) (lf 1564847) (lf 1564847)) (node (lf 1531272257321074708) (lf 909808493555515400) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3522857) (lf 972891881070067792) (lf 3522857) (lf 3522857))) (node (node (lf 3422740499) (lf 112161729626156) (lf 3422740499) (lf 3422740499)) (node (lf 105015911211163) (lf 1117019159479009382) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 936857579513495560) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 88521223397517) (lf 136354072559668) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 1130534358286712852) (lf 125907571876035) (lf 125907571876035)) (node (lf 909419) (lf 7674728321559367811092) (lf 909419) (lf 909419)) (lf 119858310512651)) (node (node (lf 125905692565667) (lf 9150485882748046737466) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 1130512369261789222) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905775456441) (lf 7453250305681208459296) (lf 136905775456441) (lf 136905775456441)) (lf 14630600715))) (node (node (node (lf 1663115) (lf 126458468204646) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 13691076694) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 972859988789870600) (lf 8120901719) (lf 8120901719)) (node (lf 3424567) (lf 7969885260326791331908) (lf 3424567) (lf 3424567))) (node (node (lf 85771907383428) (lf 9150611975841031946284) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405495) (lf 138000118136840) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474179749) (lf 8781343810401557757964) (lf 128108474179749) (lf 128108474179749)) (lf 3506547)) (node (node (lf 6375596055) (lf 9150422830154240180278) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1130522263792844822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3014736) (lf 828750302432985110) (lf 3014736) (lf 3014736)) (lf 900819990092513334)) (node (node (lf 819750800901554310) (lf 1117015865373425722) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 134704134553680) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 1071957877390688292) (lf 2105581) (lf 2105581)) (lf 126450951569419)))) (node (node (node (node (lf 1597575) (lf 14631010356) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 123158187917376) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125297862) (lf 1130522267014070342) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3178765) (lf 7969876236634862157862) (lf 3178765) (lf 3178765))) (node (node (lf 1695889) (lf 94565113954348) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 14630600790) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054815) (lf 101166210138120) (lf 6376054815) (lf 6376054815)) (node (lf 3162443) (lf 1044957173836922968) (lf 3162443) (lf 3162443))) (node (node (lf 2214780937) (lf 119859652853812) (lf 2214780937) (lf 2214780937)) (node (lf 12953575585) (lf 1130493675819008012) (lf 12953575585) (lf 12953575585)) (node (lf 128108608413863) (lf 7969669061156398088212) (lf 128108608413863) (lf 128108608413863)) (lf 100064618266635)) (node (node (lf 123708011454621) (lf 1026920777310191670) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912455614661) (lf 1130494776672829472) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859763) (lf 127555698081814) (lf 1859763) (lf 1859763)) (lf 109956934729735))) (node (node (node (lf 4630683653) (lf 119859250954298) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 1035933474525855808) (lf 15906218125) (lf 15906218125)) (node (lf 1728595) (lf 101164465094664) (lf 1728595) (lf 1728595)) (node (lf 3195163) (lf 127556101013566) (lf 3195163) (lf 3195163))) (node (node (lf 5435957257) (lf 8412580083304722071596) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 126458467795046) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622460577) (lf 15570763784) (lf 123709622460577) (lf 123709622460577)) (lf 3211615)) (node (node (lf 102815008792731) (lf 125358016593972) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 1103472078591655956) (lf 14161584323) (lf 14161584323)) (node (lf 136355080077512) (lf 7969741118750436147220) (lf 136355080077512) (lf 136355080077512)) (lf 14631010443)) (node (node (lf 12013854883) (lf 864793388808405050) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 138001058660388) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 7305676349792728727578) (lf 16712130791) (lf 16712130791)) (lf 136353133035531))) (node (node (node (lf 4899020805) (lf 1117002669220626504) (lf 4899020805) (lf 4899020805)) (node (lf 16040452267) (lf 119860190068808) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 127553281097736) (lf 52232641470535) (lf 52232641470535)) (node (lf 3391789) (lf 999917876880851032) (lf 3391789) (lf 3391789))) (node (node (lf 12013707411) (lf 1035922479141011500) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998013082) (lf 137998641561608) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504007363) (lf 1071965570347876360) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 87971467575436) (lf 1035953265466703924) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907840311429) (lf 1130493676490096662) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960551) (lf 7969885233938512265236) (lf 7449960551) (lf 7449960551)) (lf 1116987273641295883)) (node (node (lf 125355399856260) (lf 112162669150266) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 134705745018918) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956054201) (lf 972878685319921696) (lf 141303956054201) (lf 141303956054201)) (lf 125359359090788))) (node (node (node (lf 9887652990688889487364) (lf 126458870857830) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550856883) (lf 126458468597862) (lf 12550856883) (lf 12550856883)) (node (lf 8120901705) (lf 738678302235164680) (lf 8120901705) (lf 8120901705)) (node (lf 3473723) (lf 7969930296323065118788) (lf 3473723) (lf 3473723))) (node (node (lf 10470203524) (lf 100061329932340) (lf 10470203524) (lf 10470203524)) (node (lf 106115691372703) (lf 138001460477960) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074083391570215076) (lf 7231889365801174908940) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408249)) (node (node (lf 12819112095) (lf 1008911881861595190) (lf 12819112095) (lf 12819112095)) (node (lf 1035937878814244998) (lf 1130491477735243802) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811059) (lf 6125057705276382412822) (lf 811059) (lf 811059)) (lf 1116992771199516683)) (node (node (lf 2617548809) (lf 9150620990736868098106) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 16443572408) (lf 5302214727) (lf 5302214727)) (node (lf 210014640652382) (lf 1044949473765752868) (lf 210014640652382) (lf 210014640652382)) (lf 136348770959466))))) (node (node (node (node (node (lf 548883) (lf 123156846313516) (lf 548883) (lf 548883)) (node (lf 32438613270563) (lf 8412616123096857378880) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449862223) (lf 1130514569895690302) (lf 7449862223) (lf 7449862223)) (node (lf 17249018049) (lf 855785095410728998) (lf 17249018049) (lf 17249018049))) (node (node (lf 112711552835717) (lf 1117018062383415396) (lf 112711552835717) (lf 112711552835717)) (node (lf 837769598262853778) (lf 15034056810) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644776136) (lf 936836688792256520) (lf 16644776136) (lf 16644776136)) (node (lf 3350935) (lf 1044957172494745668) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 1116992771199516724) (lf 5838921751) (lf 5838921751)) (node (lf 864796144299262110) (lf 138002668584968) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65427854647335) (lf 882806691430170636) (lf 65427854647335) (lf 65427854647335)) (lf 3539321)) (node (node (lf 12819095703) (lf 900819986804178998) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1130507970409906202) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007267) (lf 828753600967917590) (lf 2007267) (lf 2007267)) (lf 1026922976333217803))) (node (node (node (lf 1597587) (lf 136349911810100) (lf 1597587) (lf 1597587)) (node (lf 164929764409380) (lf 123159933616192) (lf 164929764409380) (lf 164929764409380)) (node (lf 114912858317001) (lf 138004280197194) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162383) (lf 1044953871946547238) (lf 3162383) (lf 3162383))) (node (node (lf 1433735) (lf 8412535047308448284716) (lf 1433735) (lf 1433735)) (node (lf 135802102669479) (lf 136354475212886) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373598) (lf 101166478606344) (lf 123160269373598) (lf 123160269373598)) (lf 3211601)) (node (node (lf 5972860937) (lf 1116998268757737524) (lf 5972860937) (lf 5972860937)) (node (lf 141300197695649) (lf 1130511268005314572) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076843046387410583718) (lf 7969714097152671875092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 10469408779)) (node (node (lf 1335331) (lf 1035947773277290550) (lf 1335331) (lf 1335331)) (node (lf 128107668906183) (lf 1130511269347491872) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023543) (lf 7969876227838769135638) (lf 2023543) (lf 2023543)) (lf 1026930675532202056))) (node (node (node (lf 13221666949) (lf 105563585953856) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 1026932878649098312) (lf 4228243499) (lf 4228243499)) (node (lf 119860928987282) (lf 720657306387382280) (lf 119860928987282) (lf 119860928987282)) (node (lf 3211559) (lf 999906881764573252) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 1008916279237083180) (lf 1319057) (lf 1319057)) (node (lf 34638576050203) (lf 1117018066946818148) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564909216) (lf 127556100014088) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391845)) (node (node (lf 120409073868947) (lf 126450683002932) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 1103489670777962516) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 882806691967041556) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136349911810059)) (node (node (lf 1351717) (lf 918844287629197370) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 134705745002532) (lf 120410282221763) (lf 120410282221763)) (node (lf 206716307161176) (lf 828752502127362080) (lf 206716307161176) (lf 206716307161176)) (lf 125351037157387))) (node (node (node (lf 106507) (lf 13691486314) (lf 106507) (lf 106507)) (node (lf 12953428113) (lf 1026930673317609544) (lf 12953428113) (lf 12953428113)) (node (lf 103367511432038939215151126) (lf 765694402843820040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3391797) (lf 7305793463174249873470) (lf 3391797) (lf 3391797))) (node (node (lf 12013756563) (lf 119858311020588) (lf 12013756563) (lf 12013756563)) (node (lf 4362592311) (lf 134700912082952) (lf 4362592311) (lf 4362592311)) (node (lf 195719848542244) (lf 999917870841004040) (lf 195719848542244) (lf 195719848542244)) (lf 3441009)) (node (node (lf 2214846487) (lf 136347495776308) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878649892996) (lf 1130507970141470742) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040902830) (lf 8781587009179482718228) (lf 16040902830) (lf 16040902830)) (lf 126452897726516)) (node (node (lf 3691372583) (lf 123159933567034) (lf 3691372583) (lf 3691372583)) (node (lf 130305886822541) (lf 1130514568553513002) (lf 130305886822541) (lf 130305886822541)) (node (lf 9187586568371679461560) (lf 1044957170078826528) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 15033524330)))) (node (node (node (node (lf 1138821) (lf 1116987276057837612) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 112163071639616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 134705745215550) (lf 16040730831) (lf 16040730831)) (node (lf 3227907) (lf 936849888703545382) (lf 3227907) (lf 3227907))) (node (node (lf 7527046280383705464964) (lf 819749693805723692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328347742228) (lf 1117018065604640868) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 747687700647411720) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473729) (lf 1044949476047454278) (lf 3473729) (lf 3473729))) (node (node (lf 86871553228934) (lf 123157785034804) (lf 86871553228934) (lf 86871553228934)) (node (lf 21475369022) (lf 16443572232) (lf 21475369022) (lf 21475369022)) (node (lf 128108608643271) (lf 5903633724897170210836) (lf 128108608643271) (lf 128108608643271)) (lf 3359103)) (node (node (lf 1318945) (lf 900819988146356278) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1130517866014703642) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 7969759134248457289750) (lf 2023651) (lf 2023651)) (lf 900825487919087680))) (node (node (node (lf 872488965) (lf 119858982518838) (lf 872488965) (lf 872488965)) (node (lf 11611234469) (lf 1117012567241195584) (lf 11611234469) (lf 11611234469)) (node (lf 114912724066449) (lf 134705745428568) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293455) (lf 891813892698193962) (lf 3293455) (lf 3293455))) (node (node (lf 1695919) (lf 1008908582655574060) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 1117019159478976598) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179345) (lf 104465953177608) (lf 123710025179345) (lf 123710025179345)) (lf 3490133)) (node (node (lf 1261056276323008520) (lf 123158724673588) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4765294659) (lf 1130525561656688652) (lf 4765294659) (lf 4765294659)) (node (lf 128108608659657) (lf 7674584206371291693076) (lf 128108608659657) (lf 128108608659657)) (lf 102265050841099)) (node (node (lf 3422871587) (lf 123157516992566) (lf 3422871587) (lf 3422871587)) (node (lf 128107668971721) (lf 1103500666699710496) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121147447) (lf 8191291199919214952470) (lf 8121147447) (lf 8121147447)) (lf 13691314262))) (node (node (node (lf 188423) (lf 1116998271174115392) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 119860189904968) (lf 7449600047) (lf 7449600047)) (node (lf 729109) (lf 855765297221763080) (lf 729109) (lf 729109)) (node (lf 3408169) (lf 999907981276201030) (lf 3408169) (lf 3408169))) (node (node (lf 1543675923) (lf 9150485875051465343020) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 1035953265735155812) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 972885277557686280) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 8043618171440365453450) (lf 125358956118068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6778593349) (lf 1103500665894404116) (lf 6778593349) (lf 6778593349)) (node (lf 130307430383788) (lf 999900282278887444) (lf 130307430383788) (lf 130307430383788)) (lf 900814492534374444)) (node (node (lf 6778429477) (lf 8412616119798322495546) (lf 6778429477) (lf 6778429477)) (node (lf 981897982156300426) (lf 138001058676774) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 141303956300009) (lf 828753601639006240) (lf 141303956300009) (lf 141303956300009)) (lf 136348502523990))) (node (node (node (lf 1155211) (lf 126454307012694) (lf 1155211) (lf 1155211)) (node (lf 105564794618000) (lf 14631403606) (lf 105564794618000) (lf 105564794618000)) (node (lf 8120901719) (lf 891795194289242120) (lf 8120901719) (lf 8120901719)) (node (lf 3522869) (lf 7969885257028256448574) (lf 3522869) (lf 3522869))) (node (node (lf 172051) (lf 123156845903916) (lf 172051) (lf 172051)) (node (lf 4228309039) (lf 134701314785288) (lf 4228309039) (lf 4228309039)) (node (lf 128108474425541) (lf 6272568601973985820684) (lf 128108474425541) (lf 128108474425541)) (lf 3359091)) (node (node (lf 4228112411) (lf 1008908583326662710) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1130514567211335702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 24696963152) (lf 1071984264596013076) (lf 24696963152) (lf 24696963152)) (lf 9329000500)) (node (node (lf 100617059360931) (lf 1117012566838542394) (lf 100617059360931) (lf 100617059360931)) (node (lf 1062962225558880396) (lf 1130534359763107882) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105595) (lf 972878685588357156) (lf 2105595) (lf 2105595)) (lf 125351439925259)))) (node (node (node (node (lf 1138823) (lf 109961632350260) (lf 1138823) (lf 1138823)) (node (lf 102816082649251) (lf 1035940077366984768) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 1130525565414785092) (lf 14966972615) (lf 14966972615)) (node (lf 3482023) (lf 1071957877524906022) (lf 3482023) (lf 3482023))) (node (node (lf 1187975) (lf 94563771777068) (lf 1187975) (lf 1187975)) (node (lf 65424633159703) (lf 15034171478) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331803290) (lf 936838887815544840) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227975) (lf 1071984267951456326) (lf 3227975) (lf 3227975))) (node (node (lf 2214780949) (lf 900825483422728244) (lf 2214780949) (lf 2214780949)) (node (lf 12953575609) (lf 1130485979237498892) (lf 12953575609) (lf 12953575609)) (node (lf 131407277777063) (lf 7010438369321756573716) (lf 131407277777063) (lf 131407277777063)) (lf 3473791)) (node (node (lf 123708011454623) (lf 123158994010166) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933703852041) (lf 1130534358689366042) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056403) (lf 936849887629803542) (lf 2056403) (lf 2056403)) (lf 105560230330379))) (node (node (node (lf 2483134469) (lf 1116992773615976502) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 8486529200181396406336) (lf 130303739125901) (lf 130303739125901)) (node (lf 941365585509941392) (lf 134706148212846) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3424537) (lf 882809992917844030) (lf 3424537) (lf 3424537))) (node (node (lf 2214731789) (lf 864785692227010604) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 1035953273251348580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025113761) (lf 114361557975048) (lf 123710025113761) (lf 123710025113761)) (lf 3424599)) (node (node (lf 1270046982769172490) (lf 13690912820) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 6644359235) (lf 1130488178797658132) (lf 6644359235) (lf 6644359235)) (node (lf 128108541542600) (lf 828753600833699860) (lf 128108541542600) (lf 128108541542600)) (lf 13691486219)) (node (node (lf 12013838499) (lf 1116992771199942710) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874296258756) (lf 1130534359092019232) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798679) (lf 1071984264730230806) (lf 7986798679) (lf 7986798679)) (lf 126457528238091))) (node (node (node (lf 1368199) (lf 1026930676673052744) (lf 1368199) (lf 1368199)) (node (lf 1958063) (lf 109958277021768) (lf 1958063) (lf 1958063)) (node (lf 52232775721031) (lf 936830091722391560) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195179) (lf 999913478834339920) (lf 3195179) (lf 3195179))) (node (node (lf 5570224147) (lf 1117004869317623852) (lf 5570224147) (lf 5570224147)) (node (lf 102816351084699) (lf 134699569741832) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 972886377069330440) (lf 15504023779) (lf 15504023779)) (lf 3359083)) (node (node (lf 86322065875085) (lf 125359358771252) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 1130488178931875862) (lf 125907840311491) (lf 125907840311491)) (node (lf 909415) (lf 7969876226739257507860) (lf 909415) (lf 909415)) (lf 1026915279751708683)) (node (node (lf 125905692565637) (lf 123158994042938) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323595) (lf 1130514568285077542) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905775325369) (lf 882806692772347936) (lf 136905775325369) (lf 136905775325369)) (lf 14630871146))) (node (node (node (lf 1155085) (lf 14631010410) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 136353133035606) (lf 3691421747) (lf 3691421747)) (node (lf 8120901705) (lf 999881586956746760) (lf 8120901705) (lf 8120901705)) (node (lf 3359035) (lf 1044943978355015748) (lf 3359035) (lf 3359035))) (node (node (lf 10470203538) (lf 9150620983040286703660) (lf 10470203538) (lf 10470203538)) (node (lf 106115691405487) (lf 16443179016) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074085041039229124) (lf 1044925282898968588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539315)) (node (node (lf 6375858207) (lf 7379562420672666271798) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 1130525562327777302) (lf 127007486189767) (lf 127007486189767)) (node (lf 974947) (lf 7305631311597431685142) (lf 974947) (lf 974947)) (lf 100064618528822)) (node (node (lf 1035923583015338118) (lf 1026922976736215098) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 138002669437008) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 7674737337554715590692) (lf 2007277) (lf 2007277)) (lf 1117019159478976523)))) (node (node (node (node (lf 1204363) (lf 15033663540) (lf 1204363) (lf 1204363)) (node (lf 837765199679471754) (lf 1026926274868330560) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 1130525565549002822) (lf 1712209) (lf 1712209)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149))) (node (node (lf 1302667) (lf 1116987273641361452) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 136354072559702) (lf 101717107957927) (lf 101717107957927)) (node (lf 1576312102153994270) (lf 882796790993436680) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195211) (lf 1071984269562069086) (lf 3195211) (lf 3195211))) (node (node (lf 5972959255) (lf 123158187737140) (lf 5972959255) (lf 5972959255)) (node (lf 17248559295) (lf 1130494775330652172) (lf 17248559295) (lf 17248559295)) (node (lf 131407143297191) (lf 1044917586854330388) (lf 131407143297191) (lf 131407143297191)) (lf 13691314187)) (node (node (lf 123708011454609) (lf 1035927976699150390) (lf 123708011454609) (lf 123708011454609)) (node (lf 119310502125765) (lf 1130496975696117792) (lf 119310502125765) (lf 119310502125765)) (node (lf 1728691) (lf 1071957876451164182) (lf 1728691) (lf 1728691)) (lf 109960223178824))) (node (node (node (lf 10000375941) (lf 123157785837626) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 9150620994035402981440) (lf 130303739076749) (lf 130303739076749)) (node (lf 712787) (lf 882782497342062600) (lf 712787) (lf 712787)) (node (lf 3277083) (lf 1071961177267748926) (lf 3277083) (lf 3277083))) (node (node (lf 5436088337) (lf 9150449846254446313516) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 1117019166055792742) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345441441) (lf 130854232637448) (lf 141302345441441) (lf 141302345441441)) (lf 3244383)) (node (node (lf 120407194837147) (lf 13691076660) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 1130496974890811412) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 8191102047635353419796) (lf 61030076604459) (lf 61030076604459)) (lf 125354795655268)) (node (node (lf 15235080355) (lf 981890284365807674) (lf 15235080355) (lf 15235080355)) (node (lf 1486230763019452426) (lf 1130507971080994852) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16712130743) (lf 7453250302382673575962) (lf 16712130743) (lf 16712130743)) (lf 14630838358))) (node (node (node (lf 139273) (lf 14631403676) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 1117012567778066504) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 1071938082556772360) (lf 47834326425623) (lf 47834326425623)) (node (lf 3440941) (lf 127557845844056) (lf 3440941) (lf 3440941))) (node (node (lf 14161191059) (lf 94565114232876) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 134700240912392) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007331) (lf 972888576092618760) (lf 15504007331) (lf 15504007331)) (lf 3539307)) (node (node (lf 86321998758028) (lf 125351439925300) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026932878649893058) (lf 1130494776001740822) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449960527) (lf 8191246162823429537812) (lf 7449960527) (lf 7449960527)) (lf 100064618266676)) (node (node (lf 1026915284114751620) (lf 1117004870257147962) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 1130534359494672422) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835801273) (lf 999900283084193824) (lf 136904835801273) (lf 136904835801273)) (lf 126458870685798))) (node (node (node (lf 95118293082253) (lf 15033663594) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388643) (lf 14631403626) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 747685501624123400) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522875) (lf 1044949475913236548) (lf 3522875) (lf 3522875))) (node (node (lf 1237015) (lf 119858981683252) (lf 1237015) (lf 1237015)) (node (lf 105015911309487) (lf 138001863180296) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074085041038983332) (lf 7305676342096147333132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424633)) (node (node (lf 14966595743) (lf 8486367065097252634678) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177416278150) (lf 1130493676758532122) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 679987) (lf 828752501456273430) (lf 679987) (lf 679987)) (lf 112162668757003)) (node (node (lf 19864535076) (lf 1116994970223198266) (lf 19864535076) (lf 19864535076)) (node (lf 6375989323) (lf 134706147819630) (lf 6375989323) (lf 6375989323)) (node (lf 210014640652350) (lf 8191327236412815376420) (lf 210014640652350) (lf 210014640652350)) (lf 94568469397548))))) (node (node (node (node (node (lf 548899) (lf 1026915283510263852) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 8486403099391829803072) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 1130517868430622782) (lf 14027448523) (lf 14027448523)) (node (lf 17248821441) (lf 882806693175001126) (lf 17248821441) (lf 17248821441))) (node (node (lf 112711552966797) (lf 126454307045478) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328347856932) (lf 136354475901048) (lf 169328347856932) (lf 169328347856932)) (node (lf 136354476007624) (lf 972865486348091400) (lf 136354476007624) (lf 136354476007624)) (node (lf 3375425) (lf 1071984267817238596) (lf 3375425) (lf 3375425))) (node (node (lf 84023517546408279781031942) (lf 900822184887795764) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 134704670638088) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 891813890684928012) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3187075)) (node (node (lf 14966579351) (lf 981894682143948854) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 1130511268944838682) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 7674593214670058078230) (lf 2007251) (lf 2007251)) (lf 1035930177937129530))) (node (node (node (lf 1597603) (lf 900819991501799478) (lf 1597603) (lf 1597603)) (node (lf 164929764409356) (lf 1026940574693621824) (lf 164929764409356) (lf 164929764409356)) (node (lf 123709085573325) (lf 1130534361910591562) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211535) (lf 1044957170481479718) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 819749697295401004) (lf 1695879) (lf 1695879)) (node (lf 135802102669463) (lf 1035953265466703958) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708908190) (lf 882798990016725000) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342673)) (node (node (lf 5972959241) (lf 112163608395828) (lf 5972959241) (lf 5972959241)) (node (lf 17248559265) (lf 1130512367516958732) (lf 17248559265) (lf 17248559265)) (node (lf 9076870068535266164902) (lf 1044923084412551188) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 10470121524)) (node (node (lf 2617548835) (lf 119858982109238) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 1130512368859136032) (lf 119311039013061) (lf 119311039013061)) (node (lf 991351) (lf 1044942875756363798) (lf 991351) (lf 991351)) (lf 1035937874518523976))) (node (node (node (lf 13221798021) (lf 119859653607488) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 1035940077903855688) (lf 7449468971) (lf 7449468971)) (node (lf 729171) (lf 738671705165299720) (lf 729171) (lf 729171)) (node (lf 3227943) (lf 1071964475802632260) (lf 3227943) (lf 3227943))) (node (node (lf 14027071633) (lf 8412616112101741101100) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629418) (lf 126458870448230) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564843680) (lf 891820483057057800) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424613)) (node (node (lf 6862900449933387776138) (lf 7114244148) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 1130512368053829652) (lf 15235375299) (lf 15235375299)) (node (lf 15906676941) (lf 891813891221798932) (lf 15906676941) (lf 15906676941)) (lf 94561490010123)) (node (node (lf 55528357404707) (lf 900822185827434554) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410416439491) (lf 1130534359360454692) (lf 120410416439491) (lf 120410416439491)) (node (lf 25233924214) (lf 7674584212968361459744) (lf 25233924214) (lf 25233924214)) (lf 126452897726550))) (node (node (node (lf 221195) (lf 136353133330552) (lf 221195) (lf 221195)) (node (lf 105564794618000) (lf 9150611991234194735176) (lf 105564794618000) (lf 105564794618000)) (node (lf 103367511405016791359471638) (lf 101165136265224) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3424565) (lf 7674728344649111994430) (lf 3424565) (lf 3424565))) (node (node (lf 14161240211) (lf 1117012565899018284) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 137999446966280) (lf 4228341815) (lf 4228341815)) (node (lf 1603336999258325028) (lf 127557845057544) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457393)) (node (node (lf 4228128799) (lf 7379535399074901999670) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 1103489670912180246) (lf 1630279) (lf 1630279)) (node (lf 16040706222) (lf 1044953870738587668) (lf 16040706222) (lf 16040706222)) (lf 7113965575)) (node (node (lf 6912598055) (lf 1026940574290968634) (lf 6912598055) (lf 6912598055)) (node (lf 1062963875027697860) (lf 1130517867088445482) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9445854496202495295672) (lf 855785095276511268) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 136354475335800)))) (node (node (node (node (lf 1204357) (lf 100066027552820) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 119860459208768) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1103512763341062206) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 972878685722574886) (lf 3318163) (lf 3318163))) (node (node (lf 7527046286980775231620) (lf 837764092583641132) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 126457528270950) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 101166075904008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522881) (lf 8191327255104513048646) (lf 3522881) (lf 3522881))) (node (node (lf 100065692762246) (lf 1026922976333217844) (lf 100065692762246) (lf 100065692762246)) (node (lf 175926223028256) (lf 16846225416) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 6051207677487115059220) (lf 128108608643239) (lf 128108608643239)) (lf 3383707)) (node (node (lf 1297071879269629968) (lf 9150485880549023481910) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 48933703852101) (lf 1130522264061280282) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023635) (lf 855785094336987158) (lf 2023635) (lf 2023635)) (lf 112163071459339))) (node (node (node (lf 2483101701) (lf 123157517402166) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 1026943873228505152) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556881) (lf 1130534362850115672) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326223) (lf 7674728333653995716650) (lf 3326223) (lf 3326223))) (node (node (lf 7600842271574581133446) (lf 8412553061706957799468) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 125359359737956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345490649) (lf 107764488110088) (lf 141302345490649) (lf 141302345490649)) (lf 3539285)) (node (node (lf 1269787) (lf 1026930672914726964) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1130534357749841932) (lf 5033730115) (lf 5033730115)) (node (lf 136904835915977) (lf 7969732111551181389844) (lf 136904835915977) (lf 136904835915977)) (lf 102265051504698)) (node (node (lf 6644097059) (lf 1117015865104990262) (lf 6644097059) (lf 6644097059)) (node (lf 8560262142083443769540) (lf 1130522264463933472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974951) (lf 1044949472826228758) (lf 974951) (lf 974951)) (lf 13690912779))) (node (node (node (lf 319495) (lf 112163609083976) (lf 319495) (lf 319495)) (node (lf 1433771) (lf 123158724788296) (lf 1433771) (lf 1433771)) (node (lf 5973254165) (lf 882786895388639240) (lf 5973254165) (lf 5973254165)) (node (lf 3424553) (lf 127556637884486) (lf 3424553) (lf 3424553))) (node (node (lf 1812111379) (lf 112161729462316) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 9150621013826612281444) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 127556502716424) (lf 7181475939) (lf 7181475939)) (lf 3408231)) (node (node (lf 8043618172539877081226) (lf 126458467762228) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6778560517) (lf 134705744871444) (lf 6778560517) (lf 6778560517)) (node (lf 1957999) (lf 7969849205141493235732) (lf 1957999) (lf 1957999)) (lf 900814492802809900)) (node (node (lf 55528894341157) (lf 8486403096093294919738) (lf 55528894341157) (lf 55528894341157)) (node (lf 981896882577490058) (lf 1130507971215212582) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 141303956299961) (lf 7674593220167616217120) (lf 141303956299961) (lf 141303956299961)) (lf 125358956118027))) (node (node (node (lf 1269899) (lf 15034171548) (lf 1269899) (lf 1269899)) (node (lf 12886327440) (lf 125358016594006) (lf 12886327440) (lf 12886327440)) (node (lf 729175) (lf 909809593067159560) (lf 729175) (lf 729175)) (node (lf 3359031) (lf 1044943977952362558) (lf 3359031) (lf 3359031))) (node (node (lf 434197) (lf 1117015864433901612) (lf 434197) (lf 434197)) (node (lf 4228309023) (lf 137999849668616) (lf 4228309023) (lf 4228309023)) (node (lf 130307766132933) (lf 6272586616372495335436) (lf 130307766132933) (lf 130307766132933)) (lf 3391859)) (node (node (lf 6375596059) (lf 8486340043499488362550) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1130517865746268182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3014766) (lf 6272586621870053474326) (lf 3014766) (lf 3014766)) (lf 136347495333899)) (node (node (lf 127005875298467) (lf 1026943872825851962) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027648652) (lf 138001461477438) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056429) (lf 999900283352629284) (lf 2056429) (lf 2056429)) (lf 1117018060974129252)))) (node (node (node (node (lf 1204359) (lf 13691486260) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 1117004870659801152) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 1130514570432561222) (lf 16040714439) (lf 16040714439)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795))) (node (node (lf 1302673) (lf 119858310578220) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 125358956118102) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020317460381850) (lf 972867685371379720) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342663) (lf 8191327260602071187536) (lf 3342663) (lf 3342663))) (node (node (lf 1543675913) (lf 112163071459380) (lf 1543675913) (lf 1543675913)) (node (lf 106115691389089) (lf 1130488178260787212) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805324288199) (lf 7305586274501646270484) (lf 135805324288199) (lf 135805324288199)) (lf 3506559)) (node (node (lf 106113677893777) (lf 112162400714806) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101460473106039095304) (lf 1103472079396962336) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2056371) (lf 972878684648833046) (lf 2056371) (lf 2056371)) (lf 1116998268757737483))) (node (node (node (lf 4630618117) (lf 112162669559866) (lf 4630618117) (lf 4630618117)) (node (lf 11611185293) (lf 1026926275271098432) (lf 11611185293) (lf 11611185293)) (node (lf 1008921229322158224) (lf 138004683096174) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3490073) (lf 891817192172601406) (lf 3490073) (lf 3490073))) (node (node (lf 5435957261) (lf 981890283426283564) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 125358956167268) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345490593) (lf 118759604551688) (lf 141302345490593) (lf 141302345490593)) (lf 3473751)) (node (node (lf 10404224882845061103626) (lf 14631403572) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13356277955) (lf 1103469879568367636) (lf 13356277955) (lf 13356277955)) (node (lf 1117020816129425608) (lf 7305658332095684329492) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 10470088790)) (node (node (lf 15235063971) (lf 7379562422871689527354) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766045382) (lf 1130496975964553252) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647)) (lf 13691076619))) (node (node (node (lf 1630343) (lf 1035937875927810120) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 1117002666804428872) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 972858889278226440) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309867) (lf 127557308973136) (lf 3309867) (lf 3309867))) (node (node (lf 10134659219) (lf 119858310856748) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 137998104625160) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369789635) (lf 999907975236206600) (lf 15369789635) (lf 15369789635)) (lf 3391851)) (node (node (lf 88521223348365) (lf 15033253940) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 1130491477466808342) (lf 125907840344261) (lf 125907840344261)) (node (lf 909391) (lf 8191237155624174780436) (lf 909391) (lf 909391)) (lf 1035922479140667403)) (node (node (lf 94569074278532) (lf 1026932877709574202) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 1130517866820010022) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303956185305) (lf 891813892027105312) (lf 141303956185305) (lf 141303956185305)) (lf 136354072559627))) (node (node (node (lf 9887652990688889487364) (lf 136354072854648) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 15034171596) (lf 3959857203) (lf 3959857203)) (node (lf 729161) (lf 127553415331848) (lf 729161) (lf 729161)) (node (lf 3391803) (lf 7674755369545411149892) (lf 3391803) (lf 3391803))) (node (node (lf 10000416900) (lf 1116987273641803820) (lf 10000416900) (lf 10000416900)) (node (lf 106115691405471) (lf 16845832200) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074085041039229092) (lf 828753600296828940) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3252619)) (node (node (lf 10805829787) (lf 864791189785149494) (lf 10805829787) (lf 10805829787)) (node (lf 927851487757353094) (lf 134705744887830) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974899) (lf 7969714098252183502870) (lf 974899) (lf 974899)) (lf 123157517230134)) (node (node (lf 1035927981061849222) (lf 9150611983537613340730) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 134704671424600) (lf 6376005711) (lf 6376005711)) (node (lf 140754267570412) (lf 7969885242734605287460) (lf 140754267570412) (lf 140754267570412)) (lf 136347495776263)))) (node (node (node (node (lf 1335435) (lf 125354795368500) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1035933474257289280) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 1130534361642156102) (lf 5436465225) (lf 5436465225)) (node (lf 3244301) (lf 7969930279830390702118) (lf 3244301) (lf 3244301))) (node (node (lf 1433739) (lf 7379517379178834346028) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 125359358771286) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025195727) (lf 891803990382395400) (lf 123710025195727) (lf 123710025195727)) (lf 3293515)) (node (node (lf 5972877321) (lf 1026926274868150324) (lf 5972877321) (lf 5972877321)) (node (lf 141300197744801) (lf 1130496974353940492) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394310) (lf 828750302298767380) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9060401163)) (node (node (lf 864779649745649808) (lf 1116992771199778870) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128106595147973) (lf 134702523744288) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224480056518695862450) (lf 7305766419586253045782) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 109956934729739))) (node (node (node (lf 11074117765) (lf 1026922980091658298) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1116998268758081600) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 680003) (lf 127552744161288) (lf 680003) (lf 680003)) (node (lf 3293467) (lf 891820490707484740) (lf 3293467) (lf 3293467))) (node (node (lf 10805715085) (lf 918844286689673260) (lf 10805715085) (lf 10805715085)) (node (lf 16644513974) (lf 136354072559722) (lf 16644513974) (lf 16644513974)) (node (lf 141302345375905) (lf 882809985133166600) (lf 141302345375905) (lf 141302345375905)) (lf 3318163)) (node (node (lf 102814874558611) (lf 136353133035572) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 134702523645972) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 1044926382947483668) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 125354795368459)) (node (node (lf 12013887651) (lf 1008911882130030650) (lf 12013887651) (lf 12013887651)) (node (lf 1486246156383641610) (lf 1130512369127571492) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16577781943) (lf 7674611231267590848538) (lf 16577781943) (lf 16577781943)) (lf 15033491542))) (node (node (node (lf 4899086345) (lf 15034056860) (lf 4899086345) (lf 4899086345)) (node (lf 16040452263) (lf 1026943873765376072) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 720658405899026440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3457325) (lf 1071975470918910040) (lf 3457325) (lf 3457325))) (node (node (lf 10403111059) (lf 1116987273641639980) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 137998775795720) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 972891874627551240) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3285391)) (node (node (lf 87971467526284) (lf 1117018059967332404) (lf 87971467526284) (lf 87971467526284)) (node (lf 918844288368394372) (lf 1130496975025029142) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449960495) (lf 1044943975133790228) (lf 7449960495) (lf 7449960495)) (lf 109960223064116)) (node (node (lf 125355869642884) (lf 119859250380858) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323589) (lf 138001058709546) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445854497302812360920) (lf 1071957877122252832) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 126458870415371))) (node (node (node (lf 112710479126669) (lf 136354475507832) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 136354073247864) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007624) (lf 101165807435784) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244351) (lf 8781587035567761784900) (lf 3244351) (lf 3244351))) (node (node (lf 5838659603) (lf 123157516566580) (lf 5838659603) (lf 5838659603)) (node (lf 105015911309471) (lf 134703462531080) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 10671579287) (lf 864791191127326774) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 1130494776270176282) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1666396739890462770) (lf 7674584207470803320854) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 112162669420602)) (node (node (lf 19864535048) (lf 918844288031850560) (lf 19864535048) (lf 19864535048)) (node (lf 7449731147) (lf 138004682702958) (lf 7449731147) (lf 7449731147)) (node (lf 210014640521278) (lf 1044953871812329508) (lf 210014640521278) (lf 210014640521278)) (lf 900814493943660588))))))
set_option maxRecDepth 524288 in
private def p29150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cf41298305030a06245aa8b91098a3f527f7cfe3166a2e147f78feb16fe3ed40fd80d716fa3fc602180f69fdf17b42f580c9018a13244f882e314613fb60628feb84a209ba7b6c06d018208dc7b64fe98dfa1a2a7f1cb8315c63f8c1608125172617745c74fe39fc62b8a7f3c1b904ae08727f1cfe317053f9637d8efe9fc704841908b7a9fc303bc4114fcf9e4e3f3a7efcb751fbb17e45bc4fdb846e09aa7ecc25103e53f5e33486518dd219422c1c5831f8a17a417389a6975f2ebc5ab812715bd2ebe08f811d15cd2dce5b98baf02362c227eac45715453f4e02980d7021d3f4612a8fa49f9f02ac0c18b751f9b17e47e3c56716f1185e30b86ac9e3b094478e45838b063f162f485eb13d53e1e2f583150601160e2c18fc69dff169c2e345839dfe09e42c181c51f8a3e1c4914fc59f8a2fbc79b818117053f1618a8fc49f9314ac2904fc59f7e0c847e28ba28ceb01bc2f485eb029e19d40a54fc582362bea33ac023001e03640eb823702bd160e2d982791f8a3f2c16486750cf21c3c37f86630ce60a1c14b81cd03d23f242c185930bde3f3c7e685e915753f3e2f48ab69f9b14ac27b4fcb8bd225427e2c5b30b8e1bec38586771f513bfe7e282791dfd3f262f48abe9f8f17a44d34fc5920609dc77f4fc3823e046456d46fd8dfe1bf27e0c62d01213efe5c28f2716c93ef67938b829f771ae436087168d531c2c3544fb984ee0a227dacb7f170a165c2c585eb16aa0ad41498fb512e13ede18a8b829f6b0b9c171897e9dff0b241868eff0ce93ece13b82869f6330141ff8c109f5b01bc2f58fac9f5f06041844fad8436086401180a91e253eae0bb8f469e4f05fc793415580de17a42f580d902aa05327d4c27905ce0b22792c0bf1e492c4e08d811716723d1c5894fa784c23e9620685668e1b1c3c3868f0c9f472e0429e8b8a9f4310340574f9b9f360c227cfc2610acd3e7606c8f309f3702ac2b34f7984ee3e1a324cf7916aa058c5ab4561809e18ac32480910ac207aa7ccc20d01223cfc32a4f97831212aa7cac5e917ca3b7c5f14f939efe3e4601680789f1f1bdc3234f8d96be2cf408b8af29f17014c0884f898bd22c0c76f8b008c6314f45ea4107809a024431881069f0f0a1c0de82c89f0b1c3c33a4f83818e12ec0d14f8181560c227bfc5e900e63b7c1e68b2707ae30627bec2871ef73c242e34f7982ca05ac5bd4f7788ae2a6a332c665050d3dd62f585970b1605ec79982b106113dce5ea8503182d1876384861c9ee317a45bf8b8b0a063b7c5c44f6f9d461b0a797c57f1e5e1b0a7b6c03f0111191632287090ca93dae20a8f549ed3058c04880791ecf1894383861a9013202441081cf11013d962f5855313f13b362038ecc9ec70ffc2018c168c231a5c04886110c5d3d8631480909ebf1bdc34a4f5d809e01445e94f5b834a0872766c06d0bd23b327acc3311eaf117c1b94f558bd212aa7a9c02304393d4629e833107813c9e0378f269e9f3b7c60e46318c621bdc3144f4d80ce01a45c04f2580da055c792463d8dbe18f27a5c5eb062a3d2615083009e8f054c79d4bff9e7a2ed45ff818516f2046c5884bff84a617ac5ff83049e8b1c2431d4f4382f617ac2f484ab094602b40cd83049e8318ec79fc7090c4d3cf60bd85eb04a60c6c1824f3b8bd617a479cc06f02953cde2f58f3584a60c22799c5eb02f60c5c1824f3183023c4a797c70f0dd92ffe18a8bfe83bf01c40ef4ecd87ae0f32325c0731d99183e307864a9e5b1c4436bc70b0dad3cae1298f29818209aa793c5eb0bd23c9a0efc259043107660ec801103bd3c9e06f814e9e4b00f40444f238bd210041fe8f21983e3b7c6134f1f80aa097478ec1b103e53c6e38a86e78ade185630a86e69e33169c30c85fc9e2f015c19b837a9e2b004c01381d69e2717ac2f48f1180de053a753c41509550c0e2d38ea686030c0c05483009df302ac18241bd9df219d20ddc1bb037a167a30bc6170e05186630c870c9e1f01fc1f74f0d8b4e17fa785c2891e131bec783c70b0cc9184e37e86130d160c3230cc6190df21722782c5b506d2118a781c5bd0b42181415b85e29e033b4c0144eff8c321a1a77ec5b30bfd19be387866e8ccf199c18786130d153bee3868ef98e1e198a77bc10505311bc6378857e8c6f185c31b4ef580c211c46394ef383361322358c70f0d613bc62f582d905b60a0410b4eef8dfe199a776c023004a137a775c07f0332056a774c19700fe056a773c10508c93b9612b8216887317ec2b6870d0e1e1b82219c433013610e2771c00f004a0d7a770c2d905ba01c40d98259042d3b7e039840f067e0f422f3c6030bcd0b762f582dc9dbb0e2466c4edb80ae0dda76cc057081e0de476bc50d0a2e167a76ac0a1014e00a2769c1b5036e167a768c057081e0dda767c07316163b3620883d09d9717742444ec9883202ba763c0dd088903e601280f89d8b035c0794ec38b42179a760c4b5081610da75fc0c51d7b0c841374ebb8e0e1a8a75cc2550ad112fe25f85f69d6b12cc2fb44a580e60ce475a44a3894a02ac2514eb782fa12d420584a69d6b0f4c20383c89d67152c2ca85870bed3ac612d82189d5f171c2728ead8df61b1638586c49d57152c2fb4ea9885210c40574ea78b8e17f4752c6f91d471c3c38644738b5611cc2e44ea181ce052274fc5ad0b91) (ReplayFast.packedGroup 6 0x58402580670122189c384863b0d3a18b476f86250e0e1a8c2fc8c07180627e61c584228c5b019c20281610bf2301429e862c8cff17a42f5867f17451dc60588179030a055405485e90bd602e405980bb16f62e8c5da8b191756405c7668b9d0cff2ea41fec2c501e714f44f540b1816202a404e85eb16ba03cc5af821d036607ec5ad40f3816202ac0548fc701622d74121856b16ea0ff40aa8b5500ce0584054804b01e62db429e85f916ca3dd45ab80b90122189c384863b0d3a18b61e08561800a04ca079c56102aa2d5403381610156027402585e91dbe0f445b5802500260cac19c850316d200c41c3836f0d261a5438486f70c1618a40048091019e02e40598b3316ae2c540ab80f28ad702c40aa85970b1617ac0c48187056a2d945aa8b5d03f62d6c8028b5f058a2ce45bc856b03d2156c4b8456b8162061c5ae8b3902aa2d540c48b6503f62d6c8028b5f058a1584033824902fa2d5c05c8161009615ac5bc85e90b26162c2f5820f13f2195429487091dbe189c5b683ff012115ae0c380b11672154c5bc4561815202742f581a5035608745af40b18b2e162c07e811b1fc640b481a82df056a0a4c124815502c202ac02581fb0ac22dec8158b8316fa0c8480280b10ee218b45c0456183f60a4c1248161015602a4025806717763d5c7c881ab058a0bc433f86810dee1b7c323856103d615ac5da4bbb83f60a4c81c82c517760c847fc4bbb97be40145dd50398bd217ac4b55035823640d45d18bef06423ff281bc53d17c140d605480fd02363dd404b80a920322e82819c17d03122e8a377c70b0dde15fa816c30b1ff940ae5c8817d16f53ffe25d83a1086d25a61728968977b0b945de4fe3815202ac7f1902a9ff317a42f5897905ce26f27f1c11b173605f45ec80a901fa3dd47eec5f9179d3e5619b835e97330b141784b39815602a42b346bf805a01da2b5c4ff0ad507965f69005178d05560bb81e50d7e40b435f8177030602ac054900920661f047fc81548f8317b4034806500d62c7c5f28f951d9a117c26387c082ab402435f817702aa046c5ce41558d7e05dc0c08f2702c2012c59c8fe302362e8c0aa8245005a024431287070c3601dc10f82211ffe2e6259cc0b31fb9055658c815516713f760978b1302ee02ac05480b901762eac58c8ecd1fba2ea27ffc1b11ffe075a819c6bf02ee060c08d8bb0a06302ac05483fb07fe3074619851d8a3a15aa817c53d184540b608d8b9aa057159c5ee4ff9880a159c7914ff7849a2fb27eec53d1fed3f361c3836e9e7f13fc0fa46bf9e4e060c5ba818116ca02ac0548fcc83cb05dc0c181811e4e058405580a90096079435f8b5716ca2dd405c824907fa3cfc04886290dee191c0fd8b5b200a2d7c0d581eb09fe15ac7ee4fdb880a3c8a5dec5e90bd60b8c4b546bf977a1afa7c8cb9d200a2e627abc097015202e40598b991fb62c625dec177030602ac054811b1ff107960978b1302ee060c0c08161015602a404e804b0bd23e441498ba3181607ec0f281e901722ef48028be100d2159c60884050a7a024460286291dbe0f4437b8c0306561a547ab5029815209ba7c8cf2703062dd41fe818116ca09240bb8b5701720584054804b1e7e024431287070c3640a47c88b14a0533c9c0bb8b5702aa04845994f3f80d201945af901716290ff62f483fd08022db476f8b6a8d7f06040bb811b174502c605880b901662dec58b8321046e09c2341c00901223cfc30546578d7e195a087c5970b16048408d8b4116c6035c029810d021e0614156462d835618b417882c50bf2404c5ca462d8cfe1a0c37b86bf0c8e18b40f5809109fe101475c8f22a04340845ca500583664012813c24f0acd4096029810ea047014c0c3810ca0430b145f6463f82da019c31f501d80a6035c80e501f80a640760bc810ca0371a1434b5019862a09ba80bc06d0bd608bc10c501581ae03da809c2550acd3b160ab8ec48c7f0bc409886830d7e18fa784ceff1e123eca808cf670121403e01f82330366075a806c62701213d0616280911e8204c275dc0911d76108a805c32105813aee75d86249e9317ac7a4500980e23f3a803cfe9062540162f58071045a086a7f1c1171fc52ebe18a82b496e72ebc5b94feb818a3faa78ec0551e39400e12983049fd73c9c2cb858b1e7a3fac15a4ffd81523eda589c583166a2c4c79385970b163cf47fe82ae8ccb1c2c33250019e2603640af4fff80de17a42f5800f008600fc0a6814f02ee057a7fec2b5018a0c847f54ffb85c60c327f3c24f04393f3e2f58fe696272cd45898181030602ac0548fcf17463fe65d885f91fef159c5da4fcf830202a408d8fcf1f7d2c4e0a58b348cef1c2c33b414b80de17a42f5814b1e2603640af80751e4e2c4c5998fe382422d5a7dbc09704dd2e3e13b8f0a966b2b8c5c78fb7171e160c2cb858b166a2d54157832102362dea7eac277051219b434887051dfd2cd67f18b3500a6035c7ea80a902193f565c78fe3166a035c2c185970b163fdc1568b7f064207ec5be804301e2056c7dac0c11fb52e3e2c18b8f1faa3ed47fb85970b160ab45c985dd05813fde2c182a317053ed67ea8b551f6a046c1288b7b1feb03141374ff38d4e3fbe34286229fab17ac79e825316f60c140c2811b16a92e3e5c78fee86ef015c204833706ed2e3e5c785ed0bd6)) (q (ReplayFast.packedGroup 6 0x30cc1238c1d0062012c2c9858b0bd62f6429481ab0a0607ac3c3828f052604445ba4c15849e405a5e0c0310bd6094c5e08304981301cc2f48c0898230ce406083ee9813101c0648b8397060f42600cbff18212fe604d826e86df0fcc025833106dd2f56025836f87160dba5e0c31517f12ec627f8564962b17ac7e78b149707006c0574b15843a2c545ec4b198826159a0b0c16107dd277e2f5807104b6087401385e908260f420c5c40d204d058606080ae82ab17ac5f280711f9e096c10e8bd5036604c60fd8bc0806302a40558155026202cc05d8031162e2e3476685671ec500c609880bb016602ac05485e90bd605840bd817d16323dfc2b380310316302c61183fd1865062e0188131016602ec0558b191efe05840bd85e90bd62e0c4f589df0bf2062a4efc5eb0bd22e0c05480ab026202ec2b3816102f22de461589df08ae30bc25d89e4970700c405480ab026202ec58c856701663dfc0b0817b02f217a41628b651822301429e8b831eee30225c1c16102f602ac09880bb163200c41628c071706300a018c0a9015600c42b3816102fa05ec8048fcc9707025c7ff4b1982c205f40bd8179026202ec0598031201217a42f58b391f9a2e0c16289eb13be2e6c29e8b190cfd2e6e619845f16f12e0e2f48c0b16ca30446038b2308be3b345c14b19963217e4596cb2d1d9a30a258ccb2f1d9a30aa33fcc270bf2308a0b0c131017200c40b08f4b1741058609880b901662c6405d8bab1d9a00c48048b9d167219fc5da41318062055405580a90bd204c40b08b891dbe14747b141618262055401890091e9a058405580a9009630040bc817b02fa3dd45d880910c4e1c2431d81331fc62e6a600c13102aa00c48048f4d02c202ac054804b0bd217ac7ef8189030e3dd459c8c011dbe30547f1863b0e12189c7c980909fc704cc09a80d1058a2d927c9cf931f620b144f5855d02362ed27efc03120123f7c59c80a9015604c47ba8bff048e3d2c5ef4fdf967200c40988bb102aa40247a68161009602447ef8f4b030a2d8a7efc6270e121a7431d8f4d02c217a409a8133000a3f341628c0318223b7c79f8c049fbb17e48174fcd9e462f82317c62f01213f1e60f85f918393e4e5bc83ff16d930060c38c009eeb3dd41228247180614746084f75a0122f845f1851d178530560189009182a2e72306c6f70c193c865e18fc697532ea408d8b6c980304c45d3cba702362daa5d8c0ab015217a42b38fdb183a40c45ab4b878bd23c82098c155006240247a6816100962ce45d88131172a2e045c382470121062e29e8c04826304c40c54b9b81a22d7a098cf9302622ce401890090bd206340bd8b9b17c230446008b6508be2e0e602853d1535062e7c9813117622ce40aa803120123d340b0804b170602447e685e903163dd45ff4b839f2604c40aa803120123d340b086270e1218ec09980d117062d927e6c1891f8f2f841238c1097a32f445ce4f9382622ec459c8155006240247a68161009606145f08c11048e024431387090d3a30047c8cf51180930060aa803120123d345d88161009604c459c8c1117c2091c04880ab0152028c04e85e917770f445dd833918013dd61238b5f17d2117c2af8a9a96c72e8408d8b6282632ec459c8155006240247a6816100962f0c04886270e1218ec5c3813102f205f45e3cf4d178e04dc0688fde978f40841628bc69e472f1c5f64b8797622ce40188155015602a4051809d0bd23d8c1e88bbb06722e1a098c03120122ce40988f2317d904c60aa803120123d345d8816100962ce45e180910c4e1c2432a863b012e02a416281310006082c10f826a9ee3025c054826a85e307e4133828f06160bc27b1c031201205547abcb131e9f3e8c5ca4f3f8a7a0f0260ac03120123052791cb9d0bf22fa460ac18717a3046c5af4bc78bf22fa25e1c2451fed2eee31486f70d2a0cac013804b070e3cfc1b74bb19672100c2008c3302fa061c5d2cbb502362de25cdd033181605ec5d84b839e962d8a5b4c2c5000a04da5abcedf18452d567b18c1f07f6309a592c625012100c605580a90ace00c23b8c2c513c902c676f8c02806302c40c280310ad715ac125824d179d15ae5ee8249182100c63b880b1030a15ac054809d0bd600c45ee8c1118662c945f6821d036607ec5e34b2582aa2e54033816100963c8c04886270e1218ec58dc2c5026900c63b880b1030a15ac0aa85e900622f646058b9116362fa41628b2507fe100c599cf4f18452c9658d8be9035605545c8806702c202ac04e804b0bd2024431386290e121bdc32a8695041e14f46118edf07a2307419583390a063f3460a4b1b815202742f5821d162b06cc0fd8bc2806310143b8815502c202ac04e804b0bd200c45898b7f162a3d345c08fa3012214f476f83d10c523dc45c4832b06721bdc5c386951f992c560aa862da00a07ec5be40318ee200c405881851fba10140b0804b00ce024431287070c3602a404e85eb00b6086480b9005043e07ec35f8b1a80b717e45f04031880a1dc40b0804b00ce024431486f70d2a189c384869d0c761894383861b016205e40c280ab013a17a43168edf07a20cac58a8339083a3b34599803100b63e4a018c06717a22c74018807880b7019c025850306de016c1c38f6916492cce0258b9b174e2e942818fcc962b02c42f48185080a) (ReplayFast.packedGroup 6 0x1c2431d836f17aa192460240b1806202c412985eb060a0c5479e810f174102c62f4815502620fc48098fb10d2e02c2098c13102aa301c01885e90cfe083c605467f8262055460380c900ce00c402585e902de19fc809856b1802024431387090d3a1a5c60180571dbe30143b880af049e2c8a3b8c5e900e240dc3ea469798022f3c2f485930b160d9c5ad467f826205546038bcf0bd2164c2c58409081a2d746014155806217a40aa83f1095619fa252c5e907e200c4253812f16aa306403983cd1d9a129475b84ad0856056c6098c1b0726214a33fc5e90cfe3f6c619840307fe2d5c7e3467f87e2404a0aac155026230bc2f485930b16102c20a84191d4e3fdc5ad8bd682ab05548098bd902da019c025813102aa404c2b580910bd217ac33f83671dbe1a5c3b882c51fba27aa3b8c057006217e46148be90192158234bc16d00ce012c04886270e121a7431d81e5170e2da41de467f8bd2164c2c585291f8e2c7431387090c7605b4033867e82ab04c40aa856b0d2e3f1c20486a3985217e461546978b26162c1b3852917b205b4033804b012218a437b8647015a02842f485eb0d2e140c4f482c505ce17e45f48f5b03d51a5e0b680670096024431387090c7619fe58d81e482ab02b40b6813100ce00c40258413081a105c6108c2917ae306412480910c4e18a438486f70c761a545d88f5920662dba098c15502620fc4617413182622f3c0aa80310bd212ac0338415083210446018c01180a140c198869706dd1896384869c826304c41f883f507f20fcc8098b868263055401885e9026212aa2b0c071049e02ba195c073079904c60b6815500ce012c20a84190ad6024431287070d4604c44fc8bd28263019c0b6804b0122189c384869d0c76162c20c8593082a14a420880a70262305c19583bc8263019c0b6804b0122189c384863b006217a42f58131058a04dc4f480cb01a2140c0868b788263019c0b6804b012218a437b869503ca1e1c281900506de04c20aac067009617a40aa867f162a1dc46058c0302de3b7c60290130ad6024431387090c761a742b083bc962b17a41fb83f316651dc633f8155202615ac7e3806702da012c04886270e1218ec0b68067177e2c6c2f48edf0c4e1c2434e8067162a079233fc15500ce012c2f480a1015a0fc43b88c0b180605bc76f8417180a15ac60080910c4a189c38387090c361a741de80010cfe2c8e5f083bf8a7a0efa33fc5eb182a086433f8b22962b17e41de8c228ee30554025877107e2019c0b6856b01222c547e34bc78c4e1c2431d816d00ce07945b48bc697b32f642fc8bdc962b17a476f86270e121a745df8bc70bf20fc405680a100ce2c525e3c6270e121a741f88067077a2e1a58acb1518463cfc5f44bbf8c4e1c2431d816d0ac12c9e190819e8ee305b41f880ad0142019c2f58413082e305c5e982490122189431387070e12186c31d869d077a00045b48be3182a0864593867f843e01ea195c16d00ce2da45f181fb200a2efa0aac5e90b26162c1b38155202614a41958bcf163a3002195c155202615ac1fa8067025e00c402585e902da024431387090c760cac062867f00e60f4400d8025015e093c0868bc68cff18a437b86950c4e1c2434e836707ea019c33f8bd50ee20fd433f86270e121a7403383bd184d19fe198867e86570fd480986290dee1a5431387090d3a18ec0b685e90d7e3dcc03983d1065615545ea4f7387ea0d9c033856117aa1dc67b9855107811afe20e85ed098e17a42f5877103c91586033856082ab0d9c2f485930b1605545e786bf16bb30045adc529163b140c2a98aba8d7f02b41fa806708263014198869717620dba34bc6930e121a741de415587ea019c025816d02aa15ac04886270e1218ec34b86bf014e00c481846bf80ce05b402580910c4e1c2431d80ad014204bc5e38b15200a117c5ad81fb16b91a5e31486f70d2a189c384863b02da0e2c1fa8067009615841b6415582da02b405380a107ea019c018804b0bd6055481a8091048a09245ec8bc908be08745ae802302190556209816d015a02841c583f500ce012c2f5903901220914124815517920cc460a821906da2c7410f86971fde1afa81cc04b0c4e18a438486f70c761a54324836ca06b104c05683f50c4e18a438486f70c761a543248bb117a940ce0539031821a40be0b68067019604ca324c16d00ce00141988137058a05520b1c12f0bd6058c3248ba305520c22816c0c11fc540ae2f48eb71e7a301a80bc5e913b701cc1e849d993b6156c4ec4fff852614f44b84ff78816105460c4fe380aa09440574fdf965630545f34fcf8722108a0b0c0730bd20f4419c801b079a17bc1288c0902c1147612f851c9f27105420c8c1e9eff026c056826a9eef10647b1c25f0acd3d5620c90129d4f102c20c8c2a965b2cb4617c0311ea92cb6804840b17ce15541b74787849a019c0b6804b012218a437b8695006217a45f28bc90f0e3a9c5f14787806217a4281836f17ce083e20584aa83cb2fb40388fcf17ba07ec0f2418b841e305c5f183f303163062107c3fb07ea2f940c58c20800f083c033816d058a001a107c0b301762cb2003c5e91dbe30cc60e8403048e012c04886290dee1a54323878700aa189c3848655006209446048c29000e2f5427f81f5034a156c1074007848e001c2a9820e8f0f))) (q (q (ReplayFast.packedGroup 6 0x14f45af405b9786000c58981350c22016c281865596f2045c5a9413581760fc409a836f86de2db2324c5eb015a02842f48031029e008c10e8bc3071602ec1f880030096058c7e680691d7518c65da8f47165d18465f68503179114760018b13172a1844804851c8c23000c5ca8b1316fe184428ecfa308221472308c0030c59157e001855d972a14762fc8b9085e30bc45af44a584922f220b0c16100063efc5c285e90bd601bc01883fb829e036408b8b4286e301bc79d814f002e03641b880ae82c309547e8820f02c2159a107c003006202e405980bb17562cac7a38b8c82c3000c20c8163082e104c1f880a1041e09147e88255006217a42f583fb02c22e34793814f16de036408b8b4a87f7000c01885e90bd62e24793814f16d603641dfc117168d058600180310bd217ac0b08b8b1e4e053c5b680d906df045c5a4420f9fa2083c804836e86e30304062815e86df000c5c08f2716be17a42f5806f0062053c06c82f1822e2cf2107d01306e2095400180a10826106420b836f03ca083c0b1824905e10dc605980bb1fbd0bc603583f104aa000c02580910c521bdc34a8161171a0bc45d88f271eb22dba0f2c003006217a42f58b8903ca2f8a1b7c003006217a42f58b7f03ca2f22107c003006217a42f58b8b17ca07967a9814e82c705c40ba8b751e4e2e420b0cbb1026b012c035861106dd03ce5e78c010bd2164c2c585291806140c55d405d8dd61a4434783128007017400140b1977a3fe202dc63117b9001e162829312d5000e01885e901620154804825100060fc400381350ace03cc60083ff00b60324057855d0fa903ce7ed803101e63dac2524135800e0fc4128836707f6016c604901316a9016e0b08c20800f0fc41fa83f907e62e1c28e8161182d000e05882510062000c003816d02c63cf48158130800f000c058825100aa04bc01885e90bd6001c02d8f3d06120aa40f28135019202bc036815b0e75079609a8409174d04d65d5811b16dd016e0038003016209448048055006207942b3820f06e204d402d420f980e30040648c09077e02ba09ac5e90bd604d202dc05b17d907967fb81e50416083c2fc80f2841f301c2048c02841707946158409183d08265f3840917c5079620684171831001e0588251006217a42f5800706120a3c0f2901317fe083c10484ab1781079600380b1006209442f5830905520a3c79e80032012019c02581e517fe083c1048bc1081610445f38c21048e082a107c007016200c412885eb06120aa4001900900ce012c5b78b5f1812091c5b6820b81223d4431286268413019c2f480d108be2a6c2af810683cb019c2f485ed0832103417884c717ce2dbc08780d108be2a6c1048106800f000c05882512012019c018804b000e159c79080910c4e1c2434e820b0cfe02c41288003000e159c02a80310bd217ac1078135858a1e0c2fc80af019230aa003c00301624024033804b026a0bc47908091000e301c2058c0a800f189c384869d00060bc4058900900ce0794003840b08223a9c7a88c2085e310642068c28826b000c05882512012019c018804b026a3c8404886270e121a74324820b97c2301c6008c091f2104d6033840d180e04d45f340038162094401885e90006082c0b681631e7a12ac098420b841602c40aac03104a217ac0aa420b800602c401882f104163d8c1b88c0b1ed6300a1dfc77118090dc680480310bd212ac079c5e90bd630745f48c331dbe0b140798c228417019c0258003016209441788f750122189c384869d201217a41b883bf04150bc600180b12012019c018804b0caa0bc479080910c4e1c2434e867f17c230047a88161180919fe31387090d3a02c480480310bd212ac003c06718662fa40038f511845195600180b104a2402402a8067009617a41b88f210122189c384869d077e2f846008f51180a01cc5dd43bf800602c4128900900aa04bc01885e90bd60efc06280af0f0617e481043bf893217e435f437180060bc67b180b0800702c412880310bd6000c0aacf3d06123d2c1548b62821f17a42f589e48007000c087816d02621054601410f800602c4804810f1e42019c02585e90122189c384869d02aa082e5f08c0318023b7c1df8c0482ab02c4804810f1e42019c0258091000617a42f58bc70bf20554162855313d505565f4841517c5000e0588031000605b40b5815516c9000e0589009021e3c84033804b01220dc431387090d3a000c6058411180a0cc41de4003816240240878f2100ce012c048862b0dbe1a0431486f70d2a189c38486550c760dc404d825100aa07941628137000a000c5ea820b09fe087c17841e5a0122fa420886290dee1a5480481e5165a2f921b8c38b021e02c403380310096024431486f70d2a1924600837102ab05545f743718bd22d9422f8a9b0ab60dc2324c0670096024431387090c762c6c107c5f903c9055602a82a31fb2008c089410f81624024033804b0832105c098810f18062f8c09ac2c5048a024431387090c7604d2098c16d02de302a087c0670096043c048813102aa09145f74155816240240988bde821f104c08741318826106404d80b104a24024033804b0262043c0488ebd174609145ce4131883a02c48048067009617b40c684c7021e02442f485eb13ca2ac410482e917c1043e0588251176218a437b86950c4e) (ReplayFast.packedGroup 6 0x15760018ada8a3b000c56b45158a8e17da252c6090bed0ff633483fb8dd2197a1e8c0ef12210f360bc8f8a877f181c755437f8a960f9a1b8c157007a03ea1b7c17d09620682107c05706fd06a6258814f82fa12a20a5c0c7086904d634286a0821f0bc400385eb04a60c547db83048013186c3838638800f043c02a80071e4e01bc2f485970b1617ac0048177029e008c7ec82af06423faa004c0090061032e11f80c104dd0026087825100aa001c0018b03041e2c44004814b012301bc0c181628013000c8048af307fe09147938adf009a2b9c0b3806b026a024431387090c16000c7938adf009a01ac03785e90bd617e458581831ed6053c33a8b0101960364575833115b606a401c8008841f083c0aa41a58bd63f9a087c007021e3c9c2cb858b056a000c57d81a505e3000c57b41a5864202c2087c031000e3c9c2cb858b056a043a088c1cd1d5d043e09785831e4e01bc00185eb15de2c0c5738adf0492059c149810f162214f4579824f043a008c78981830295043e035804f000617ac12a8fd1160a04d41f980910c521bdc323810f03d606940d5821d15e5043e12a8bb0800f001c804810f0222097c2b285151725043e0878007018a0944137800306422bda107c2510a2a1592087c03103ca043c0039009000617a42f58b1107fa2bca087c10f1eee001a0aac003161d043e0018afb02aa001c8048fd10006043c579420b80e23ac20f2c003160500be3158090800f000c571800315f6000c58181e50ad6001c105817d005e401460a806700062bbc5888ae715d62b5c02783ff006a082605a8f68805f165c2c58209056a0794017420b83ca0552104c1e5000e061c0aa41e59672001a017c003005e2bca0c5c0031621001e00380f380062b8a003c0070063000c57d400780ce00c42f5800700e2093c10e80190432087c60a900502da062c0f2800301e62c0a0f2c0c9081202ba079c00316220ffc577804f01e5062e2f5800700e2093c10e8019200a305410c821f0062019c0b68b551eba03cc0aa81638192058620580ae82ab000c588814b8bf22c2a018c00315c6001c813841700062bec03380311fa2001c038824f0bd6086410f8c15200a080c7ae818b01e504c6004860d0c3d03ce0018aef160a2bac56b8249006a02dc03dd01100f5001e0038031022205b40988c0517c230047b5853d01e500c60188b851eaa058a018cf55026100be16280030bd62bbc56f8fff1621001e0018ae3005e042c2cb858b056a000c2f485eb15de2b7c0038afa805f042c017803102233d3c59a4031800617a42f58afb16060ff4588402f805e031412a80530b2e162c0888ebd055900be7e8803102962e345bd80bd005e404a0a5d0131fa2042c0188419005e052c087c2c50bda131c087414b980e02f45d1413580062b9c05e8b048217000c57940b9815e00740864031806209141218bce806312945f0402f882e3d741f88f4d0122189c314862b0e121bdc36f863b0c8e1a0401780310136016e12a826e8063000c018828f15c6000c57d8053205e042a018c30b082e3d7402d8b9900622dfa02dc4171eba2f3c018c25503562ec40f5402f8c4e1c2431d8be120662e02001c02f02aa00bc00180310b2e162c2f58253060a0c2418a8fbd056100be00180310bd217ac0178b851f7e01bc1fd402f82c200c42f485ef005e016c804825102960efc09a841d00e60f341e88c111fc5016e0178003006217a42f580b900b601cc76f83d1171200940a7405b82c200bc018805b0296093c2f485eb00de00c40a780d91e4e07941b785e90bd601bc018814f01b23c9c0018b130a7a0bc20f2c5e90bd601bc018814f01b23c9c32a40b9805e00c42f484ab02c200bc00180310bd202e403983d1004a3c4c2ae40b982c20d9c2b5802f00062c4c0188b550abe052c1278f2300d23f742f485eb00de00c40a780cb1e4e000c0b18b7917362f741498107017202cc318414b8bd217ac1b8413580063d5a017c16100062c4c01885e9015a00bc0a58163026a40245e1820f0416082429e81e5182e1024610420f815a029c0b09009077e3c9c2f485eb014200c40a780230196052c1f885970b163f6414782af0a3a30241078c2916de2f9c22f8069020d1476056800316263afc5e88ba50a7a2ea21dfc003162600c45c68b9518123e8a09ac02f029604d20f2cedf181230620a5c0ad0142000c58980310bd217ac2058ea708222e34610814f0a7a008c10e8be6826b058401780ad006204d460486a2826b058405680a1006217a42f5805b1e4e053c01180d9043a04d202dc00316262e545bf862d1f4500be05680a70142058400180310bd217ac02d81e502c60efc8048bc3005e3c9c0a7802301b207d40a5900900061074589841b0a362fac61b853d18490efe001805b03ca058c0b0856b077d079605680a100062c4c0188f931ed610440f2853d182d0efe05680a1006217a42f5802f1e4e053c01180d9043a04d40a5cedf077e2daa09ac00316263e3432a853d06dd00be05d83f1015a02840018b13009617a42f58b89172a3b7c7d18b8b200a305410c806b16fa2c5c10f8091005e3d9c03d405b8b2e162c0b0851d1e4e016c05385e90bd60284018814f004602b47ec82af1d7e052a02dc5eb015a02842f48031029e008c10e80d91e4e000c58986490822016c0b88b7916da)) (q (ReplayFast.packedGroup 6 0x32f41c38e509db3380c705853d1c293b4635186e49d9f16ec764c6050bc11c3e039806d0042003438783e89d8314b427a4ebd839613aa75bc07300de1252758c1051b313a9e21584c89d433a8c2fe4e3181de31e61448c6f8cda1c142e44c378b4615242fb4c338d0a19a2617c275051130ae036806f02b91cee036806f0e7530a60e48c2784ea3df2612c2e70605308e26784e48e77066c0ad47278e4e1ce6036801d001a01bc395c0f702b91c9e39387390e551c9e07787268e7301cc037872f0e4e1cec13c8289092e1254331843b0e72126435885b9020a11bc2324c218b723bda60fc66d0d5d142e285859e983b2c6c11f4c1b840e0b342a08c198d2e19ea60bc09f012609ba609c00d003e076a608c43707d5302e35a87129813027c049826a980f095c0dc81f4980b010404641bf837e07042cf4c038b3e070416e4c01807a0304117808c97df16bc2fe4bed818a05ec0574beb87b217da5f3c32104d12f8e0628be182fa02ba5efc4bb09012f7620b837c97b3093c1354bd7849e38c2386c70d0df12f5675685c697a7133c2744bd1965e15025e7c56f179318543804bc78572178a0b5c02d00f104de0b580d1026d2f0e0388259015d03960728f10978331e429e8c6e977f011c0144bbd89b62eee2df859e811f13ec2a38549011d2ed60bf80df02252ec62a08bab85be080c16b42d1860a0b445774ba9847609c6060808c84d309c404c8268974f3bbc3454ba585e62e8e13d82d6967b021c0af47f58aaa15ba0b1c16309911fce26684e48fd714243efc67f0d851f4630285f681eb03ec00780f48f93154c2fe43658fa21f243fa85a10bd20d943ef85f68eaf0964183436580ca01a41b287eb0a921fcc3ab87b58dba1984113436586ca152c3da43658eae0d9459e87b486cb1b7433083648fbf180c3ef4ba189c62e7635186d896670a2c2bd84e886cb01940348b3286bb0d74009836497371b745ccc66104492e4e061808c972301041ed833906bd2e361a684e28f931f2437d86d70fe50b2e17182ca970f019403482268fe701ac03487f2970b021c5bec14302b92dee30384c096f312642fd4b7584ea0b9414c4b6f8b3213dc27a804706760d7a5b6c4991e191f265ab846d0f912dae33c8eef1f711fce3f98b698aa6150a5b2c19b06512d8e16f82d896bb050c2494b5b89b200a25abc5a70b912d562d1851496a7136426b8028969306640c980ae968f0b7c1874b4384ee0b3259ec5470fe61fac59ac06b00d22cb2599c1cb04512cbe37e86d8965b133c2a24b2b84b20b4c7d74b25801e075a591c337073a3b6a58ec32b13b60ce41f746938c3a1a4a0b0c17d018e058258dc5a303b52c5e2a583ec962b026c04c85669627094c1354b1181b205dc0a88146961f02dc01b8076961709ac0568434961300f407b4b0582f20c6c0d14b03897a17da580c09704d50ace1d682b28687032413542a7a052067a14fc29f054e0d061a183410b3d2bf603482451e812bee19e835e95ef0c9c2fb46df84761b7a133c253018a0c6c1334af3819209ba577c30515b60c1a575c25504d52b9e064843495c70c6c1298ff495bf05ec0cf4adb84f60b7256bc25304dd27e617b80ae82c7094c0c481628fab06243ea49e9865a0db24b5c10d004a3b6a429c415041d1f561308ec88f8310541be4787882a3b6a3c1c02301ed1dc613b82c68e1f0d842a383ea8e17009c0ed470988123b6a383c2871e0e1bfe344830c847b08f42fb46f7866e3b6a37ac5dd09091bce25684368de30cdc10746ed8caa198a374c409041d1b7e1f1808c8db713cc1b0433d867a0cec2cf46d5807e08f41f2808c8da7098418346d181ae0432159c5dd0a710aae1558591056503e600980f880f7019403d46cd867e3b62364c0bb1f9d1b1e24c87c08d8317ac77046bf872a3b7235cc5e91d9d0836034820c8267019c099413780ce04da03bc06500ed0db6028836c86e701441b941eb809e07aa1dec06b077901e60328078878301ac1e046b58dfe1bc2356c6ff0da11a9e37f86b48d331bfc34c46738dfe19ca327c6ff0c9d18d637f86348d471bfc363465b8e16196a34dc70716491a46383869a8d1f1a44347467d8d2219f2336c6910cd9198634886608ca71a4432946a18d821ae234ec6c10d591a5e37486da8d2b1ba436946858dd21b2232ac70f0ca91a0638786d48cff1c3c36646758d0a1a9a321c6df0c8515fe37a857e8cbf1bcc2bf46558dda15fa324c0551fb1191e0388ee48bcf16842f3463b818e3b021e4c0730791023e036808e811b01b404644f78b4613da0f9c05503e50f2e03983ca879f01cc1e741f780aa07da0fac05503e907e602a81f8843b01c410e421780e2085a10cc0710431086e038821a85b317ac16c45df8b42177a249c5e9092512562f48494892f17a424b44918bd212421bcc05706f1044e0298112811701b4045408980da0222086c053021913d62d184f489fb168c27e44f98b4613e227dc5a309f517862d085e08bcb16842f245e38b42178a16dc5eb05b50b5e2f582d68c7301bc750414980de05220a3c06f028d0536037814c86f7015c1bd437d80ae0df2318c3bb021d069603881a48c5b000c7c4462b867e3b42314c0031615189e0018b088c3f000c582461180062c02306c00315f9182e0018aee8b07000c575456b80062b9a2afc00315bd) (ReplayFast.packedGroup 6 0x35469c8d8b1aa503562568d5500aa1b6c69740d380aa34f46ab86db03f634c2002cc59070200140f387c7090e315a002c0551892014c6208c4b014e01247308c4502ca047462b84ad18aa175462d83f5070602f42ee800506d2117423080d3020e0354032806b00ce30e46298c43091a0f22083c0551892029404a82492032313206ac1651f82183c06a40d398ae312c2ee80551892069c0d780d3188e1b0c37c84f309ce17143f740d5820a07aa069c1af035a1952002c0551892014c62080490e3e1f34148830304920a4c7b081071ebe001406980d506e614142808e8a8523140c1258f611ebe0dcc00283350666041c14a82911d17171432a86f89cc312c425a8e5b98ae0e2462a4dfb89aa13da6e8c53b0a72135427d4db3814a025429d854904d5082603382089b6310dc6b145279e0e0a32291c5270b1a148a6c8c0a3012a068a6c5c6db1b1307ec6964b458036002c2d18361168935ee6c8811b1ba935d61c38e408db7006c00586da9aa313cc7b94d2180ae014c6ba81171a4134fe2d385fa9a77152c04383ee9947199437d4b8f971e172a3bcc0a3012a068c1b5471d80ca01ac38e8c3b07b632ca3b0c1e31961079e3b081e70ef11e9e07b836a8ef31e9c3bc81170236028c02c80950346005c00580f71a4d1e9e3bc80a300b202540d180531af2014c00b800b024203dc68e477980a631dc0518059012a068c64580170016045407b8c5a8ebb014c63b471b887a3c122eac0570baa0e2c1c88d508bab015c6288383189d0dae0298db280b31d8402c81e78bba029c05184a9002e002c07b876301de35320f1c38b072238fa02cc7650ec21e9c69d85d503c6014c02c8c7683c7005c00580f700a6016468e8321024235e202cc017001603dc02b81e300b2357c08b8cd883c7015469f81171945016600b800b01ee006402c8f7d03b6078c62d81150642322a0f1c11703f634ca02cc3f5002e002c07b80490eea1d74082810301fe1c6c3bc80ef03ce078c1b58c5b017601643414d3b9d6239823b2c5bd056e3b223b0c7a7083a015c02987611b163e347818765076e1dcc758879d020a36c23b2cf8d1e06362c3b0805500a635ec3b98d3b0eca37ec6c44d7b8a6234ee7c68e5b0ec2002c00c8e9303b634ec1908d7a9a7707ec1908dd09a5f34ec0fd8d2e9cb71d847588ce49b171d843d38eb100ae33941c58e8e8ec33e343d3841d00ae1d843e383b70ba63a4a3b0cf030c0a177c3e38d8b0ec11c1e13a87069cab3c1c34483128ecb14ac74b475d8eba07a43b24e238fe637f661982869ba3014c6d6cd81192e046c6e44d7b80aa014c6508d119b12046c6e84c8d80aa014c6468c63024a3442646c055023e046462447618f8e14c43b0800b0032076c02a80530eee1d8c3ec8105039a35ea3b0c00b0032076c02a80530ec21f0c0e68c8d023e35ea6c5c52f1d2d1f1e3df84710f451e9e75887a700aa002c00c87bf1cb61f1c71181fb1d3637f40ed85311ca91f1e0298e8b1b5a1f1c0528af28f8f01540298e8b1b161e9c3df8e5b0f8e181415b8e970b76177c2978e549d2f1ddc0f487dc9d171e9c3df811f1cb7015c0298ce518ea116466b47c78f4e3ac43e34e5580a6015c0538095086e3a5c6d68e8b071a11643ce47c780a6015c02a8e5b1caa39346cc8e1108b23dac2dd85bd0eeb1f1c0f487749ed702942f1860515e53ac605380a309513a4e05380a300a63a4c758811f09523662758c0a7014612a472d4e93814e028c2548cb89c4f32dc08e8c668f4f029c05184a90f4d36ce68f8db31896014c6f2c11518cd36ce0298c7f1a3f347c08d81211a25347e68f81171ae5338600b800b01ed322608b8d948f4f322405180951c4e17742ea8ce103460adc7b487a699c3322471385dd1b663da46704db39bca36ca713cc891ed5377608d8ddc9bcb046c6f24db380a636ca644c0a3014e12a47e680531c4e32247de8fbf0ef23ac43e34c898146029c2548fcd00a636cc05180a709523f3400b800b1d26322415b877701ee041462c8e9d81de1d82644c0a3014e12a404a80170016068c644811501ee3162749c117002e002c07b8d6a9c4f029c052805700aa13fc2b48e271d26140c74e4fcd8bba0eb472a4fc79c9a140c7314fbf814e029402b80550b76159c2934fbd814a028c02a8053055616f41588ec904f60c127dbc5550bf53ec61728efd1f5f0c347d1c68f0e313e4e0a181589f233c1c1444dfb820a1e723d3c00b003237ec0ed8f7d19c6015403087730f4e07a47104f8d814a02541374dfb80aa338c71081fb1bf53e2602b80531b2632c408d8dd69efb015c02a8f7589aa14927b9c00b0032076a7b5ce551ed3029c04a84369ecf00440f94f6384f60b627aec17f02190f261ed833907913d6e2458f109eb306ec0f94f57868e167a7aac24303d50d8e02283629ea7057c06c8f109ea304bc1dd84949e9f2d242634f4d8d02198a7a5c10d0569343e077881e966703bc39146e99a5634bc22c8d0e8173014c05c46af8bd617da2bcc6070bed0ed61da86e9077113a61a686af08a615e42be84e918660a22357c6ab0d5e1a143368b329e8f0d347a0c4cf09c53cfe0bd8bc297ff2ffc13085649e771b8c2b94f2382b6056401e808c9d8313547604ba18aa6133c5d0853e9e431544269853e9dcb0d4c1ac80289dc30b941874edd9c8e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c6002811501aa0e2c1c0803b006604c41968ecb191504c609880d507160e04230803b00660a545a284bd02ca0c8c61f84b907ca066c1b9432388c2177419184ef0a750c8e5a285f6852b0e2c1c086f5191504c606a803b00660e0437a838108c20e2c14a801b014e01d4098901700160d7c1918c8b097a2faa191c3810912176c2fb4131883a0e0400d800b06be0a541f5410783ae13ea066c3c9014e029404a85dd15e636cc21b853b0b4615e2051c4450b3d00ee0028117000a046406a80050702028c04a8115190e00ec666838319be03340d184b519ca117c74e40cd8ad23da202cc58f0b3a0ad201dc381052a2c1c313832300670014019803b022e046465b403b806603540298c67071a365a019c00501d60dac06a838100a600cc633838b0aba3222019c00501d60dac06a83810146025408b803b0066117c65c84b103460164243403b800a03ac1b580d5070232bc1c1855d196900ce002811715ea03ac1b582f1070200cc3bc84bd020d00ce02a8005022e326c1c080eb06d6157465a86d5191e069c019801b0016033401d835e819b0014024c0eb06d6066c39b403b800a045c38e80cd01aa012401d83e507b230ec65980b700f20cc409846d5800a045c1c086db197500ee02a8005022e326c57a80eb06d60bc402987770bed00ce02a8005022e326c57a80eb06d60bc4051809500a600cc01d8039187632bc64786d50bee12f40d18777863e0aac65682930eed088622e8461014e029404a87ef15e5035606a800500a6015c11081171b2512e605180950016067c0d0808b07ca15e2110c4b9044115a60cd8b3289e339d41c88e8c89730c847c6437396063642110c0d5000a08840758d2084430354090800481ab015c0028053196231b406a8221065b0c846c8422180ae0cb466a84bb04420dcc0cd82c086e7028c04a8b26865b015c029811918d9088602b84bd15fe18441c085dd020e0882148c5dd19b1041e14a85f681ab045464140058702029c04a8005086e0184083805701aa32c4657838319690356083806101aa088602b8cd902e7333c1c18ce281ab035400283811d950016030810701aa0014052805718920a4419681731d7e320a0b9cd190702014c3de8373189e31ac640817308be12ec5818ccb06e21f0c6678c3d016e088401a8c9109e214ea1b9c3730976338462243738706029475f8c84865b0a44030810701aa015c6588caf18fe0e0c25d8cb485233124030810701aa00141c0805705220bc457a8cb1195e0e0c1968cb506e615a425c8c3a8ad3188c05a803700f10dce02b8cb100a6319c22f8401014e029480d837309fe140c2b48cbc8523018402b829119c2314225cc4b90bee029c04a83e308690a460028499031a035408380610f5a0e040298ce11882117c62d87c305211eb600287bd01aa041c0308d190bee12e4695845f0f5934ae0298c6b070631c23d6c10700c2035468c80050f7a17dc25c86070f5a029404a87371a7609b23dec0530bd2157c22f87bc9a33005c00580f715b10a462f98291098d1f0e2d085dd0c06333c0aa834d0f8614543d64c538702014c2af8add18d60e0c6388c77097217746294c4980c201546708c4898a717dc148c0a7012a0a422aec4bb1ed106b626a84f4820f0e0400d800b06be005c00580f701aa041c0d6855d18a6316c6b184bb0236349a629c0d518a634aa2aec55d070211840298d1908ba34ba0d6c1071a560e0406a81ad18a715741c08461187317746d983239f1a07ae19185f6835b029c04a8db0820f00146ab84011a560e2c62d81ad03d613cc6238421020d07ae032806b18720f6c629410780aa31240d3810700a631040b980491ec23e3c6ad81eb052634f46264d5b814e029427f85550ad231720d6cd57071634ac62d80d50bba06b26abcd2b01aa338402b8d5f1aab17746a8c381090934f618a8f8c9a6f155428346178c2e172a698c55505ca2fba695cd2b07020bc406a8f6908ba1184697c4b90bed34ae6958ce11a9134ae695800b002e0e2c07b8c4a9a57015c6708d469a2f345c65883931c7d345e1c68385195d310e78585c6968b029c052801b202e3ccc00347c797923bfa06ac381014e029404a8057079233843e380d518a22b6462b8385189e2bcc22e87ef8af210da06acce10f8e0f241c080a501aa0e1c1c68b451aaa3da4579845d0af1035602b805301aa345a3e3c0570f8e1fbc6ad83951ab11fbe1c6838b1ac11f1e02b8e5b18a11efe1c58e528ec70e5472446f3871a1bca38fc45f0f7d1bce1c58e988bab30cc275445d814e025422e45058e1a3bfa280c11d18fd139e7bd8c2e88c3006c00585a306c111761ef843484430fd4024845d194e01a4121869b0c3614ec04a800b0a8e1524278808d192230f4110807688bb029400c82170a9214ea1e4c0a70036405c087433582863d8a002cce100090cce6378fb8852b006c00583610a8e0d7a148c4350a8e14ea0d7c1cd0ec506b61c0853a81a73a341ca8e90800b001402b8c5101a635646af85d500aa34dc1c086db03f634aa0b2c3810036002c1af40d380ae00146288d5d00a6345c06984ad01ab047c6ad40d387023da2002c381014e0254002838b071a034c6b38d630de635aa069c0050702034c7b483870716354c06a8d511a59035602a81fb1a71034e1c08005070e0e341c5805501a6) (ReplayFast.packedGroup 6 0xbcc13d8f4aa0bb0724143505b8a4a148482cc4171db5415e05481891de135ae2a38d6aa0ab168c2a386aea0a7396c1728faea0a3154c827cbcf1dfd40fe2de827b207d41362a985b10bf9412e32e868b061a0c4c16f818d05ae057c1018075044d41262a381ac9a5734ac32e4b478cba1a2c112822b040601d416b8b4702bd411e1fd90458d1a0c32821c1c91ef941063e187ef0a8e3d8281fc2d905ae04ec09f81731e950c8e2f5802905020c8a7dfcba505e63efa81ec1cf0ccb169c332503b9e0e1aca81cc339079d40de51588e5156e269c757c1cf0e0d199677f8eaf0df615ec33250358aee37f2293c5270b9540ce4738f8f135140c62df84dd0b3d40ae2cc858f205540be16e82d904b2085a815c1ef0a513ab675685c4a05303ac6174c3398662f4a810c27b05fa0b5a80dc55b1e423cb45f750198b4217ac13d85bd0b3d31c66388216a027184c2e3500985ca1c1a5eacbd51e813fbe7908f2d1fdd40162c881f30a513ffe0778eca98e313646384ff9808e0d827fbc31308d206342614fef8ab616bc2fd4feb83963aba7f3c0bf01113f7e2c085850a3d3f7613d8ba505e616f415b817305593f6e17f8bc2968f06345a34fd984ea16dc32a4b5b89fa13dc1ad8b5a986730cc1464fcf9f5e396a7b0cf610786050c3e184930b32167436082d909f609641ed835b042e056c39580191e7d18d613d85bf056104b6345863502593f362368475149d112626782750b663df433486630d0a19542248bd29947073c6518e9e8e5701fc3954fbf82e61b6a7dec18d06253ede5d585fc9f1f073c7bec275050d3d5e1a28f56900f11b454f47ef8fde201c3bc81430e553dee13d82f305b11fbe01180250fdd3dce619828a9ed7156c564466785ca199a26fc34709bd3da620e84c09ec3110c0a284929ebb07343f94f5b880e0f2a7aac5eb04f62ef279cc33f081e0f2a799c0ad060d3c6621e8a96994709d46514f0b880e10da782c5bb0a513b2e29385c89d93276c20383ee9d831b643518f408f5300143d44eb19ba213f274ec24f04393a6e0118025043a02b44ed4da3815202ac6d14b43825e2d0a749c025002603da216c42d015d36be07782888037006c6d74e918b42180c2fb4e8fa00e1722745c18d02b52ee61608bb89cc31a043704e5b8b660b942fe4db381d604bc0ae4db18276056a6d7c0a713b506f60de87709b57104c12d8da29b4b07040d984f69b47087401389da89e316a42788f209b232fac3894d8b88ea29826b5c3571d81359e0bf80df0291357e17289029abb031c21b46678cce30ba69ec52b09aa34f20d6c52b0359356e36b8d578dc615b26aac5af1f6d354626786d49a7b16ec28f4d378aaa28ea695ceef0519348633182869a33041477a45278a4e1bea5cec4cf173a3d1a648c2df0a09322600981da990b0064052821c8fa316843e84b9d973a1512386c70d0b91320e1b4850682cb154c0b24c8185c627da638c1b309f5314e29485210a5e3b6a627c42b08fa1302624c35709f530f62a98f189873011c1f74c1f96d2154c60ec6970e2a17f25f6c35b03aa13ea5f5c6fd1dfd2cce2d982e516652e562aa8bee971705dc0574b8986b60fba3afc0050ebd2e06127826e8e6300143984b7f983e0a325b3c1b904ae08721d1c3a3168b14a42994b3383d2033257ec16d15f92cbe2fa8c1c964f16bc69b445d883a1172582c0c516092c8e05b80789607094c5f6429587e60a5257fc0df1eb9277e1728efc8da7062436946df81861b7a35cc0030d710d9603385e900d62e2c76f8b8900d22e048048b7f13be2e542c9858b06c905362f485eb029a009479c80ab13b60604003432d83060cb256ec3dd046a1de63bc808d100f004400987ef842e02b41e547eb828612523e1c1430f7b124c2ce82dc8f5b019c0348b428ef3026404d8217004e0f2a3bbc41904b602ba1b2c5030a520d923aec41516451cde2c882d68e3b1d642a487ec8deb066c26346f3836207ca36dc27b05591b560e684e48d7f1dac323c5650dae186637185698aa615ba2b2c06b00d22da22b1c1cb0fe5157612881f88a03008c00781da89e32cbc2e444b98ae62f242e5448983563d52243cd1f196d118668f8c671a3e140222ec38b09e10f662aa855314d1034e0698ce30d7e339a069c6f301a50dce768856e865b039c7ad407b816e0fe403d43238b3e0cf4184c4dd005105962d38164852b0cbc1de422185ba0c220b9c1b90c8d04c609887fd039a201a098c1c90396207a06ac563015a1592066c5550bfa1c4c33986ad052e15ec284403b899a1fcc2aa87ea806706842bc819e800b014c002803b01aa00cc1c683810abe0e2c6d5838704423692019c0530abe0e046398389070a31c41108c6a800b00ec01980d5070200140668ecb0eb903361c080a7012a10dc1c08387052a0e2c029855f187236ba002c03b0066001409880cd02e50a56029846116cd033625d8053070204840668d7882e7014c01d855f02622b7406a80331a5e0e0422e8c528263014c01d8173070200cc2af80d50262118461c875c82e70e0406a803b0262014c02a838b1b5e361c36d81fb1afd04c60298d2b070e0e2c6d1403b800a045c098803b000a00cc06a81151aa20e042ee832302e504c601d80331aaa04c41c0803b000a0a5408b8ce3064715746454295822a00120b2c6190bf5)) (q (ReplayFast.packedGroup 6 0x1264144903b08c91f5684f87d50fcb18142d0801b0a9a1aba3eaca9515622a5484f8fdd135a050c2d98ee912ae09d43f087e51546426c21e85990b3a0b6416e82df05ee05cc5e183c30fd612643ea84151dfa3c1438890ab158d427e54a909f156141361b98c22952b42cc8268fdd1296238454a89a1039e16c4228c2750517133c21e86550d86198c5e98451051541368598a77216642d481f82df209941a60119068a09b252c470904d039e154c5a350b5944a42d44704b47899e1c4438a86c50cb61b5c30a8bd3045614fc5a38570a16b252c4d090b51d5d41368268a94a16b0b944d046ed8b7209d43764da9820a11c41b48da8970701cc5c150b38286168400d909f0c0a1abc84e854d0b3a3ba463882d905ba40bc16f82f705ea080c00c90b3015d36be13a8daea1670f0c3f590b1893242c235ac2750b721ad2858c553215142be0978158a15b3dbc61150ab899a1bba854d0a51e5a18025a3c07506920eec5a3499b8b6216cc4cd50a793be3bee77d8f7ca0cb056483280a902f63bc260ecc1d214b133c2a050a38aa61502695c1cf1a5608a2850c1cd089119863308c22980717ac601902ea13f3d8484e47ef82861fbc24a509d82862d7424b832320ed198633086caa137050c24b8b5d07860c8c254509987ba056a84bc18d00b942560e790939bfa308a02ec05d0ae542462b9908f8d1a0c32768ced10ae52d1e20e83e88a132adc47284eb0d462d1a216c4d30b6e15440f48508884b109421644e981de073c274508d839a09d471150818bd640bc16e8023004e11140df50718022008c8404b0982b21bf6584815a863f097c7ac401b8dfa006c18f90550c0a09a2615c5531cbd0c7e0a18c2b0646423418f9070a11b30ac00d860502860c8c25480a1015a026c2088ef11e46125c18b858f0bc2178c29884808d1b1854346508b81c64092844c555209d352e2b786e31a961b82843c41106554216203832aa1070eec1f3507387760d241f34d4b8dae3a8c5d846fd92961bf4134860520aa352c0a18c2b210640bc839878380221e0a841c1430b3a0a0c24b84110796004c840c0f7017d352e6a586fc9ec3050c7b05019817e0c96020815c863f050c00d832504f60c7c80c507f8aa6396a83cc17320eb0a8416b50718eae1674835d077092d1d5e16e875705b1415e2d78a52a0830d6427c4f618b3a0c7e221902f00220c7a69fcd3f0345352e134860520aa29da69fc09b0951006e00d89390dfb006c37e8a869823154c2d985fa8dfb30440a18d4b1ef6006c542899504ea16b461584990aa634fc38887131e0e1bf4144844d0b9136466c88d3e9e970c1c7784d4b9a96006c5434da588220f2a6a5cc11003630ac24c8143150a28442a98d3f1f621c644ca868f04f62d8c1864c2b8286410424a4c11803629da5f7c25f03e52f4626a84f8817f05640ae80bf01192eee2a9856c97230044013835e9713168c26a8bba93132f442e347378a8e020c5c446178b6617f22e0c5470026020c1ad8ec88a2f0a0416b40cd8b660332243c61708a50c962cd84d9205d0c7e07b9070863311d44c4401b8036050c18c83230a8e12a405080a70786105420c831f092e0d541ab835b0b1e16642ce844300520b740b98da50a5214e2191c09d20ad0c7e20583c307cd0c662a38f610fd5041e036807301260284608401b820e0c6400d401580de0054837431986b60c6418f902f027e03da18fc28301ed0c661ad87828037352c083835b06ae0d5482a854718560c8c28b8319064a0c7c39b801a8633151c083835506b630ac19185171e96352c82a848706320b5c2cd828103ae13da28bcda520e9006e615854720aa2fbc8359075012a029c00d843707d60dac0a9831f05b50c8e6158f4b1a96128c083835b06ae0d5482a84ed09e641e4192831902b2057c83f813b00fe2e441f083230b221704288851705ae106c7e69074864713b41918538a0f3041c2768c2b1e96352c1ab835b06aa41545318487063e14e4191859105b204fc83c432397de41ac00b844506452fbe011844517dd41fe02a817320fb419c16b448786ae298c23f8159176a121a7e6c0190386085405743238b462fbc1918ed500aa015c05285670a51298e7e68a62a0f3041c1ab847f1e9640942304f4b8a8e352c083835706b60d5413d8f7b174a31c409d813f02e63d2c2df90750a72369283ad07520d5352e304905498e301bc00f902e94c7298c2358aa488c3365c65b81171a95041e82a854708c235ac30481071d9241e4036808318e22e942e0907d17de005c07b82bf03ae13ec2cd902f02a60daa83ec5471d9241e4036808317de41aa230c547020e118283dc10d0555118682a860908fe151c764806d010601fc6388ba520fa41ac833802320f60b5c81280f706320c7c230507d814e006c21b83e6a0f718245d280230502409407b82d706320c7c2434c7198e2029410a906aa0f316642ce844509f604fc3604107804e004c26b8106a0ef10442545075814a085a839d02f02b205740088197011941c683282d902f60562794c2d7049e3ca2837c2d905b601c4833506d80de01c416d506ba0ce00a4834c13f205d419e1408283005141960ac815d017e068a764cec907d9418e127821697df168c2f5828109b2167a5d8c4d30ab62ec45f745e58a561792830d03f05be417e7d785fc9e97) (ReplayFast.packedGroup 6 0x1fba2a2c3bb0a89201e04c8097060d1fbe47b8965136a3abc51f4137803617ac3ab8323032604da3f5c53b0a3d1296267853e8227104c5c1400980121cac638801b0012181c0cd81130bd61fac2ce85890bee153425287ee8fd713a43f7472b84f641a400d819b174a0bcc12782171e52004439544e98286201c560400982261fac13d8c710fde16242f580090a9a13a42fb4c718382044a004c5c300112f1e12983068fdf328c4a847eb8fd6044c3f785cb0df61b5c2a98c3d175642923f7c951207a23923f5c01b0226050c16c82df05ba40bc10a801920d231c45ab86f91d463c3424c87eb0fde0f0c5a48b088d5718542b4465f887a28620e0c553179e2d5a09bc13702b5044e35581c10b1217ac089854d0bee29fc274c01b0c0e09ec2ce814316ba125c250849f096e01cc1e5815b1e96004c04c808c826f17dc1f184c6822709ec2c482730b3a006c2f581130336181c2fb8137094a2afc54d88e7153a073c14544a58286426424b42bd8506050c58441378c0e25944a48905099e10f42dc86550cbe1b0c3508f47126610ac37a84991dcd044e13d827307ba002413684cf157d002613d82830b3a006c161814316ba125c2508073078a044c7a580a520ce0af4584802b010612c425a8d091ca6365c6e18b23001204da1eec92512ca252448284cf0aa610f42d8906084db2a7421e84a48383070400d828304da0f740cd8e311352050c27443dd84da09ec1ee9053118728ac4d382e5206d0f7613d859d1246251c4818951087a2d7424c8f6a84db006c13d828304e609b40cd8e311352050c461426d803609ec13983dd04d91ad6301847d178d09b6267906504da3d8446b88a3116e10f435a4449839e11244c3506584da4192797c8f91ed22452461c4cf20e2235c4518f2f118541c68328f61839e11244c3834d01de3d82832c4cf128223f44958f2f887a16e47978f468d6b1ad42a987131cb541866058e5a99071544641505380360f7630185eb1d2209ec2c8859d02862d7424b83dd02b612c45e34d578d8a355a823ca29207715442b745098a1228aa7b4c2e51f62424424c8f68a06b154c819c1cd20993fae2a9904c9fbb154c0e5904c958341c481746ab8d56070453f8a9302860b7410182d905be42c43f746ab8d562b025cdc13b06452b065cd880715822afa5cdcac1147e2afc47b801b02860b6481782dd05be085410187db0326056c03a9047044d2b065608b4791ce2a742d8855312a6073c5a385fd05be0b5c1018b9b21492b0600d814305b20b7416f820304b21f6c25082ff0fd60eec59686970e2a1f2454dc5b10b66267a3dac01b02860b6416e820304b21f6c25081930fd6056c1dd80750f6a2cb2355c01b0d56066c7ee880713522a6c274ca5b11ca13a44a84a9b833626a4301855315360d347a38ac10d861b141018ea30dc60b5c2b682df083a180424c86f49537261c52688c30b6624ac0e784508d57006c7e68feb15362394515843d04da296c1a6850901d6114c35586851d7914264728509039e25427f5cfcd003609b42a98feb06e63d1a7f9c6e30add3fae5018a4d0b62414c83089868d4b3e8c2fe46258c4a1a92136c603189e26a40be8199095602b41364fcf8b762db27e6c1430faa0b647b9c2fd05fe1f6a718c01b03362c225b6c60308fa2a7e29785de9353180c23e8ea6900f050c16c82f505ee1f6e638801b028640bc7758019015e0f0c24f87ea8fab41a400d81430eae064c584472b81ee057a376c34d149512964d486ed2065070600d85eb0a9a3a42088c42f084e02ba00dc8070222006c3ea8ac50b4e07041398e3112a90706088801b155e050c54087d5158a41a4360902f05ba00440b9872b094a050c16e81c105b20b7c2d387db05fe2db47e644a58222006c557895515021f5456285a7158626ac54f84a4900f044400d87d5100e2b12651c9a7194623927b0c1cf1ee62f4a31fc0cf0c7d1fa681a84e48613136c18441119ec2044447681cf0cca1fa2088c4cf0fd23d842d381109ec3255c44c8fcf0b4e3d827e7c7d512b13dae2d8810513be3eec2324f61899e3faa386c5a70e193a862d384cf022112963ea85eb0286427416c82dd0eae161c191817b092a1fbc0ad83dd094937f66fe8bd296db17241e186f90fd63a8c5b647e98faa006c56287d5159623bc4ac87e9039e09ec75047e98fd21f544ac8ab30faa23bc0e78acb02863dec750c9af04ea16cc1458aa48fd31f5455987d5146641a456584cf12b223bc3f481431d420b6416e86c1205e26bc16f82ff040605cc00881c1150e1cac7e683c3092e1fac24c8415083242a48158f6a9e5b196c3444ec18aa6304479685409d43073c7c782750b66429c3318655093210ec5ae4c339fe6108a560cec121492a560e582248fcb112c2268c328fab2a543ea8ac10fc91f563ea801b155d2b0600d87d5152a3f744d58ac312aa16cc54fc55304ea006c0a18ee915861f6454f909b087a163c2cc859d05b20b7416f82f702e62f0c2fe83c30e221fac37784150832134c2948ac0952b006c3ea8a95155d3a2e75086e0952b006c3ea8a2f11d22b0c0a18a9f152a09ec81f82dd05be154c2d882030bfa1c4438c865b0d1e089c18880751d152a563ea801b13562a5454f4aa385ca154c7e74a958036255413a843d0b72050c3ed8f6120ca2d74075846f020a))) (q (q (ReplayFast.packedGroup 6 0xb1a713c5ad0b8d13f62a384fc9b2f15542d7843892fb2704173897c8c5f059c05e862e84b7096c10e4d8188120df2630cfa31dc1240626080c7098922960e481cb12bd1e8e3d18572911b223448081c9114922360e681cb1119190e71381270236365a152c2a5024e36020c7c643031d0a9664b811d18c107e60fc81f5054a06ea863c407086943160a680f2a1870e6c1bb50c1812e02ac21a50bf8ac22e9415f41478306051a85ec1871f1542ee034806719dd1fbe01380250fdd42e670482931c6d42de30184c884af135429584f683e706e412b81f2a16b103c19f820e9f5f3ebc5ca4eb984aa2fe475c50b3868e125c24984f921630ce46d24f9181de3e42855c493092e104419c813720dd1fa62ba87e883bb011c0ee4f4583de075a1a3c5990926125c1a38da49817302c2ff46bb893a04cc7a286baa153154c6ab8c228fe715541b987f29ab7356c29f4ef18c0611f42ef4e9785b2162416d80710d5e152c778469f8a9609a232bc6570d3d360608d8d809c7b03dc68d4ddd851e0afa6dac1430b3a0b625e4cd991bba32e23f3ce3d0a0638da3f0c14305b11f76002879c859309dc16447d9870e39f23d1cbc90b8d1c7e08b81151915195602a80530a47166c2c682b083cf09dc32a41af80a6347201dc03b014e02942b3403b9f1a1f843f381e7000a1e8c29187dd0aaa015c029803b0fb214c46da871f1d2900ee00287a30a461f742aa8f1b172a0b7c8548e97035e00ea854c05500a60adc155452380ae015429785228fc3413c2a987e0a14f16fc294403b8b5e00ea84fc087162d1bd630386f497db152c5f650378a9240da715c5eb1c55395672a8fb8a13b099413180aea137011457d509986d2018466a50819dc61f92838c04506bd41a610882da97c709545f15065845a2e92830c2e320bd414e036807307d92bbe0378073092d00560378071013a027c5778014a0973cf400343798b4e0de2823c19b02bd40fe2df852486330c644d743cf879e001a81bc4d903a613da800c0dd02b93f6e0bb8f109f9b057c0ad80d91fe13e7613f8f109ed738140fd8cac9ed300a409f906e9ec305ec3ab4f4d840e08926f2c46d08ea280268fcd1f18fe37946254f4b9e9a15026f6c1c91bd93cbe2fc8de69e530b8c6f64d7780e635da786c18905b10c8e0a083229df717dc800815a9dcf12a424a4ec1808e13d2591c03716453ad60d9821a9d5f06047884b2580462c92718c3c902b6057c0378e2b01b23e7402280071aef0ce40144d25879e135c19c84fa9a3735dc6928c570236346a6bbcc8718e604846bb4c87822a045c643425984b20872716c53d041938ae01380230bd23c4479880ab194b405c0034ac19c5632941c38e2c86f316c45604245848a0de231fc25d03e90de6162863e827310541bc40e9827205640bc80e896eb16cc5ba4dfd85c60c3a6f6c30d174e3eca6e1c4430282370c6d284969b87124424983cb02823b526a7c13d0925228e4518d4e9b43163c82d4a9b8b7e2a742cf47db8fb62a6a684c2e312cd2f4e0e481fc973307247d94b6d85622d1e071859e953b09f413f80289537270c173898093f3383c6f681fb196d25a604383ea91bb0b8c4b448c388ea271a451cda1022e330a3f7c28506791f9602280f68fb70b9417189728fab19cc38944e98b7a13a23dac0db01ba167a383c2b90bc11ad62d38a9a8a13026c05581a289d309fc156444b9df6396a224c2e31729111e03e815a8647110c249430785c21c1a09bc2f513f100660048019003611a4303819b098a2e6c26484270956050c274815b0b120f8c3574019801211a409b8019064623941838479157d0c8e828832287bb10541db4323801204dc234801904f60c8c5a38469003209ec00d85a10c0616f481f908105be0bfc684842b1352313c0c68153095610441f483491e821b2c347830f116d0c8e09b830707b9006613d801b02860c8c77582dd205e0b6421380191fb50f7613d8b4704f61ed2191c14305ba40bc19182150fb50c1e004813704f63f341838ca31732073c3f24307826e09ec00d85eb1f9a16842de90810c0640fc17f9069085626a46278b6d02a2054c255841107d20d241a884450b3e132c27186c50d461b8c284904b208d0af623b846f14ad04de09b8479001109b623a846d118104de00481370fde133c13688bd113a22a417282750b661f2438884470ddd09b6234801b0bd609b418385f30be20af475a87d50b3a2d72183c26d0bd60c1c7e6859d0b122e0c1ea85f684db1fbc267826d12a50af600d814306461d5c2ce8b5d096e0af2191c01b0646064c261430788d2006c2608b9b153a1fbc0a1875704e60f740e7844b1bf904de09b8009060e2374224846b11950c1e4618d090036180c35a89a9189e16440c98499095602b418382d70406133c76088a29187006c3ea85910d6a342209bc009026e328c224c01b0d6a16447e688c312a104de00d860308d204dc2248273212a3cbc23588fb1ed22462224c1371f9a2e6423b8448973324ac2358940826f006c30185a108561ad44d48c4f0b22064c24c81371f9a054c25580ad08220c1c1f482d70692080c5cc84cf1d8223f25ccc1cf17a62e643654d0988ee11bc4604ca388ee11bc52a4a9d88de2a722eac5d5050d31c61c3812a8a8b080c2a24b838286125a560c5af15591fbe4da8a3f05ca) (ReplayFast.packedGroup 6 0x4342ef896108de00942988853213224c21a7c43d01fa02f424c8469217a11945c486a112c21c5c6aa434b817a061c7c5895d128e03b44b280bd030e10f407e85a1093216f4086859f08de3bb426584651f9e1acc49886c51719058e303816316c908165e785c683a303ac85740ed817a126428282df01da248c07fcd5f05c6244413d88230fc22542076ceff0e02185405e84991b221bec2b986f90d62194432d86c50ab2155c2d387690eda181c076882312a2127c250909d017a25444a385e9083a13242348499127a10f42328b5511361d9c3b5895d0032072c75e8a95122208041a5834f040a02ec07f40ed8336208a05ec0ed0c0625942d386071246171c38087050c2a1a3c2b9841d1fee03b430389230c0625942d383991d1e03b430389230c0625942d385c70e0a1a3c7fd891103a2240c13d82df05b21c0430a85730ca2413c2ac85570ece1dac05e862f0cea108c411813f02760184160907b08e707840ff439981da181c49186030c2625920e8c0ed0c0e248c301910912c903b607681d108d20e6425c89648733074423e8931128e11a4076847300c20e5e49e86e50d320e641cb8349069a0da44ae904912c111ce076857283a3074449190df1045074607681d08623155446241d1a12e13120e3c54b0d5d03fe08180ff0d0503b620e84c1127a251c411843d0b621074263818d08d21d9c3b5819b124611cc4b285a108fa24c420f8421200e226c7e5854712ba0d3400c891105c60c4488e86890d0e156436286a91d4613ac27184530bfe07440e384d101da126c3414fcb8b423f2a889c5e90bed401e2a58fcb9f9617da239d00708e53a268898e888ecb14ac3b2513b920210d42604e23839e388a89cc5530aaa2b4a6efcddf1b3a046c65e512f8a8e0f141aa83ec9f33103421b4e8b828602fa6abc5531aae3d02462ce8b0ad922ce0348f988e9f03140d1474da1d60d02300c74f0e9a19a434a86850c02227c44988cb1aa2231c459842d119122ce12b8bd10a8e42023a7c74d0cd21a14449874f225e073461188ca8e9f1d3433486950c02227c464842d11951d3644986012052227a300d135116603d415b874f0e9a23145b282df05f20bec45f811111961bd42a984990c0144de0a1902e8dcf1b9c3345135861609a2899c2af056209740dd51319b9a361408d8c9aa25f14ac29788c68ddf09e4377512d839e438e3628f0721c61392300cf1b0c01175613b85d4a25701147498360a2530d0476d4f6f9ede3d02893c6070d5d44962a990a4a247056c01e81589833010c01f815c8a83150460c82c69c530d041bd497791ba25da6a7c4a11a9d0efe2c0858b077d158e013821a86e715541b985629c0338a470081fb19d5410626a852d208144860308cbaa11f423c2b7511f82e6436288ec3110d1b1a342b7511b81de206a552c47915492f86039841117c12a962378aa4a23310ac1f751179b2a352408b8cb4a22b060c7884f9d84f63e72230c461222a344c0928c66a22b047c08c8c4a96cb181c5b24ce599ca33a42fc8cc2a22732041c88cd4a22316f4887caff055d44362a584348a2301542884d738c8635ca111c22307fa0a1a885c54909f5442617286138c263bfa83bc3490776427a770c2071dc125a65ae8b831e1a41da320c54b003518f62a589688c43166c2c682ac877b0fdc0ba869a826b03d468f413387b640e2000c3f7016e04cc320863d026a18841de800100f12f66060822f17b1441e1ed8c048a2306c42884f1d83e63c7411f41bb837607d27d0c0c91f4140ae13e902b20613e8612a8fa09c5b091c7165105870627a25dfc1bf04390cbe1f9832f07812d1e0708b468a230cf45df450b8a22142a6edc07d02bd2e9e1868ba720b932066408ccd071639ea640c383070e337a4becc81147125be4be82e505c625ba6b9cddb18fe047c6b9497b92f60b9c4df4d0d823e04940938d0c8ffb03bc3fe4d7b9af632ba881c0ef127544062418bf6977316845dc50ff8b420b0457a4df19be2384c0fd8cbaa1fb0b740c082d6a1f703bc41050f985c60b944b644a7894e3b9c0574d0985ca342282bc5b120ad43de1c58383199d07761b0802703b943d6008802706c14056022901498c331844ef4ee781420274039806f1dcd43ce03680710be608fa878c5910b36147a6a1c1171a8543be2d18c658a9215e2083c547020e0d5c8294adb80e201bc56d4bc197823192876c0a1013a12a25adc54716b543ae0138025050943a62a384f4a19f13548674c85847e32142b04147804a110424b814709213cce30484a90b7a3cca5d0c3ef07d60d241dd8ba0a0fb43a4109907ca1d300a40a2906e9bfb0f0c24f8490811708fc060808a8d4b0b8c3528dfca1cb168c87250e79fc61482613c5ad184d1c2e023870b06c1439611b81d8a1c715ec14350e18b46168429d50c782863dea1ebc3d70186431a86fc19b098943760778824a1b703bc4b150d98b7e0ad2166c277040e0b32856d0ad0f91435e0e68f08a1ab384c6cd82931c75262626985511311434e7eb8bd2a1a30b8418646618cc23d32867c1f30a51433615682b1030a2db408650cb84260b726facc95071a37d2332c1cd0cc943262a484f697c710645f14ed19da213aa786c1831e1931b6025804d00a231b2447c8af039a223a7d1cca50672001a756cf4708ea3ab2770c2e704f2)) (q (ReplayFast.packedGroup 6 0x140b04091800a0242057c005015d19c60028ea88053001401446558dae1b3a199cf4106920cca31bc1c7003116a60e28c228a4b00147d086f4893b001405590c11e9d10fe24287688803073426682751fb234821e4c67118410db62a587d086d7152c043823e866734ec84f80c91e150c6e6da8b8285631bb453341af8d1a0c4a080c213010e040419d8345162d04060028f6900520b4c80040a7800a1f0c5ae82131311014e7ed815e809305dc0a8819e807703145c0401781923f8a005cb470219001605380051f1a012415b8017001603dc0298c8d08de00ec024879d1f9e1dd2029c00b002e03dc02980a7000a3e3402482b7002e002c3ec85dd0ebe1f743b980f701de04140d740a7814e10fc01d40a780921f641b540a589a6320a029cf8d00a611841908d1a812b126464840559c96383c2818e5e809301243d4804900a9015e077833280ab11e47c684850e6201540cd803a80ab014c00b800b1c79012601d809500923e3402b83c900aa014c0808f8d002e002c2a4823b014a03dc82340a58e861cf4332872280af01247c686070792029404a85f70a92015a052c05500a616242c082b080af195405380a500ae015411c85671be2429c299404980921ca47c6819b057e3382094c231174904062bc85890b022eba04ac0a5012a09aa024cddd009103c6639829319850126052809500aa014c21f80f100921f340828d8518ce07ec6be8d9b04d608dc1d585a90f7103c600b800b09621e9a024c4691d3e0e047c680a5012a01540298049020a36146338d9b03f60eb41d58d7d0dea09ac11b85a90e65012638186370df61aa402b80530802012408080f11b260a4c18d4101820236640b48128809301247c640f19f1a014c00b800b06da35340788bc886373e347c4831b0a49100602b805500a636147048c9b1c22040408b836d88020db221fcf8d0016014c230801701e235ca1b7c47d1e050dae002879d1f1a025402b8053002e002c07b875f00760dac23080ef03360dbc67e40f1833603c21b6c49d0d7a3d7c4f4836d087e114a67fc5491d2133f66898d4708be3532670cce106d5149602b805500a61492678c5bb0bc51f6623e803a8a4b42e46cf4447832e111a192c0450649117622e8ce30fb23a3218fc59b0b22165c2ce8525063e43c222ec45d21ee336214dc1e10535334e1ab90e8817f039c05f4ccb89b206c427b4b8b80de2e2a663c36106be151c6fd4c879bca11ac5114c53891a314a640c06500d633c2629cf9d05ae3c42197c53d065d313e034806500d633fa22ac4551b2531062f4859f1313110c22080288b53152c88c417d899205f426042438b522622106c1ab048608323b3cd4319591a4e3b38693161d1dde0388776979f025c0558436971b3a7c7528e5a8a6f14dc72e4b89893e12525b6c06900ca33f254acfd7040125960c184111e26009480b4961839a17524aed1290a51255e2968dfa92a3313408f8d14823b04746204947861e3fa477f4901898a05e4480819f098920f642482e3107924f6693871f1af124c62cd9132924709dc488c1cd2125240e13b909291370b8c7d74823868e13ea3b6c2e71df9051e1e281468d33008c34c46838b321a0a3b5c5eb1c61006627080188013138400447698c0e437a3b3c3f522091d860bc8f828e3701b481640218826409a00ac02100291c5e3018c4e8de3019485d43a3874614ea353c27f16d91a862dd8c528d33003c6e1468388823682325c119190d00560068014857b11e415e462f84fa40c21bbc62b06ee0faa309c0431e0115662ac8c81071a0e241c28cca8ab315643098393071e334a309ce71072a331a2acce891ce513463b08e48896b151c215835707cd126e0e3801a88c716ec69e8f751bf6097c379441f87f608aa1cbc3b90de20eda1a5c52f1d9d02f605e8956822b301c16b410389aa3dd47bb851e81ff07bc0e140bd904603b44b2841f12c23f3c49885bb017a126407f841d0c0612b42ef852b022a240c030895d081616842b986e50dc2193c75182011dfa072c1738102822b107c4b080ed12ca16ec30180bd01fe12b42ef852b12ba102c20e8fcf12621684781892300c215cc37286eb0c9e1a3c1008ffb0396040e488889b0d5e032488640ff81da259420f89611f9e24c408190b708d2251c03080ff072e15ca07fc0ed12ca251c2d8841f12c23f3c4988061069602f424c81150d421c5c2ff82df01fe248c5b284210bba240c1b3c10518ed03fe16f80fe822b03b44b2841f12c23f3c498893d128e16c421e84690c06168405e849908c611941b38383020a240c08a85fb0bfe153c16f8d3d12ba108449182e312221abc2a5801888430adc5b2411581da25944a38105120610f4234841f12c2040c38887190d8a1aa4347845301d6045459e889b06263af4491876512b9107e08180ed12ca02f424c8d550e261a9c20f841d216e11a423e89470e3624c220fc0bd073312646cb4103833602f425884b50ece251c1a5849b126201842388ef519be040c1348ff5049e094420f8421043e090465583991941126e0768965017a12647e789610847155478d8d54873306ac459434f84f230821a5c0bd030e208c086802501c2037c06b834f01c60d2a1a7c5e90c9605647a180068697251c2d880bd030e251c1a5834f1f1603b44b280bd030e251c30185bd1712) (ReplayFast.packedGroup 6 0xea42644cc39cca375c6614e898e7a0faa732ce65197e0e347344dd787260e146604dd59d12014a63fcc7f1bae3752744c08d012e3c423efca830ab62a12283c4cd0a0e1f7c27249778aa63a2246ec97705ce23744dd4e8f869a2a32736c6030bc5375e1c38dd69987330c1c38e6c9d13155456343118b5e0c425ffd13917fd3a0683584929cc30c9c0ad4d1d9a3a31da3b3c7671b1d38f62f485ef000e3e8c7304dad8a76055268ece3d06c1102e26484c50192102c21a4d119b5a07ec688493d927a048408d8d1c98ef31dc7408393071e338a740cccf072a39f2739c02506c1369e6f08ccf0236369a0c0c1890301061626a818498ef3a0474c839119cd1c7e38f8c768f7f2bfc15547638ec61efa738c36d0a7533c63028cf09a2f383c08f8d849603345c5804c9f993e0e1464e47bf9c961efc65b4df7992e37e41c58df69cdf0d740f141dd89e6077270ece1d194139861f7832a9c7b0cdc0694e1d9c360e1c70e434186823b548944e3184c23e6a6e8ccab19d214f466e4cc9994e334429e8cc89aeb102c2624b0b81922c2a462c61f0c1a0e0c30844d18aa623120f1c4d103c635d465a47638ec632d41c48cb08ec70e343b14d9f886615625eac45f1ca12c065808e42977b14ac76741e383c60e0c6574b89815a3e02580ccb7070e392a4d3c3291e6a094c580447588da11d4520497f82862e0c5c487dd0d1a448a4b8c6c50dae3d0483984a486132ef418487a8914f0dac1278bbe8a8b133c5ea85451845022604483e889fb151c6e884fc906716b4614452788f20704718897f1066229c29380bc9067070405e81c11c6220cc6cf8970906707047188833038238c42e586fb1e0e02f407789ad134e265c1448143010e09cc3ab819302b538c60e085ad0b8a1bec7838daf017937ee0e68f7c8a4f172c382868f0e02194418981c90402048429344b9883a12e26eec4f31a75372659e8dc380760daa6dace9d047d368669d873d0c7922460e681cb1121367e0778b8e9b370d342294c7198e2119a6ccc0ef102915160e283490a8931c66388452893b02a424e40e9a04a3e2c07080e8814f3adc05347239a261c8a6cbc6071de51a6601286989a27135c6894c8180ce32020d2c5ef034a08fa577c2b722211dce57787728e0f180c38346bb82de1aea231c52b08c500060b780009b27062479947b9a0da1ee2052c5b5014915161b58545213d36460098085008a3b226bcce6f198a0e1c7354c3d85c630f26bbc8e11562081c4f24d158336345482340bf8bde167c3da80be81b7050c7c98b090046036c8174d718faa1f22138c23704e1070e10981c29acf14f4459431f8b120c7a044c013011100262e180089abf0afc5b24d4d8b4e17f26a1c12f00ea056a1f0c3e10ed615e2693c19b003534865c584c29a2b03640ad4d1386aa43a2157c0e3055d010e01f804302bd33f626a8f75066e416a2a1c207059a3d442a146218fba12421d7c357085612d476f83ae874f17a461b439b97a20e6c1d3862081bb03743f246219bf617cc5e884c919fa131a1cdcdfb0be62f4426484c50736040a0c2c58d0b36164c2cc85a32266035c08680a9030a1882684c25103e90d0e128834299fb1d740814ce1962a3e62310c4d903ea188250dc46d143507e612881f899231c14646c68f1ff5320e007808c98f706441944c4384f60bcc7bd8ba51ace447a5f1c2fd05fe02ba5c6c4a90306125a4dbcd95023632d23ffc40922511e8e24f84911bfa1bd41e38f5a889b2bfc15a40ed85be0cd2004c0ed0ad226dc22687ff0036002423487a28fff205481e87fe8f47066c30385a7099210743d140ed81da0cce77f87010d562162076ceff0df61b142b480ed14860ccc53040eda0a2199407645699dfe1c0430a856914c926de5c689b717c624547508a0898431b146a84be39dfe1be475182e50b5a1f2433280bc971b26dc5028a5108da2e342a98a64936f169c102855313191bbe043815a80af11e402b444d889a274c4c78be314cd11366108c7b190626dc13c86ef08da169c2268c4312511bbe17385a716ae1c3437d84990cee3ea4097849308761bbc26790d7017926de6108c8304f2169c4db844d188624aa641cc7b1842435c47c4c7b984224bc620c0ef1fa930864b389070b6609d40778c4297c70b9c2d98a5714d610f43e484cf0dde1c424dbc98713920b9c2d685c50df23a8c3e48a5a82c7066c39d81630ed1086e68489751a120b9c4db41bf837e086a5f0cd6705692f0e361868121492e2e04d80ab033d2e060208ba8854b0a945a98dc9023e35c25adc1c9039624ba5a9c2a518f52d26589832880a7014c0ae4b479e22056a581cc2f153703ac54d4a9d9cc215ba54dcfbd1679257687591288f9b16642ce895c8303027405480ab030205ec24e87cd07c6056a3bbc08907d10016002877693d300145c54989800a31023eec0051311184e002861282c700140b147d9800a2f823e6c0051e9d0c2600283088f8700147d047b9800a41f23d4c00515351e9e0028b52894f0014253479d800a42fa3bac00521391dce00290aa8ebf00145f14743800a3da239ec0051aed04de0028136822300140884733800a2a72212c00508491cc600290668e5300148374723800a2d6a381c0051dc91bb60028f3e8ac300142b046cf800a2f0a35ec00516051a360028b4882c3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84c07f4ecf85be001a75ec0d503153ade2a580871df53ac62a48db49d5340dc01481d50e453a962a98a4889b3152426c81d309f53a762f4836c9d17126421c42af855e167a72ecc291a7538962de86030bc1150e85a8d811e2e0f9a0b2cb570df61b5c33b81650aa612642a14dff84f6443c16c4dfb9c562c226f5c5471df51f3630287cd0651375e1aa835b0e6537560e681cb112512a653b894b1562152c04381cd09522e826adcd5720ee356a6e5c55304e1360e0e680bc9aeb072c0e6889898f707340e588968a47143c29147cd8f9a31ea6a7c6d102bd350e334866307f63e141158d43059134960058eed02192bbe13d82f315de3dea63dc4e920f50bee17d8c7a9a1316642ce90cc9913154c7b785fc86ef18ac1bb83ec990f154c05e4c8380de01b40ad456d8aa615b261ecf070cee188261cc083187130a60438b3d1187230c0ad4a1b810e3f324f0c529074a14821f0c5530f9213446eb871087bf0f7c1f049d99db61c2420a86f4927b057c461c0d90fc91efe74987e51d911e8e59c87c3163218f23b5c3ab075a34ea39cc0d716111aee0138c888c433ee40e882c88a5b08f47e6449d83061272292cc2919063c42282c1d904b50216042836089cf084405744dd9e0e37ea254c41d215103fe26e80fe885317b42f484a3099210ac842800708523e5a23ac0930ee906062f98180820301c4080446d8e761492226c381190d106e3a1823b0af1096e74f86650116096a1cdc73b0f4624f217fc2ff06b3199474f42ff8116218213ecf0d0951096e8288a8a8443101435d4205991e0e1c6f540cb9502199449c40bf83f62c32045c27d01961354102910b0a92255c05f82210b462e442df8db50082096c1af808b066e01f4137805b03e214a217cc46d118509f606584d5040a442c2a48957044216fc05f85a30bd609ec57d909b008208fc01d85eb0b7e09ec57d84790082057c3df4205817e09a20e0c73d0c41032e05f81c10b86032c3048ea88383032c0e080bf003608144bb830314360b8c4f04205950a284461e89d48387407481184c4830b09ec22682d8819711e405f8205038202fc11085a30b8600541cd85490d5e032c88584d9058234240c28505097a27e2065c1c1044209ec05f801505f20e6c13e85491a4a168c35780d50196008c27382ff05fa19c40e184bd096e106c1cf8ce71cba37fc15081fb1c49070e0e0822104f602fc00a82f90736032c09f82dd045e056a065c54904f60d6438187a70196070a1cdc27b07361a6489b801101ee3a2a17cc475017e170c24282f884fb050c1a382dd2216084c13e83250fb914160ac815f027e02043d3439b8b961be475186fb0dae29ec5d88a7c86a735d426442f98a720b0472e41ef815a3be20e0cd4f209d02fe11081c11b960be426a8e9d0a5a41044ab85bf21920e6c00d81ef03be03fc39c83530b461ccc05f870283df17bc1a985bf09aa168c39c87a90e66037405f90191baa1c0c6c181ef05690e6e2df852d03360e6a17ccdcb05f214140e083151d6215242d181630af2164c752450585f2152475885a30af23a3c46942f98ed63ac411082fb05f20b7c6e581c10e7619c437a84990a091dae6e581c104423ac47b88f7f0b862d943b584790b4e171438086150ade3a7c02b89d88ed71e743b584310de93ac68288a849d530e9c53b49318b32164c4984ea5a2160eac86441c18b860af40e04c8399061d0a750c00718cb0c54178476b9ef604ec86384aa8383170c3df8c650a923ac477181c10a92168c0cd85791d1e1dac09980071e622c22632c1c10b861efc5858607033612142644c2983363c8a0e0c1c115091efe0e0886482e709ec1798ba502e61efa3e6c179055509f624b90b10925096e2df8b9106be0cec19b8f5516ce096c29440ff84fa03fa105c5bf02e6086410581bf015a1f325a3c5a309ee164c2fb48d39a4a001a3b9c2f304b11d0e0cd8d15168d16b677187e502bd0ea61d583a884430884828899689cf0d641a987428443168c46985490442149c69284e70af229da273c0071f0e0bc2110ce9f18ca234c1d38c290a4e170c11083270b5a171c37d867709ce03ac0ac812f1f522752110c54904ca0e9c879814304423ac45c883250fba1dca614c5e90a92168c2bc852691a73a7c2d68c2920a2234a110c6991dce050c1a3910b06b20d4c38180a70f721cc4109818905ea088274fd05101793196414885f0b5a171c37d8f07102e09d429385a310ba41742f48c6510013a762968bd0883f107c3344c6f8b5a31bc8214c0791ba086c1b4896e83db092c03d40cb980e07b4065441b8986106c3464be197c20b6269bc769075a1bd2102c5cb0e02185474e85a70e0a1a3c1028ffb20a234da74ec9d90add3a6660390749d1f181c8894e65a0c60c5416b4de79ed6379a6e5d05110c9028e2a380a29b07002c57f902301560f2c24a448f95e6123c31e4bc3884a0fba322c7a713110836322820c876f120c1db42719786308a01fc03f04e1195679086550859326633884c8933f10f443445b59932267c2da89b2993316dc2dc8aac87bb372c6c1811b1931028e05184fa872f0f741cb42b19d1e0ac2051c33d01451efe3df82d88adb15b46ebc41d12e1278623689e092f743e44bd46bb81a21aea10bc0a9042e43f26a7c55510c524f66a780ae8e3f24f438f8c5a8753) (ReplayFast.packedGroup 6 0x21c3b88b3d0dde0364043854918521efc26c81431d611dc62a485a315ee16542c585930b2e0694715885100461f940ae45b58b6a19e6039809301421cec1bc45b59a263aa42da8b3d01b21bba2dac5a30a92055457b43798c7a427c1ab843681e722241bc80f3157914ce109801881e70b7c29989fb01e628f419a82e513650de60798a3d061a1a1c7518ad306f21f222bfc68f153514ce4b180f3147a0b8c1868f290d1219dc3b88203038a2224548836b11ea081c569441f85c60b260438ffb0d123c1c33b8fb91b660b22079c88901e615fc6af8ac881e7107c4fd85eb01e614cc56785a30a9215e45644425884a18f2299c57f136616cc16f896315a61f246108710883f03cc20f85490b462af47478ac8883f2b3c2bf8ad312c6107c2da84cf03ce1b0c6a8441f887a2ab2166d0430392107a079c88912c62b2447a8a91059a198c7c28ac90c0e23d4569853301e627ea166c2cd159e15fc7c789b28aff258c2bf8607159115fe86d867913f63ee43368277157a17a45568379087a15fc5488b55159e133c56946799112431c55e42cd92c6181c569905513f609dc07986791dde4172079c277040e0b34163812f05be03ca299d05500322b3a079c19b02b203ac0ad80c100ea448c303853311ea02340798acf039e107c14640f3a0aa2d544fd80f3182a0b1408545338336056c3038087046e08ec2998c37074e2d1c0038539210e34da299cacf0a663bcc0e68bc50af123061e9835c914b398c5ea8d9c90a3168c27d85ef0b3d1f1e6c18f471ba919fe28080430a5a37ec0ed452d8a5a0762318cd0f06b243721cbc47d0e2e10ac1cb453794c611fc29b45e58f861064263457183b20acc5e2444b8086075a1ecce9302bd0ace15988a5039a2272159c8a511e5044e17885e90bd6044c22583d9002617a42c9858b004a009c08786311dbe1cf43168529118a18341c281550566189a225c0270c910f6601386490bd217ac1ec81139c622ce458a800704aa044a1ecc5930b16062c1ec8529067e043a216c1890d9d09c610882130b8204446d041bd837a3ee208ac5e50229097e2dd8eec8487135429585bb20b61bcc056825f1db634f20bac175125107460f490d3208505d64288df7089623040ba8a55003615c20bac2431402066c460860502ea294c2aa827114a2295426981d1138e415452041d184ee10b40e88c1a8897090c5008df70c0a09c452883a7149910b61038f4b1f71090e0ba8a530aaa090c2258985085a271c13d8a5502ea352c529455b84f63a640c242438ab610b44e385eb04e229440e488c10a9229540ba8a530486295c7488a4e8ab710b44e3817520ae080c82f82df05ca2e8c4c2442d82ea415c1718df50bfa323438c427184e21f1c4e3427182ea294c2668a550ab6073427282710d861b2c101867f0d1e194c336842d130a2e9450087a1851a07ce1008121062505d60ba89c703e628046fb86050b421e840e38a4082eb24a40ba8a510f8f073413b909314a907ce0ba8a5103e6271c49484dd839a3ca20f9c7c7130a05d452881f30a9e24a472d84dd0e211f1e3e382df03e6153c84747c784f605d452881f30a9e0b5c52a8203153a44923d0c8c1125205d452881f30a9e1e7e8968ff282eb05d42958a570f8e07cc3cdc54f0add15c61fe89c682eb05d42df84d50b461e842b888c10a92432481b84f503aa29046eb8989149919762df85a30bd609ec57d457182ea087c52082ed8b7e135468990e906b6416c7a28cc682eb07cc2a7879f0f36261432e88c11252072482186690cc60fec30a8ea3045616cc2fe85fb0ae20bb40ba83f7016e3aea32ec9850cba14ac52b8e270df63c1c58181c51efa24a2581c9850cba14ac52b8e270e0a1a3c37d8f070a9207cc045892910a22c0c0438a0104c63f4458c83ea8cbb15244c284d503e6432427a9037038a24a46138a570b762fbc67e4297839a089432e8eef0d4641742bd86d483e73a145008a55125207cc2a990510ade295c37187650d8a354452841f394aa24a40f9855320a215bc52b86e30b761b146a88a5109aa3f220f9c985125207840f9827514aa154c82882970ade295c16f82e70dc61b944e386c51e0e193c16b8d51208607f42cd8a511182071473542978b6635c414b4e8594aa414452b85bb0b42154c494830b0ade1b8c37086eb0d8a3a8c3478d511cb63fec5288985138e34f42f5827b17f244a21fec1c91e9a0ff45cc4ad7900e2b5a6fbca571dfe1c0430a856f1beb154c52a4c939bee37d41ca8389192539ce0ea81d3005122ee15c85bd05810f267c883c89123224448f81c9117539ae29590c89a37006c10c4d0d80da01cc1f54c5f9d0a39ac2fc8e869893006c75a4c459e1a12aa4aec547189118963038b5487e7257476d429587e6189414a464b845a07621f9c3f30d91047668d8d0d023a192c0918c5e823b343408e8c449b1b08e41344d419a8232ac08b8d8c9a4309a457980c91ce52fe60568bf898d33d5c7ad49518f820df46c08d209147228c4a88125023231a277cc74f01523fd2739c0ad221939b67b082d89bd3003c7394d0784a60b5a10bc5091ab9052610b8149205d34162de8e6c9877341c61d83871a09101620284031c9908161028de89a13163c6844ef58aaa43ea779c53302a93bb629585e09dcb2bfc80e815a9dc711a40b18aa49dab)) (q (ReplayFast.packedGroup 6 0x28c20f9c0c904f61824759896903db414455841c1818e04040dc81c10cca24320e0cc911dfd06e606480d9145e2b140dc81ed13de07044aa41ed819203645578143066a1bbc16f818d128d070606484790b962e3c2bf87048373032406c8527158906de5438ab30192050c5c283350dde03ac16f818d061e1a2478381cd051906d64f9895905c20b22080c0c711de032400d88ad11720b8c181855311d90336388818d1879031e06388b911320324468801b115a03340e28d7511d2151c12b889b11d50336064801b1e5222b2063c1b90bd2168406480cd01b23b9c0638143170a070437785bd04f6370c16e86bb0a0230640808612818f06e406480cd1dce152c06c81f30d7614040da8029183230e4021813d018e068a0dac0c9019a036477381f30d7607140f685e90b4206dc0d881b517f23ff480181150d4225dc10485bd1a4a0ad2104c9ab209a26b20f9c0870a9607ca0f6c0c9019a3b9c043854b051e07040f681f39b921e0c6da41ed81923b9c14781c1038a07b44bd854b01b207cc5178a310b660f820f9c307017a3fac4aa41ed921a40244df41c181b2050c3778dc31cda1aec60c87308207428449c40cd819207cc5408549020626540e081ad150607a406682df03da0c6c54283bb0ca90706081899503e62a0416a85e9019230dc77385a1045a0824381823f00260cec19e8339038217342dd85cf1b26125c5da81f721a9082610480c8845b040c4ca80c9045a08261918499041108b608181f315020b540648ee70e0608b411fc35f20e202045be8270845b16442ce85e90b420ce45c187ee820707cc54082d501923b9c2d085bd045a275411f859b04fe09c415d810312710aee2f48c370a9206b427a87df01aa14c42ec85d7148610cc72c8e47071e397a081cee705aa00a42f48c3703821c0c19b8499148610cc15d81c509e63ecc3318ea31aaa040c54142bb8a9213dc2ec85d70ec509c604081d51d6108fe2d085bd045a0b541388141057608fc32242d589b240dc2988b908577074c0ea864484e316f42d0827103a630641a3898884e316842de822d0a9217a4138882315f614c481b87dd216509c6008823f81023ac2116c14304f60b7434c8347042619140ea8325221507ce0f98939142203240e6822d09ba275419a82df215a2a12116c1cd0fd107ce4ca81f3127108267d88a1083e707348048a1083db0b9c17289be8373032453b88e1144a036455781b903da0b7c17289a104f60b5c5588203224a1b643518d51129507b655886ab208906e651288e1019229dc4f282e301b22abc043854b1562154c0a28203047e07148264145899e30742bb8540822b09543d1410781060d6c1f640c9828a032443c810710f90326064885f0a8e045443f886f0bd21f420a2c55310f9032606481450a4e21fa0a2c849019220bc40e82e510be151c8048faf038a095c43d40c9819221fc08ad05110f90326064887910fa154c083d04d039a2072064c86f0bd2217c2a387d11092041c08a8d1302de21ec7d782df107a207413d82d901920514754880482df151c2de85a10bd206b46b584d506b6375c2cf898919961a0a08ac5a110de17a442f85470bee1f4442485bd0a56175c2ec887b1f5e0b7c41e827b022a1b6a099c28d0d1e194c0f940e583920392064c1c90192039637186e50dd63c1c327868f0f41032681d887c811f16ec24240378b76177a01ac155006e08b42f5803716ce03642f485970b26162c2ca821f10a20d5486285830c16013c117851d021e00d41e98dab0d72187c0c5816f03d900de2c98bed0bd203642a48037047e023c099810e806f17a42c9858b01b215242799053006e039458b83ef1fa23b7c20380c9031618440578017218a042c129860b0a5200c428182c51ec9039606c8f6c806f03647b680a909e603642a48b1707de3f441dd818b0a3a18b430690c5021601442018037048e08242b58ebf05e103662d180870b6a0de459e86ef01b203940e38eab074e37ac75780a901562bcc71e40e586f22cf437780d901ca3fc41b540e5837217b41bc8b3d0dde036403780870b4609c47398355225e427c7ab82d51b460392138c379167a1bbc06c806f0b6a09c42e087a722160d5401482130e6d09c612783790dde06e42f685b50b46050c2478bbe837317b41bc8b3d0dde036403785b50b46163c2c68bed0cf209c4391910b0b9a0d5c1aa8029042606e429c87a91656149c3ed82bb1bcd024631e809109211cde7fe8f1084e319e41bc8b3d0dde036403780871ce60d54897909f04e2368c788427186f22cf437780d900de39cc68985cd010e44bc33c85b5027609c430446798b1a2fb42c88379167a1bbc06c806f0b6a021c1b581d31ce63ff46d0912f15e6341c7884379810e15242d183790cf2009c0128013225e368425f85eb0ee119e61bc85490b4619e421384bf1e7a329233cc0870a920fac1bc87371a1a19e42da8bf88cf306640c985490b462c7488984b70646029c7398c8486f316d42848379010e168c33c860909363aac1d390170b8200943b8c0f700a519e62da850906f22224689867886f318f406383788cf3041c3b885b50a1219e44ed48898b6a14c46ae8ddd1b851dc62da8e731b8519e62da8509029e0c8a2dac6790b6a1dc4279909f1a76101c44481910ee9222650d87708f7f17ac6d18f128ee3) (ReplayFast.packedGroup 6 0x34d45718045000a2d9407d400582663734193816d1b0a2f2c080806f1c0e326c08b8d3515c638140b8804d19ee02dc5e681a102a217dc6db80d1000a38441fb8afd1c06093c1188d1a800b02dc03281010eba38241fa8afd1c06001470a824d202205aa0b6c06f1c0e04cc6e68bcb179a407469a8c9b024a05b47078e13090a05e40868025001e3e2c2e886a709da0d820b6c1331b9a407469a806f1c0e049470783ab1c25037e7078d17024a407469a406f99ee0d2420e81331b9a037c571806e81bf04cc6e681611936037c10f8b0f0c4619d436440df826637345718e0502c2326c02580b700ca0404591861b0d2209ac7b88241049e095434d83bd1c0638540b8816d1c220cbc6c28db71c16037c6298bb480df3814037807100e641b46db8e0307d20b143bf416187f20fdc70a875f1c2104ce64d818d024234d4898813301ea035c0c686fc8267063457f913081c3038480f411598662c8a080c101018a3732080cc9b031a025c080410389e61c2a080d13102421b4469a40cb96a22d3c2fb40c9899e021c5d0841d1ab50246072856e80870324021821f0036024406589bf0202154c2b780e51219032e0818133022a032a081c04302060b8c0a0cded0179040e02182070aa60b8c081857720bd04ce0488a30820f072479440cb81222472063c1c90df61c1478381328123024402180c70b86087c064801b0382275437d8f07173224e2048c091018e0324021821f00363bfc37d8f0702823a7a048c0c71dfe1c0430a81b70122032c0b080c90bd235ac08383c30086087c26a85a30b7e18ac3cd902b0a52075c22581f11832065c4f441078086087c0648f1509aa35ac2a385a30b7e3b9c2f481070e66075c3d481b10d0607741f38ce10ffe40aa0dbc0c9012217a406584d51ad6151c2d181610b7e3b9c021821f003613ec1ad8dd702cb262410580fe82c3031c1ac81df02ca05844d54165818e032c06480910086087c00d85c31ad607b40db896d11fe0c640b241b78086031c41981b683db077c0638101184a26b20efc0c706b2032c02181df1ad6154c05e89ad1b1631ba0efc553158506de0648043043e006c48682e704f202f40dac207020505860648043043e006c4f782e7018e35343888ac30cee3b820a0c0430cca2e644f740cb92ee413c063c0c712b2031c49c80910bd21f442a380cb018e010c05e805712a9032e06380c90086087c00d890c818f02442f480c90086087c06385a3019605043028515003627520a0c043043e032400d89f28197031c0658acb022b0ff402140cb812217a42d180430c0a14541fe8a84818f031c06541038aa60b1c2a0867d0aea06da065c0c91586010c10f801b07fa27ba063c043039e087c06480c7003627cc4818aca818f0324021821f0036031c06581030086073c850866112d9040e02181cf020226b456385bb208619a42ea86850ca218541a4834d09ca07f42b7857314c2132c0f0854f083a14bc4f083b88197010c0e782b7225a032c3348685184613ac1a68ac706962982080c0c90086087c00d89f081970324021821f00363ecc30c89f0818f010c0e787f2812302444a58043043e03240e480cb018e2aca065c043043e032c06487d1003631246bb810a8197252c02181c90192087c0f68ab30fa2006c6bb8bb70ac6077c10c80ad1949031e784801b13c9024653b80430192151c3208ab1155e279402bc1cb0cc1010e08080431566031c06480cb00ae16d40b040438192040c06390c70196015c77380430b0e17c408a80870a96099413183210dde3f3409e80910786321208ac2fb04c61dd41e180911d01010e77380c90206031c86385e90196015c043854b0b6a444c08a85990b3616344538ed304c6398457b80910282010c18484de822b032406380570196152c04381030bd207ac77381150b6a04040da80ad01560f0c212853706ee16fc3f541b58192031c02b80cb1dce152c0da86ef027a1dd20dac5e915ed040e08180c70192032c02b85b502022acc0b0c359155d040e08081b506b226bc2d98acb02c227cc1738103025e3ea433e81b78e321f220b0c0c90286040e77380c90196015c06386ef088e040c13187d902c218f20dac0c70192032c02b85b502022b144d585a708f2171437d86f90cee3a8c0da89ef02861bbc06480570286031c0cb810309323bf416f82db063608443ec4103818e17a406580570a96040a0dac5e90a960b9c38684991f5204bc37781038926161c57b40579132032408088ef0b4e006c02b88ac8203040406580c70c0a168406488e10bd21454474849b115a23b444c82771aea424a080c0c90196031c74e85b509522aba065c0c711a204044ca8a770bd2032c3028c371502040c542410194ee17a40658605186e2a045428aef13aa248c49c40cb950e070437d8f070202032c4ea410194ee03248638359132a2a0404581c5184e24e2063c0c9018e04045438a77036a070437c8ea3036e0cd416f8a850b4e1f220dbc10113aa031c08081c1036e1bea0e0ceff150d06e60ae8203168506de7838a87019724e47d981c50116032a0dac101018e149c5434101818e04040dc81b706b2032451989af036a26bc5198ab30192050c5c289590dde03ac0c68666836f031c08081b9038228cc0f989f3036e25620f9ca330192107c4ac41c1818e04040f981c120a2))) (q (q (ReplayFast.packedGroup 6 0x177c2c58eab01a610cc1e0c19b0815034e0698f1718ed0ee60cd804286f33a4c46183b483af41b439341638aaa16bc0eb804281c3058c0708378872f14047f8437783920efa0b1c0e107720ddc2aa839702c60efe373828c82c73c0c070816311190ef60e687f282c718142f1858b1e060db4021816310510ee630285e30b163c0c02181630c4a20a21cfc58b186d03860708376873b387464f8393071a385a1bbc04302c618147618cf106ee14c4436885701aa221c2358c2a86ef058c1bb86050bc616946788f03073a218c1df883110da221c4048450873b33c4440437799e20ddc4104397872e33c41bb90fa81c33c0c678855d01c10e5e6788f030aba038407783799e06203c1bbc16300850dc60898ca486d7072446c417384f639940b9436182a203d21afcc2301790d5e2dd8a9e869f1b1430c434b8a961f4474e859302aa160c29a86bb068e0d2c0038ca51dbe02b420986f31e090d2e7188b891e3e1a821a3c2b705e10d0e33280088663034419842bb89aa0aea19fc2e70c2d0ce62988338867b1634669433b8bd21efa19ccfcf072d0c6e2c6831a866313547354327867e103c80b86cc8147168c05141c381ae070a18fd05317850c6e2c2893086330a7474c430f812e11d2184c52b17a10c1e2f5863716aa0022181c5e902260f3a068c52b0486344c0688f14858f260c004882701b2227c0e48547058e25d479489670bd6149c4c782d59d22010a163c0d9113e07242a385a3058e263c7848043224e259a163c60501b2415444f896707fa2632004c2d5140a24bc004898b0ad2299c57789cd04ee0b1a17ac34f02e90026004892f04ea01161e4817480130bd424c828f0012299c16a8a050f4a0b7c17385f9139a215452f8b65008a1da437a83431ee207642ee87c31c010bd642a8a5f05aa28140cd828f125e0bd416f82e7139a011446382cd00ea296417cc14302b501162f582d5140a002453386050b42066c5b2852d224e071c11d823114ca102c82382d70a2e154c2ee8e930c9201144ec831e85eb297c16a8a05033624bc77e87111e0e30f44e690291f26296216ac2d513162a8c53242d585aa215417a80430c06168413d85eb14b2291419a8eab1ee50b5617a82d514cd0bd64e68a6505c3033c0ba42d58b4e171c37c8ea304f6215416a82df0f92299216ac7e114b10b1e4978f910c322992162cf711f150aee2dd852b19fa13e214ac2e7036909c683c818484d7344c754425997f22b9a11fca951f6508b60e48a9520b908666a485dd1ac1082e0308115839a0804871864c816f02dc08a420981de22720f9cb7f08a507b652489c5117e0ff449341df81de204a0eecde31bc20e1c64541d79b2e1da420e8e8a8383126421141b98bd63a4400d40378a5600da0dbc47d008506c67e7804283432ebc15f419f9d8213da0caccf519f207ec61f417784f62f820b8cde505c60be20b6c4d709f505ae7978dee8193154c2a580c881d33f4c84580e8805b056c89180c30059058610882f505b504ce2a385e90b46036400d85790a4e040613d8f73066903ee2178f0e81c307a400040df810e06e41b540d18a9206b412b8463008e3e52067c2e30aa616c482f407985ca417a037c39f1e2d01460e58894809b35f4647811b1b8901263d48f58808b035470040418be62d2201ec09904aa439a019c2d304b100b61f1910d172500165c684a2800304cc6e68c9b01be000470680330266373408080011c1a12ec0028bcf034100160998dcd0002383425d800519ee326c01680b302022f3401e8217086e10cc05683f10812101c2068e091c1601e4198861b0d220f047098ed91a3616d4738403d80023834019c3ad1c25001664d80011c1a00cc1f181331b9a00140ab8d3517962f3408b81251b0a383c57b8760806700cc0008e0d086604cc6e6800502ae34d464d81251c1e000470683ad007e37c2019c1331b9a00140ab8d350002383425d8e0f024a326a002c0011c1a04cc6e68101193600140d084bb1c1e345c092803d1a69001664d81331b9a05e40208d848003040400281331b9a00cc000819e806704cc0228dcc800301240028001026637340ca8c9b00663c947f38d35001e045c0868d8480672f345e581010266373400080050092065411d8032809304cc6e68101000a0684022c1791b0a000464d8041822e0122002c0010266373408081571a6a326c08b81251b0a383c0bc800503462c147c587cd0905001600081331b9a055c69a8c9b024a383c5e58bcd097a17dc0028e0700820f945d44005800204cc6e681571a6a326c0928e0f097a01145e681331b9a00045e585f7193602ec0ab8d3502a636dc06780051c120fd40288add1c062bf45718e04807b00f47624005800204cc6e6800500930dc469a40059936001470381251c1e01241d28e12809318ac022c2951c15001600081331b9a2f2c5e683711a6a045c0928d851c1e05e4070839d1f16342478b8ed71c25000667b81331b9a00040bb8db702da361464d81171a6a03440bd8e05013a058402680b701ea064457e803b1c0500060b680011a2e326a000c06f1c0e05b46c2804d19ee02dc0998dcd02022f2c5e68c9b022e34d40228ae31c0a00143a78049096212f46db85f71c2203441fb800115fa382c7018339049e08c43948218800b04cc6e6806f1c0e05b46c28c9b022e) (ReplayFast.packedGroup 6 0x36ec03480671b72088c23e8dc108b21eba111c06700d20f5c6df83830f310876301817d0b423aac114815304460872114c603098a131c23e83d6828b1684301817d1d5633fc032806904521bc46278f3916da0a940a1848d1a062bfc676845f0f221f143c087cb05c6154c0a242a5989e3ce45b6860300ca01a48439039210a33ec68084c1070611f43cc422982fa08c47484223a10a3d6c220849283cb180c0be81e4843b13040f2c47d067105f6035806500d217ac2f4836502fa2c7c19d8b2882fb0d9471585e90bd6021c7d5817d0066087400380ad065505f61b28f2700d601a45af8be50d8e25945f440db8c0601ac032806901b60d947d68b1f17ca3eac7668965098d036e08586030d7e036c077817d0e961df45aa806500d203bc695817d0f09036e30185a100ca01a406d818d04462d5431b879303ca1d52111c06500d21e3c3a881e5844e3cb418940db858608a45aa863701b5042e021860704461684016847d058a0c5c085874701de05f43a587510c6e0a92085c06b00d20ce42f585e906ca042c0f2833b9d360cea19cc5a119fe3aac03580690f321ecc5ce87b6862f010c111814d058a1c841b68734829b05341b242c58d7e087c032806901de34ac077817d054a1cb439f87350bd61892152c19b054a0b143c280db81b61f3a162c19b0c0e2d5411442a580d20d947d6810a84531df406d87b084471d143fc876f04460b7c035806904521fc459a86dd0cfa1eb43c582f30ef616cc60f42298452010c30383a70fad08a63ad87f90ede019403481c9054a196411442a580d601a43408b6884471dbc0218069054a1e2c2f5822321de1fc40e68dcb0ff1088e152878b00ca01a43ad81c9044609cc3f087d6854b1eb433d869703d301a40358b690ff1075e3d6876e833b1204016417d96d61eb20b1c46f129103e601487312195022659f8b410bed00b6021802d01f218140cd8089081503e601680891e060f3c7c583cd217a025c05584350985038609b82d8805b1814781828501f205f40168501033900b60be860501f213141a98f0301c20a147e781e9062e0c540eb8163005a1dd40c1815b01e900b6152802d1e06223423782c4862f3c0c2ae41e981c205f430280f9098a10a404485a103d608ec2a6419d9fe204720bec0890c0a03e42648431098a10a4877853102fa3f3c1da8c051e060a1408e837901e905f607c8e9302c718147818285023903e619080e0811302240708f030c0a010c142839c811303d47818605005a010c14280f907be02240b1819b16e60a94312888d1a322d6c44940f980863a742a5802d0c0a3c0c748828501f1022601686051e06010c14280891d3a0db407cc0f908560f4c1cf81130f0d03e6070860516f613240be84ab062e104400340899e0618140168043050a0f7c19c833d01123f3c38b89a90856067409880f9216a214c00983510eed03e607a83c10dd10226021860501c2022419084c48113010c044833d1e061814142863b07910226044833d0672010c1ef8f030c0a00b414280f5026207a43744089867a010c302862b01f22dec26484150f0e067437b808881f3038419e80431e061814142870901f20e7219ec0431e0616840b18d97067a27640898e930af20f8c823433d8c0a3c0c0168043050a0f7c19c81630336365c2d083d30af20f8c823833d05490ce6781860500860ce4142c3cd05090ce602185470c0a0ce4016803707a90f7e01686051e06076459280370672151c81283d58a8618941e9c6270abe116430843c19a1e0dac8508fe0873f18a431384570abd0d2e7f88b250a0200d4755433d8392223468c8600858b04146888c72850b42f42624123820a2232016c1230c0a16ec2ef852f02ea0184162833d0782048c30285bb0bbe14ac0168f03069607640e68c4706d60a143fe434b858a0cf40e681230c0a16ec2ef852b0a5e0d2c781802d058a0cf453990a110550d2e30285a1038e0d2a19ec1230c0a16ec2ef852b005a21aa162c02d1031048e016886d067a24d4781802d024620ac846886a8247048c3028f030a62177c2c6839f21920b121e4c0f502390e7e78180e1073e2c94812802d07910e7e30281230a620e7c2ef433d824618141e98531067a177a1e9cf03005a0f4c74e8819105621b4435899f08010f4e78182c5858a00b41e7c0e1079303d41cec32102390dae077880e83d3324c6cc412382ea0e740168f0300c20dac41581e91e0615746508123023231f41e68c62878300b407a436b82ea018401680f506d50e76016886c86d711dc62b4163833626a2016c1630c0a00b41b5835712890dae016816306d60e74298852f154e29c40648aaa873b0dac0b186050b42177c2c585bb1d5629c21b5c1630c0a3c0c1b585df0b76267446d90430cd218542b9841d1b2e010a1b5c02d02c63c0c298852f154e267446d8275212a2aaa142c275045900b60b186051e0605d401685df0b7625144ce83c904ea018411688da805b00b402141bf81e201444a140f1839a0daa016c0e10c0a3c0c0cd8353005a3a440898315194900b61e0819b0b42365c1ef860506a61da478180e101d2174c0ba85ef0a96151c01683e307aa076429a8183208e3454255848b028603dc1f981bf00221924142839d0a160c54661806116a6223414980f11782328a1e0c6050782010a1e4c6050b42)) (q (ReplayFast.packedGroup 6 0x287c0e49009133a16f40b8817502ef14c4778417180c2080432986eb0ade154c555416582ee03ca01acaab128a059430281710392073446d8aa7186e17a401a8a7a82e305c44a28165005a0a1c3348615154211f40ba8061045a2eec4368a7111b6107419c4171928a059413a8277133a2bbc4f14165928a059455381cd01e605945538eff0df61b140b8416581e625140b288db1542168c2a48e8f153105de0b2894482e3308c555416583923bfc37d8f071f66278c54c8a71026621b2073c5d90bb6339a053c4d504f617ac29585a30b7e029c81f8521082e3e7c07390d882a714ac2dd87068217180c02140ed9e0e20ec4018b991035039e2908b390015028e2df81650146087c07382688147028c2df816501ce170c16082c481cf09c47df40a38b7e13540ea816515b6168c13d810b131215242f58eff0e0a1a3c07680d900861894051817115b617ac13d859f02a60b6416b817701ce403c28883ec8147036413d85eb0b46167c77f87050d1e028c0738f6302e30b7c18688468217074c76a40ed81da3a7c04581c50216080c0b88eff0df61b5c78382870af6428c52441718b7e13540ea81650b4609ec04581d30bd603b457d85490b3e170c0b88f7b01ce0d0489382a882e316fc26a81d502ca168c13d85eb01da2bec2a4859f16de170c136851b05520b040b842a988fe367a136c08b201e16fc26a81d502ca2b6c2d1827b03a6262442e81850b7e09ec4c485eb0b3e0b4c0ae8e931d8d042e2df84d502ca09ec56d85a30bd6075404581d3131203b457d859f174a0b7487e80e70c720d045fc810a82e3078c6978b008217408413d82d7174a2b6c2df8567188a2f8c294807d15e60a8415481e31d4a042a0b2c4791d3e3bfc37d8f0705da3ecc0e4826d01da059425c870e82cb3bfc37d8e9f02e209b4176854709aa3c1c7d981c509f6010c1ad80d906a205942f488d686b73c1c7dc80eb0cee1894823819b07b63b3c310435182e209b406c82ed02ca17a445b80cf11c90596136854709aa3a7c77f86fb1e0e0bb47d981c509f6375c0b880ed01b20d6c2d185bf0e0a1a3c7fd8165116d0bb6136854709aa0bb40e284fb06923a7c0b880d91dfe1bec3548351115610f4077845286a30bb40e48e9e85db3a7c77f86fb1e0e018a136ce9f1dfe1bec783808b038a018a0b8ce9f1dfe1bec7838171011607147d9883682e303b474f8eff0e0a1a3c2e182ed06a2298c0e4826d06a637940b8830c86a700d4877435186a2310474f43518a8e135417681c509f60d2441c843d090e41441e842ed9d3e3bfc37d8f071f6616fc26a82ed03aa0a1c13985a306a2074c397898910750d4617684d503aa3a7c77f86fb1e0e3ecc2d1883b1dfe1bec7838fb30b7e1b5c143828d0af609cc397898901fe0f4410190a285db3a7c77f86fb1e0e3ecc143827305da20ec397854709aa13ec1ad80ed0b4616fc2f4816485db3a7c77f86fb1e0e3ecc076828d050e15ec17685470e02185436b84f307a22eec2a9841d210614fa076c4d501da0d4474f427184f60bcc138435188f23bfc37d8f07038a0a1c2bb8ffe867b2bfc38f433b84f62b6c3dc8027131107560ea8bed01150ce60cd8e5c8657414453e4317a0a221d2017c3fd10810086010802e85ef008480642cb80423f02162c5bf1f7e09a2152c55311ed0a462a4803511a508a61a68926844f17740f142238522335210ec5c70df63c1c7d9883a83d3199455b41e5836e00b20ebcef1008505f67c8866b0c661acc34e8c70829b2c2407a410b914a391c6858e590d263942076c95d011502a605482f7027605640ad8e9718020b6a06fc5531115036e0cd860702b612743a140cd810e411a035c0eb01bd01a6076905e80cf0334352406587ca24f40ad4021829a036c010806502162cd2032c7e3004201ac03380691dfe1bec33b82cb0f12019432d82270eb21d040f287d281b7008432387ed1dfe1bec06d814d8c8e1eda085cbeb0db1029e14e907880d7008403585c70b4e0082035c06b014e1bec0be802106b21fb4085814d21de010a0bec6d70ac9036e3e986770042036c0998740821700841ac86fb0cee042c3aa874902fa022c3a387ad0e961c84099875282fb1bec78381c51efa1d1a053c6fb0dae01ac0538b3502fa075c86387d283af1bec05386d7166a19dc06d417d80d6029c39286650041036e06d80bc829b05f40a640a78c8e029c2d1810b0e3a1f8c74787d282171bec32d8b8681b71eb43c440a78c8e1fb2035c06b00d2029c37d86d716d21e52053c0210b8e16ac3c8406381de0a32010c0210c8e1d02010c0210cb21a0406d81e88043036c0108b870eb5008606d806700ca01a40eb821d02861fe40318cef190200842a98cf280c7036c0eb810b043a1fe42b286970e2a010c3cb8063010201f40538499093e12844ef80af0ef60844810421d81b61f5a0f2c08700c6050c77586ef19021bc40c983c309cd075e06d878b03ae19ec34b87bb01b21fc459a87f881b7036c02141538bd6167c16c8f5701ce11120a2c5bd0ab5036e085806700d601a406d817d1d22051411a821d1b7a054c6e981e51c66049c654421d82fa3a4411a85a10c063aac03380691e7208748439039210a08a4260815308fa36ec1118db8843b1684301817d1d563ce4748823500ce01a434c821d091a42c4250810d1ade) (ReplayFast.packedGroup 6 0x96c86e80a8829b168c2c285810b422d12097c03d0b4616142c085f10b420eb4262811d030e1f0c1d1410995fe1ce206bcaf5173e17c42fa812f024205fc04480d70299032e5cf85f10bea2bd409781210da2022201ec5a1007a402c5fd40bf83363b8c880403d97f600f45d9816f0b420afc2d182a3021a2f6c28080bf178900f601e85f10bea3ff40f68bfb062a3bfc60687010ca2185408480f5019607f40c38c310bf215ba0fec5a1057e16042c48b77056a045c239410997660424584817f02dd04262d082bf176604240b7c20716ed00f601e8ffd02de07b61908191008905d65cb85a1057e048410d8b3b02fe04240a6416f807a16842f885f517662fec10382bf16ee05fc0848b0901ea4374065403d8b42099c2d18175056600f4057826f03fa05bc2f885a106ea3f7c20685e5076d05d61338175007a09bc0f681fd86422fea0f6c17503fa00f62c285810b4202b41288263007a0b040f641fd8b42168c5e28fb50a023fc47e6810d16ee43740fe42678b42168c04c809701360314060829b04ca099c15482b3172e2ba4156c21b02421b4459d42a98bea096c18f85f10bea2c345d981210236032c80a8b76853716841608bfa8517154c4fe42678b46304c3ba81d88437168c090811b16620e5c5ac412f825e2d82103c11b161907f656c811b166d01162d185f10b4217d407a804483e7168c45781c9121d07b62c085890b42094c1278255055a0b5c3ed9139181d05d62d185a10ae105be2d080d5227230d2097caf502362e7a085c5a30c95031e2a98acc81530acc59d40458c620222004c0a90086180c06385a1008a05d4004857922260d1c074855f020a261a004c10b10ae011405481ed025e36647dc817504ee198c33781bd104e1d940b78008837b16c41738ef682df07b40978d991f7219a43428d5110b104be02180a90c06031c2d0816b22262722022c17508de10f40f680ef008a04bc0548043018e05ac0de828d03e619a41a48685035a00246a889d0808b04bc02281ed037a3ca2022c78d03da09dc09780a9008a06f40fe81750b62280c4ff816f00120a2c50441fd825e07b4054852b0012248c504404583da09dc161821b008a25d20dec0c7015207140e68257001104be0858a07037a0b8c09789ce837b042c50381ed0086031c05480ef10ae05ac4e781bd021602a4063804302d6273c52382c91192081c53441d384ea0a2478381d283db02a402180c7125617a474841d385ca1bfa0e8c5dd1a5106a630782ca82d717ac748410b8aaa13fc06380a90b42042c75e85f68217042c05440678aaa16bc033412f8bd6031c16a80a8818f05ac09780c70be602a42d08307102905ae0978926818f04bc0638915120e0b8405e412f825e002406385f30bde30dc134406785c6019c224412f825e031c13440d1820a0342097c54b206a2922068d07f0faa2dd2063c12f018e152c52440c7825e031c0b581a90012263446581d104ea410c53486630cde02a40ba80d1020a16e414d82ba835305ac09780c7015207340d4898d119644b47c78373059a1934371866914d201d40fe856f0ae61a140f0854f083a1b5427584cb06923c1431583e8835313842a6416b817a04be2a9816b018e06a402b8923112623e42a5812e835305ac06381d3067e0b9c389867305e905ae063816b03a600242a385530352241c2b786e11d46304424c884f0a8e17cc2f78c371a4e006c58584c6835305ac00485470be617bc61b80c703a618647839043117d05ae2a980c702d640cc47c416b825e154c2a58dd5209904be8508926818f031c2a480090152152c57782b70be6213c17d816b03362d9439d835d04761dd416f815b1a9e17940978d7b1bbe08a42a981cd1ef227420b5ca611396248c49640c781522bbc063854703d9031e05482b7005a17cc00481d91baa05d406383291efe03140d48aeb02d637ca063c2df0be616c485680bd119644b437187110ae617fc133841d0932131c53040a98152031c0048eff0df61b1436b82a906be02f42d38f41045220542a287c6855302a41a180c78152031c8288a48818f0aa405480431d3e168c2a380d9018e181c889905114b5031e77f90511196031c50442a9866602a64998a4b10b60aa44e980a9141629740ba8a6b0b622a8c2a98069131d0aa642d80a914160b8c1648ded119904fe36c87131f6e4492054c85b008624cc05489d30c0e29ac1fe88cd027e0e9c52e417386a6181c1d38c37007e0a4209fc27712220022054c0a9131e04fc2d982df0bd6181c4998173119a30dc00481cd215a29aa0b9c0a9131e066c49982cd00ea056c0a18a5c827f2d9415f80a98336181c05485eb0f5609ec5d282f31ef629ac09f855317b2057c07b801102e60aa461b853b0462179461a8578858b10440a742a985ae0c3c27342278c56433a029cde906ba1f940438052832f089c22e407f832e3ba403f8f5284e310340a5426d99061dd2106c2f11f0e0c0a0eacc5d189a17e462c41d3858e23e20b2cf070d12434201aca71006a2a9c0b280d910d900d601a80f30cca251201ac94502ca29c42a5803513c617ac16a4035806a287c0b282e3059221b20b8c20d091105964a288db02ca2a9c81e80f302e2180c550417182ca2a9c46d81cf006a287c79489e310da40f407985a10c6e29c20b2c8db02ca236c0218945006a)))) (q (q (q (ReplayFast.packedGroup 6 0x79451340318062011405c894d014e0c2c02181530062250421e805d001211c405388fd020a16e44a7836908ce3eec698405d80860174053c0d10062154c05c894d01da253c022852b0ade1bac3478ffb121617ac0218603186e029c71240ed8062034405c894d008a16f42a8856f0dca1ab407680a5128103b6022800902ee252a068c031017902e6021800d0062011405c856f0dd61a3c7fd890b0072180c31b8936817300c464340b180da3cea018c043006244d2054c20b001100c60188009041602a2018c045017200c423e8d051f9e02a405882df05c6051481a89ea816301140548fcf1f5e40d455d405d808a0c2c01c80e908fa3f3c15c80b1083a190c02e40b1808a180c26090b7093206346308423134900c600680450c0600e418580ed01a23aac31b80b1060200c2068c99314da034453e40ed956e268c0688a9681731384054c30b04d2011402180a919fe0bc405c80cb8bba055205cc03901b2011467f8603006e03540c5855314f902a602180a911c629e401c80450c06107c04489e68153087c89a40458172011401c8eff0df61c043828f070ca21a3c06580a901b2022c0e280ed14561e8405e40a9808a02a407e8937008a169c07e80cb1dfe1bec36b86c50072151405e40fd808a07a4076d0510089035e5138a2b137a154c13d813e8197032c0228eff0df63c1c0768fb320a2011405c85271dfe1c1434786fb0cb628ac47289eb061a089413d8baa819703b402290510392239205cc04506b202e406580451dfe1bec78380d720a223945cc80bc819702e402280430196151c19540d7808a00e406c808b038a03b478480d681db3a7c02240d7808a152402180cb801a15e48288fc4817f187417b40b9808a02a68288ab680e316cc173876d037a3ea42fe82210531011653f800d0072011455c80d90a8e01c42f5801b0af228b455f855311ce15bc072895280e3239c55f89ed07fa254a022c071007202a402289ed11ce254c13b9095157d01163718039008a021c00c4045817201142f98ba1157d02e620e8bbb157d02de0c88db08153032455f407180da254a022c00d007218dc82a8ab8807b0d34004403990ba00e4022803d0086002443884b51ad611e41dd887309e221d201cc81b007a40f401c8802807b01c443b8803008a00240218fcf10e616bc01e8847103615543cf807910e220b403dc5310b7a3bc2038c0450012010c43b8fcf08fa00f442388730b5e1554038883b05c61a94188818d083a42da038c8770086180c044885c808b01141c0881b10ee169c23d85c90df61aa40778ecb18f2071442e857d08a60d241a684fd10e101160388873007a01141c0804310d211c44a883691c9601841114071808a206c0218603006e082c438404580c2206c07780f51896177462d403d808601ec05488750c0e01c401e804510ee3bfc37c8ea30df61b5c2f5827b174a310c5aa8203224a2ec455a40a9903601c401e804510ee3bfc37d8f070b4e0bfc0e28287043a09cc5d281b3164a052203dc071008a21dc77f80ed0df501c6021860700e201ec044c00d038d01ee01e8071008a21dc83282fe80e301c440d804510ee010c1a982ff038a169c10e407190e2011443b80399dfe1c0430a86fb0d8a00e42a5856d10e901b60e690e2808b0114021405b9c8a32e41c38e4c808b00f41b78009056e03d4030911b189500f601e887700b60114021835310b9016e00680450086200c40d882d10ba09d42a3912710760a5443a404586b221c201ec02d03ca0024234881b10d200f441680ef087a36bc33588710d3a366a01ec00d10361814416885d1b5e09d42a386630d5e19bc0de883a80730bfc2d48874803f0e3c004400d803e00342d082bd090a30b200fd0e1001b00e40068071003e01b45978c08807300e401e805106420112028c0c5054d00f601c803d00a203142d08ffd058243fc0d1805b17fa01ec59090e5177207ec7f6800080f71684160808900f62fda044c381074a0eb41d584b1080a2fcc05b8bf080f717c42fa811f024a2d8480e808880a3168419080be807300e4054807b00a22ba45cb81750559014601e80390b42014405c80cb01ae07340b140b9807a00e42d085a300a20acc05c85a101ae03ee0e6893e81af168c2d08a8c819717c42d084691d4e2a92028c5a1015201ec15f8eff0df21ac4160825b062a16042c485f10bea161c06584790172169c08481cb00a210f402183a91a6e03ec24c846501fa035c44b41098b4e3bfc37c86b10b4616042c485f10bea161c4a1843d00860ea469b80fb0932119407e894d01af0ad4128839a8197168c0e681c908f202e40778fd511c6431c0f940b98ed62cf45d68b070212046c5b840a9a1ca3f3203dc0d7019500e6054812f01ea168c2c085890b4202e457a828f05820c2c18a82b515fe2b6486e8eff0e0218545728af915da2b840b38249009e0914578810b15d204c401c821f045e2b54827807b0ae504be07a85a1025e437456c412f83c23bfc380865103fd02e62d082bf008902a605480f50be216842fa80b9166e022408d82bf05462cc205cc5a30b4218c2054c0f50b4202e40548483154a2eb40908b4c817316042c485a11a3e068416040a9807a17c407a812f09920e9426383a90b4616842fa81872046032c011800f16360b040a68255083202e43ba80c12232) (ReplayFast.packedGroup 6 0x141421582bf0dea02545b240b5816a00c42d385271dfe1c1434790131ff60b7c19a8084816b0d648288a36810b0d6482889f480ef152c1f5808507cd016e2ca81b280a71244018404d805a00242f7819b0e76014c5b28181032e011612981108057010c008c01121de152406c802b027e1cec30383a701b631940b9402b8c0e00441d380d921de1524010802b12ae022c5ff82908057066c11b8fcc80230044010804504c600ac2c585931de6013402d86f51a6e0e847d2851e80b717a48438ea0809b066c21487688057004413282630336033411d815b0056411c68a823900420114772804d00b604a488a8d3701f60f72026c19b01f6013202dc01100420afa015c73b027a0e6c338848b0de9008623e802c80230114008802100560adc11d820d0fa100ae008823b1b5a0332010c2f104760332008c73b008a181c0cd815b093a411c68a800906160d7407b8e93002207140168197095a27640868c6d005619242108773056e09b43e18ac1187631fc02d8edd07e2091c05a8169031e0082015c045208e3a4c0e2802d13b21cec303819b02b6127468a810d18da00241ae81971eb612b40f0810b043e00ac1028c3b0eea11b463f805b1dba000411880b507e205a40fd824b034e2b046b38cb2805701148238e93038a00b44ec873b0c0e066c0ad849d1a2a0434636800906ba065c07b802b03c2087c2ee81dd032a09b43e18315016a0fc47008d7900ee09340b380be838b01140cd860703c2096c1ae873b02b6127468a853b056204346d340fb838a096c07d806883ff11ac0044069806222140ff8069147107fe5628ad10aa60c2c0ff8d5f13620b7c2d98f1b0f9107fe51c81ff147223cc4af8ad10e560ff44fb41298c0e04a407641ff808a2a320fecf93006101a60fe888515522b442d88aa30aa601a44d841fd861625f40fe830b12fa0c320fecad10d0e3a8c3e485b1155107e62a580cc83db143c28c807e835b0964016853a832f180c2638381035a065c22e87871d261c7a0d6c381204600940d641978bba0e040cb878703d73a4c68f41b98ab20ec4004404786ba011c6f4854b1d1106b63c38196833f152426a852b035a067c32e8f9508c504ce02181b9143a246450682690266180c04481ea8373283448c88450a8e288409980d9037222d41fe89ba8267211448c8a2303fa1bec7838a0d03da287406c88b5006204cc5cc89ba83db288c2d381ed03f200220fec1ed0012288c2268b5680d73ecc7dc81c500d507b65118a0d03da28746b59089006907b60f68fe483d707344dd90d71f66288c334868512c207ac02141f99d5a28820f9c335006107b6036891883d70d347ae80091f9e00d2006c00d067507a6006834a83cf00343a641e3801a0c9a024c00d00910786006867e83b700343ff41c7801a3ada0dec00d07e506ee00682ae8367003468441a1801a31a20c8c00d1bd5061e00681ba82ff0034747417d801a3d5a0bbc00d1c5105d60068ed680170034005416f801a18da0b1c00d09350536006829e82930034894413f801a449a097c00d205504ae00681f8823700347554113801a1a9a085c00d1df5042600687b4820b003460140fd801a18ba076c00d0d5d03460068d2e819b00342bc40b9801a08f2052c00d097d020e00685f680ff00342cf405d81de2042029c00d0af2066c0324045801a066c303854b0112033475580870dde3a3c6c88e2b03b636d201cc5c30a7600242e182bf2241001624884af000900c60188053144a029404180450c0600c4029803900fe25e402e8009098200dc5148a190f8202e2041c0a500a600c40418a29008a180c03f897900ba002450c8d8101730a146d440a580ba00240298031010628a403f89790b6e11a450c865f020a0da423386b70d2a02945154083808a014c01c807f02a500e6006805d0012014c0188a27008a0d3403f89790b6600e45078a250c0618dc4de82e7191228aa030c00900c20ae46334053808a00b4234807f0086014c4c9893714da09d407781051f2218cc076812a80a70034022802d007211a402e860500fe0024029863720aa25344d18a97133609d478c80ef020a05f461740538172066c3028053134e0c54041405386da152c043805302263b22041c00d1ee23dfc3a183710956020c0f586df0de902e60cd860516aa03644d383151efe0dc2053c1e3001101fe01c8045014e0d1c302807f15de0adc17d80430c0a2d543a18cff01a101fe01c80a7017201fc0cd8aae80ff00e402280a7068e0adc30282fb15de0ca407e836d00fe2c4a07eca790173003401c8045014e0d1c15b860505f62bbc05c841b008503b602e80d780c2002205cc1d90171034606085248173017463d8045014e0adc0048061191d029e05c80a7006228a4022805d0012246c23b855501de018450c836904462f741bd8e9318b902e6018805d001201840538a2912362864077836918963a4c1bd8cb0814f00340228031014e289c02e800909aa14ac48d85bd00c203bc0aa8c5b0f6a3fc43f28308814f017401880a91235017602281e5008600c4022805d0a6211f41d78a0e80bb0114021847d005a00c448d8fcf145201740538d05211a25e2053c045008611f4016803114320174022847d005a00c448d8fcf145213342d881cd0572155421186d50a0e1b0c351845b03ce035a02ec031008a)) (q (ReplayFast.packedGroup 6 0xb741018c1d00ae09d405f40e182fa0b7c0a0817b02c2111c7bd8019077601cc79c8b19203604dc079816908220384045858f0b3203e47b3852882fb05ec00c814105b216740bf809501c20eec24c8fef01e505ee0a0860901da05ec16d82d9046a16740ad817f058a02520bdc1410bd60b7c0c18235059e056c736817b02fa34fc08e417d80320eec80d80f30b7e05f428483ca83070b7c00c814105ba16742c8859b04f605fc04a83bb1e7202dc369901b04ba14a4079414f81920062070c1611ef605fc04a8f3916323694208802709b6401413e40b785ba0b6c0c482d0815f02dc00a85eb0282060c61b86090286051c25b815b00fa02bc108825305b502de2f58141030630dc05b841102fe167418e82d8816f060c008814102c2111c87680af01c204dc0a780b70b3a166c141828105b6448c119817f0e7a442a0c1c141023a022c04a80730b320d142a480f91ce60c9427d411d828200c2052c0890bd6021c2a5814102ba1bbc25b80a5012a037469d40418082056a065ccbd1c8e074c72840c39896074c6a3404581960114061811d0ffa060c3128fe10aa615bc372864f0402072440b420181ae08020c1c045018604743fe8d0f1fba3f8208ec045045e07e48778d0f1fc200f440b896100ba2bbc850836a8187011406140cb8042011411740c3845e00b406582f0808b03ac303904703361cec0088159023a131c0618f7103063b347898007001e0114046418381d6047400886070336411c26380cd07c6060c0108b0a8307066c08e80eb02b210fc69b833c8083066c30382bf16ca3cdc020411d81d6411c06080eb023a066c8238607062a0bc4020411d81d604740cd815916ca2bfc0c185dd01d6066c38f41838022066c075815903063dfc5b2879d041203bc017411d8336056457f811c8083020c060823b0081082e0e58e56811f121404785e0805f321c017400987060022102c3890011074e1c3800883970e2c00441c5871a00220ddc3910011017e02f800883670e4c00441a988ee00220cac385001106461ca8008830f0da40044031892a00c20bfc497006105a61e3803082cf0f140184147893e00c20a1c4a1006105060a18030827f11040184111888600c2080c5e900610126024818681f7156c6ff40df84fe06ea02bc0050032015c01c80c90435015e02b821a81a713542df807e80af0364002402f8032077401781e100ae00e410d854701670034021402fa0c20b8c2bb81b4801b05fc01840058032010c00280390462034c26a80df046e17a401781f917da05a4551908f01660b7c17185bf001a059a017c043000a00e411880df0a8e08142b780fb005e039409f8168800b00647f581cb040a08c4021854b0032154c002856f085625c437140058032154c26784e10a7600141dd8a9d0a7d00160048231008608dc2a5801909c204440768101002611046fe8491000a12cc68e4101801213840804111801213840a3810180ee10741a68d5681a703cc02180d3096a0eec00c822b153a3c82069c5390456035407a822f1ad901e64908a351382248c51d407581a60022038c27704ea05ca035ce6f001101a6783867700d500660888101036600640c8827900ea0714172830d0d121a2c34386770ce63a8c0384019820206cc2d98075038a01a401881430416006401c8b3300f23ec4079854f093235ac5ae84950f7a163c113410180d206540188075038a082c080819105c601d40a081c480d301a405e8075038a064417182c9041501a603481b300ea00c405e81c503a603ac5c2820a80d306a4018814304f60cd416e82fd0426010c4bf820b07861bbc77586ec807300e4034423980720a2a017c039005d037e01c80de841300e410440f3807203ca11bc03910ed08c601c8866845f00e486e422b807244e2112c0390fb5088e01c89c2844300e44cc421d8072235210dc039127d083601c8a74841700e454942078072285a102c0391019078601c892483bb00e448941cf807224120e2c039147d06ce01c89b4835300e43fd41a7807226020cbc0391179065601c88f6832300e44fe418f807227720c0c039116105ce01c897282db00e44544169807221320b3c039108104f601c88de825300e444e40fb80722092059c039106901d601c888b005600e44458039017a23dc03a806901f627f409482e705d20bac01c81cf1f6619a430a83fb0ca209dc71187f7052e15bc11f8bd30456155c24480b3035104a601c80bd11ee01d403481cf01f627f413b905d0772350a03ac039008604440cd860701f627f405e827711ee3dc40e4905d0cd20fec115807503222a4a088c039111503ee01c8acb0bd603ec3128a9282170be401840fb8072222c01c8acb0c0e17ac066854d01b700e400c905500d1031e83480ae817f00e42a989b4816b00e415240a38a8e0d540b64095892600c2045c323006102162aa80c680ff17ac13d807e807f03ac0fe403980863bfc37d8f071d3e00e40e48062807300fc01c9051101500e601c80850a9205fc01f8316810b00e401f8527014641448448886807f00e4042808b007e149c051908920a22a3a01fc03f1a2a0252042c03901b2021401840959fe2411a042c0390bd218941344039807241441ac8882807302d401c80431dfe1bec78380110e5602148288359017a2e644784039816a170c01c80430022) (ReplayFast.packedGroup 6 0x354c0d98c5480a3003402840c1801a0ae204fc00d0265025e71081fb19c5025609381251a4501c60218095000a01c423e9097216d01ce0028073005501c60388095800a00ac0d480d700e7338c2ee8cde80e30014006860308fa0d5c26083991241011600682b9005500b63f28071225500ae5fa802b008a445c04f802d0c56025c3f2912b00e601c600285d109da0422016c02d1bb2011488b809f00e212c41b0803080e300ac0228481013d01160168dd902f232d457f901d021a352407181251ca600b46ec802b090212c404a402d805632d409089b71a92405405386d101563a4c76d402b801a32d40158dd9024226dc6a48ffd0da100ae002800d005632d480e8d49024a394c23e8ef88057001465a8d95023e06dc729402181ae04b41894011800a035c0328c4b0bba315a006c071000a00ac0168045001a010c01085dd056e035c00881d9018603c409880c1111900460028043005a00ac2ee8155056e01141b6801110c220a4850886481870014016802b0bba0adc69980f51fa6066c1ee400d800a010c016802b0bba0554877800d0a8e0014021802100560adc02280d70186072411683bf04ea154c4cb40c3800a00b401585dd056e200446788a1018303a41b3402b80e2001401580f503ca022a049c4bb008501f601e896080570ee4015404d8b5e16c401a402b80560014049804d00fa0d743028b0b1efe0ca479580a707b23b6a03ec0050c0a0ca402680931e5616b40028bbd1efe01340498b0b00f9013600281e5000a01340ce4045800a079402240b5845224ea032c0d718b5011600280d7005a02d42ee806501ea12040228c5a816b001403280f5005a1204022808b81ae312a032c005005a120404586050022066c05a8b6505e23a4458584c703120304053908100c9030620a878712d607aa05ac005005a120415b80e90bba066c008808b0e3e3a4c83889d916160022045c005005a1814045802b012612040cd804d0bba0adc0aa80e916aa07641ee81bf111a035c1b3404d800a0bc40268e9081270794002408b800a079400280b50126030440f85470eca095c0458242818302d4049881f000a1d9419840b59032035c4108005005a120402280f50126061c40f85470a863142049c00503ca00140168481008a03d4270810103f2076409881d1012502ce62581cb1a8d029606b8ce2812713840ec81311a65023678b8072801300240498e7c80130234667800919b1024e74681d319c502360dd81cb1ce901f61be80a680e70294727406582be01945c0406982121f9202ac00100aa3f1c22b845480af116401a40399a420342017ccad1c7207140d98e371e2e38d200dcde70a3609443248af321ea029a00cc20f0371005665b8e4303a6392a002c019003604a4017801904360054002401b80ae00660028019005601a200cc01b00e6006401c80b5011a08e201cc0690126248c01c80b30a8e01f2049c377030101ce0348071808a010a034c00500320304034807300e2086c0c7809301de3952049c2e3031a30f438880930f9101a603480c180e2081a034c07100d203040618107031d030e13d8019041a154c2d8905f02822d8a060c0710435024601e84e280e3006403880d9019200e2038c01900e200540468197019e04f2046c01907fa00ba038c01504460774038818104720242038c0d9029e00e200ac08d002901a60348015011a00640388aa3044101c600a808d040d01a60608071018e089403480cd01862e9c0b640c380e2089406180cd832e06d400c4069844a031c06080cd034e081c2d980690e221f2400c40cd844a031c06080cd05920882066c0ef02ca3ee2063c22302e6030e5518018818303040ee8015011a086a060c1e1039e321c2d99060805304fc01440bf8332376a05bcc8f1afa045c69440af8bba189c2c9852b0a5e16ec30882050c3e23040038f491f4e14a203bc35d0c56430c19b8076814b082c65d40a3814632bc0e58e3e814700240dd8cb08143030c6a24041808205fa04fcd951ca6047c65a409d832232c204bce41196a074c72440938b62083203ec21d04360ff40c740419b4a025200dc07d04d201f400a801b011a024c0cd872b02820102049c097032604ec791408d8be601f406d408b9e2a028a039c07d00e609a2041c14105b101ce021807d0c0e036c10e4015828217ac04180730126027404f80a1002a047406684a6810701f404185990b3616340824083811602942f58083011a04740bf84b70b3a056c16c82dd018210b2046c08b014a17ac066808300fa02bc04a8b9b096e056c89180bf05ba02dc398809902ce023205fc7791dd6059c3678728815f022c052807d0b3a04fc16e86c1205e0f2c10a85331dd61a3401c815b220e13ea052c5eb019a01f40558147012a04742ce83bb081e104c16c8757003240bc16f812f203603ca045c01b00fb0504057803900ae01f408e80950776167416e80190406133c59686d90d461b5203ec0bf0022005403e815b01160664052408b85b60b64108859d0d1a051c04a407d817e004400a808100fa022c0a380e10286031a070c0bf00220054040808b00fa0292045c08b012a04fc07c40a5817e00440528147085a060a052c0a5017f050405f808702c6398430440bf815e00e400c84cf028205ec7bd86b502fa0b7c070811d02fe126421d859d1816))) (q (q (ReplayFast.packedGroup 6 0x2007c1a90021002e0348132801300040dc80c90011000600780150086065c009813700c214d40058017033a000200bc5230029002e0cd810c8003066c0058013008604dc00a819700c214d40008635002604dc09781cf01a2005c044806a8003002c0098043026e00540cb80610a6a0004075801b03e2050c68f401b802a053c1558261020d002e0098043026e00540cb80610a6a0bc4095851b0a1a015c03f819b02fa002a007c00101d600540218197002604dc097802505e2003c0c7837b00460c6c00d801d15fe00ac77a8bdf02b1008e01180150256044c31f80de803b00940098043026e04bc000800f031e0dec00a819709da0354065400f802a004c09b82f104fe065c29a8de9001e015c0af817504a604f4053400f802a004c09b8de9032e14d400782f1004a0074075812b03e2143c28d8049014e038c5ef8d1e8003010c0098061039e00047498137005e004c0218061039e000409b82f1225600340534001802604dc00a81970a6a00b400a8d29032e004c09b8c4b03f606740cd80010a36005c059802a80c30344021812f05e230da02dc03d2205002e00582aa80af016c00a401b8a6a13b40514015802a006a02accdb198217e466b401b8036010a016c6bb020602846258d450e1206ec015401b803603d40168013026e022a016c01b005a006c07a81350ece058c0e8402d86d60b94057401b802604dc00d816b005a01540d1806e80ab05ac009813709de05941ae402d8036004c09b802d0056029c02a862b03fa12c408e402d803605ac00981370345006e0098137003612b425d802d00ae060c06b8d1f1792319c749845f0e1232c202bc10505e2004c09b8cad1c6a074c71b8e3b0e1204b40f3402d802612ec178802d1a3d006e0828013026e00ac02a805700de040c038815300360d740c1819900c2048c05b4071820a004c09b8f1700e232c40ec8cac80e3004c09b80d680df004c09b812f011e023202bc02b002604dc09780a300de023c1be87c100ad01be00981370056028c178812f025a079c0de878700af02b40a184c680ab004c17881371d2600b4051802f833a3b6a016c0130f0604dc0979081225600b40f4818f03ee37c2009c0d100e2004c00ac19b1f15004e03d801303260352009c193002a00bc1078025002603dc230402f802a026c055802f01e635ca017c4150812025a00ac0a503260054017906d0336067402a819b01320314021812f193101562b082d70b2204ea017c001005e060c0bc81c100a900be6c787e71c6e015c71c4015832601d4037802b1b02005405280430a6a04bc279819b037e06dc044802f030607fc4fc406f883a01ba052c0a50336067438d40a580e2157409480c70be63c7200ac0a50029064e094813b80d2031a09cc18d02d101d609d804280df01bc03a409d825e1312037c193027201bc04e8e4a8327064c00f8191195d064e72181bb196d04e610281cb196d02960528cb1036638fa052c195038a32ba04bc12f098101c60c9804280d304bc0214037853a07b200cc0430056006401b80c9014900de00c8071006e00ac30f81b500d206e40978e9302721302034c12f0266011689584ed00d100de0978037225606e42608e930f0d009e01e81088033077403880270c3e011401583971d26325404b813101a2046c1b1802b033a0364064801883bb01c4013803901b2338a01cc2510f0607d2006c00d0071006e006801a815f00340ef4079801a01e2002c00d015e00120cfc19f00090186006806083b30034603416b82d60012073c0e70009054e002800d02a505160a2800483af00340f741d1801a2b7a0e7c00d182d00de01b800483930d5c00241bf801a09620dbc00d178d06d600688ba8363003410b41a7801a3be20d1c00d1a4106760068bf8833700347fe4199801a37220cbce250009064e6828004831f097c0024189801a370a0c1c00d11b906060068b8a8077003401d417f99fe00120bec00d200505ee006890082f300344b74173801a1c1c002416d801a22420b4d0b70009059e778800482cb003434f4163801a201a0b0c00d0a11057e274800482b726a4002414f9e0a00120a3ce910009050e0068ff4827b0034579413b8bce001209bc47d000904ce2ef800482631764002412f8c060012096c5d1000904ae2de8004825316ec0024127801a212a092c00d137104860068842823f003448b4117801a2852084c00d1425041e0068304820b003418040f9801a09ba079c00d034503c6006892081d3003448f40e1801a28d206dc52b00090366297800481a3003413440cd8a620012064c5dd0009031e2f180048187176c0024045800a14c46714027800a009c061804480f7003456b4027800a01c401585dd0a5e01ec063800d00062fe4128812b03ea03740138018818f001401585dd018d01ee038800d03f600ac15c8005001a14c401585dd072e01ec77c80c880f7001423e807b072e37e4064811f203a35fa064cdf9024e371a063ce1f024e047c6e7901d1b0d030e2de81d6812b06c4002407198aa00340028071018e363410c8b4b012a3a4477c40719a5a001400680c3018e14bc29880711d7207340428d64818f001400680c30056010c45d8ef0818700146b18219018635640e28c548187030c78b80051ac6146c69c852b0186315419b8ff91b11030e0028d630432) (ReplayFast.packedGroup 6 0x1c00d9091001215cc16f8fb905120a3407282730106223c00f89d6804b01a40e4402180d2070a00fc0690235004600e81a91a1e03d4008401d804601a40218001002a001c00284c9083a073401e8ed0803701a4000801b003a003c00f803d01b200840b780788043000400d801f007a03640078126803f006c00381cd09d61b2c3368062803b006c00e803d000e007c0e6807d000a049409084eb0d9619b401f828c803f008c00ec001001e036408b401b801e0384000801501b206a406b801b004e0d74666401b801e038406c801500d2035c0d4800701de189c0088397023605b464b400f80d2006c00c800f01a2040408d810880370064009801b000e0344007801d09fe3ebc16f82e301f620fa00ec4ff01aa021400e80690316046a00ecfaf00ce0b7c0f989d680330084000801501a2010c00bc62702fd003e1de80078032001c00b800f012a256a00bc001002e036c00a801f01ae321c00e40178086001c00c895b000a000400a81690002005400f8627002e034408d81ac803b035467440078002005400e8006804714d4000401d803a010a00fc01f0043000406681a8803f11a40008019000e06a402180d912b600762d785550fea06bc370818d013a3a8c5bc4019800e000400b8015190e15bc37186e10dd6010c3628ea30d1e0c4c0c68169013a107424c8439004615d40e48090801f0334000400781a2001c00080cd01b603c42aa80bd09a615bc37286ad00522c9a003c0e9017a001c01e834f1e81001e05e80e90002005c06c855301e215bc3718f1b0dae2e5425282df023e0eec003811a801700540004009808600543348f070c2a1a242b98313083a04e2000c00101de010c00981550256059c097800901ae034408d817f06ba00c2004c155025e002416f82e30016001400f890902360342005c00905c60b7c00080eb0e3e2bfc0ac8f6300b90026012804301a20004075800911f604ac40c80bf02ce035c662825301f1002605e85b10f921aac38a4001800200242f5800f0026006c13d80190086059c026818502ee02f464380d505be3a5426881cb19d5000600780d100120254094800b01ae00740158001016a333a000c0d70a960004076401d80262b6c0028549033e135427a80d304d6038c06e871e801b051c0214009803600bc00480d7001a069c645400d803604bc099800b01a20044749819d033605f46528edb004244ac006801c801711a400540098036010c097813308d206340688011005a3a4c0ce802106ba06fc76d8008801f010c09780130256059c00780d10042035c015803182aa333c08d8026804305540bf400f80860344097800f0202046a007c00f0062006c0b3846f020205fc0a380a915160084067818d13ae08ec0854031804a26440958167020202a40bf8a6e801f03d400d8167001d00be0b38042805b01940cd80d1038e03d2015d12b18b500a60c3809e804b0a3c0094023809a17ea000c0e70001007e0a28000803706d400040198632000200bc131000100560648000800b0004002801b002e036406d80c909fe0d7401181b90a36005400f802501a23afc0e7819d0d7a093c0cd821f04823ce400c8cbf194e33240b8828f05263e2c6354019809e064473f8e671c5e39dc0d5853d07fe05c402f8018804b38640c88c9c803f000400b80d9000a036c1ae8023002a0324741801b0372146c70d824b1cf6333405d804b07f213fc0688ebf039e067435e8bd7043e39a40d58f391cf214f40b8801985de22ca00ac001002e032406c801b01b600141ae81b90a36008c00a80190376328467480d11d7e093c10f8cab1e7206ac66e832f0cae38b200cc015002e036400d80d700e5005600b80d90036007c2278018800b005c06c80150b2a165c00281e3021d005602880130002005c06c80db004a37a40648129008a407c00a40258002005c06480d9003606e431583e902ae030400080170192006c0dc8025029a0052012c0010036005c06c813101921e1c76d84c102c1006e000801701b6036400d80c90359006e000801701b206c4213801b004a2f9a002c00101b2032431380050c1a065430840258002005c06d81310236062482586bb202d006e000801701b206c4060863b026203240bd80f50029005e00b8093003500761d980088037010c00d80170252059c258801d0c56034403b837f0062009458880010252059c315817300a6166409f905b20b20a840b38c5f00b6035c0ea4025802e04a40b384b1003a18ac018815502e609ec0a48141030100760008129002e059c00d80c30012014406890f506ba046c04380470349006e00b8001018603440aa8c36802f04a4005401581a200040988017002a014200bc11b0c4e3f0c2af40158002010c10f80d901b613fc095835d002a008c00d85eb04f605ac01b80fd02ea0ad400481a10352005c019823502b9005e14780d7002d006e06c80db06ba008c10f812b0076007400d859b0a1a0ad400481d70295008e06c851304e2002200ec1f10285006e0a78f3901b2035c06c84ff051e06a400bcd411ba205c46504015802e05740a0800102561654021801702ba167406c80db02620cb4260913b04e2076c0eb88a306ba035c00a8ce500aa17e40ca8cd0802f00040218595028e04c40e780b9010208d407f81110051005606b81d519ca046463a40138182)) (q (ReplayFast.packedGroup 2 0x54401c8ae302ca0164020400b800200640c68043026e03541898d690d1201b4042400980a20004021800f02b6218a002c0050002003c234802508de00d2002c00b000e04540008019004a03540428ce8800303440d48043000a000400a8016800b00740118001002a00140088007008605a420e80ef0202) (q (ReplayFast.packedGroup 1 0x2540078035000200640218137001e11bc00380ef0012000c0ad8169083a02c4544400380020064021801b000e004c09b80050006002c7498021001a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29150 : (runProg 6 (evenMask 217) (s29150,get4 s29150 0) p29150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h24 h28 h30 h42 h46 h52 h56 h63 h64 h68 h76 h84 h88 h90 h94 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s29150 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4926 u14 14) u38 38),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5589 u107 107),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z6572,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7566 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z290,(R Z5042 u14 14),Z290,Z290⟩,⟨(R u121 Z1279 121),(R (R Z5732 u38 38) u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6785 u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3610,(R Z7813 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u12 Z499 12),(R Z5321 u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1601 u127 127),(R Z6004 u68 68),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2629,Z6977,Z2629,Z2629⟩,Z3862⟩,⟨⟨(R u71 Z745 71),Z5441,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z6248,Z1818,Z1818⟩,⟨(R u121 Z2949 121),Z7211,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4947 u14 14) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5621 u107 107) u117 117),Z1082,Z1082⟩,⟨(R u56 Z2049 56),Z6656,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3376,(R Z7625 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z326 71),(R Z5211 u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R (R Z5797 u48 48) u107 107),Z1372,Z1372⟩,⟨Z2431,(R Z6814 u68 68),Z2431,Z2431⟩,Z3670⟩,⟨⟨(R u12 Z557 12),(R Z5347 u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u88 Z1649 88),(R Z6062 u28 28),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2661,Z7075,Z2661,Z2661⟩,(R Z4055 u14 14)⟩,⟨⟨(R Z806 u76 76),(R (R Z5481 u45 45) u48 48),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1849,(R Z6312 u28 28),Z1849,Z1849⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7261,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4977 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5654 u38 38) u107 107),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z6731 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3449,(R Z7743 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5249 u107 107),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5838 u48 48),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2501 u110 110),(R Z6849 u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3763⟩,⟨⟨Z632,(R (R (R Z5382 u45 45) u90 90) u107 107),Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z6132 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7114,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4107 u14 14) u117 117)⟩,⟨⟨(R u65 Z856 65),Z5516,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u45 45),Z6380,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7339,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4595 u48 48) u107 107)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5006 u14 14) u38 38),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1175 71),(R (R Z5689 u48 48) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R Z6750 u68 68),Z2209,Z2209⟩,⟨Z3534,(R (R Z7766 u28 28) u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5285 u45 45) u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R Z5966 u68 68),Z1554,Z1554⟩,⟨Z2560,(R Z6875 u68 68),Z2560,Z2560⟩,Z3826⟩,⟨⟨Z705,(R (R Z5408 u90 90) u117 117),Z705,Z705⟩,⟨(R Z1762 u106 106),(R Z6194 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2842 63),Z7163,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z917,(R (R Z5552 u48 48) u107 107),Z917,Z917⟩,⟨Z1963,Z6460,Z1963,Z1963⟩,⟨Z3119,(R Z7466 u52 52),Z3119,Z3119⟩,(R (R Z4658 u48 48) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4932 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R Z5594 u117 117),Z1038,Z1038⟩,⟨(R u71 Z2010 71),Z6588,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7590 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z294,(R Z5049 u14 14),Z294,Z294⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5738 u38 38),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6790 u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3615,Z7823,Z3615,Z3615⟩⟩,⟨⟨Z531,(R (R Z5329 u38 38) u90 90),Z531,Z531⟩,⟨(R Z1605 u127 127),(R Z6016 u68 68),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2635 u52 52),(R Z6997 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3868⟩,⟨⟨(R u71 Z751 71),(R Z5447 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z6268,Z1823,Z1823⟩,⟨(R u121 Z2953 121),Z7223,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4955 u14 14) u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5627 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2061,Z6680,Z2061,Z2061⟩,⟨Z3385,(R Z7632 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z330 71),Z5220,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,(R Z5805 u107 107),Z1384,Z1384⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6823 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3708⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5354 u90 90) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1655 u94 94),Z6080,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2665,(R Z7085 u28 28),Z2665,Z2665⟩,(R Z4062 u14 14)⟩,⟨⟨(R u1 Z817 1),(R Z5486 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1856,Z6328,Z1856,Z1856⟩,⟨(R u57 Z3020 57),Z7274,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4506⟩⟩,⟨⟨⟨Z88,(R (R Z4984 u14 14) u48 48),Z88,Z88⟩,⟨(R u7 Z1146 7),(R (R Z5659 u38 38) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z6735 u68 68),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3503,(R Z7749 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z5253,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5845 u48 48),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2506 u110 110),(R Z6857 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3780⟩,⟨⟨Z647,(R (R Z5388 u90 90) u107 107),Z647,Z647⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨(R u126 Z2816 126),(R Z7132 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4195⟩,⟨⟨(R u20 Z875 20),(R Z5524 u45 45),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1919,Z6404,Z1919,Z1919⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7407,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R Z5698 u117 117),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2242,(R Z6755 u68 68),Z2242,Z2242⟩,⟨Z3568,Z7772,Z3568,Z3568⟩⟩,⟨⟨Z436,(R Z5292 u48 48),Z436,Z436⟩,⟨(R u63 Z1568 63),(R Z5974 u68 68),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6880 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u7 Z714 7),(R Z5422 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,Z6204,Z1773,Z1773⟩,⟨(R (R Z2876 u120 120) u127 127),Z7169,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R u20 Z926 20),(R Z5561 u45 45),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1972 u110 110),Z6484,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7523 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4668 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4938 u14 14) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,(R (R Z5601 u38 38) u48 48),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z6600,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,(R Z7594 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z317 7),(R Z5195 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,(R Z5745 u38 38),Z1355,Z1355⟩,⟨(R Z2342 u110 110),(R Z6798 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3620,(R Z7828 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5336 u90 90) u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z6028 u68 68),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2644,Z7040,Z2644,Z2644⟩,Z3882⟩,⟨⟨Z787,(R (R Z5455 u38 38) u107 107),Z787,Z787⟩,⟨Z1831,Z6284,Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R Z7249 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4961 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1106 88),(R (R Z5634 u48 48) u117 117),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2074,(R Z6702 u52 52),Z2074,Z2074⟩,⟨Z3425,Z7663,Z3425,Z3425⟩⟩,⟨⟨Z334,Z5233,Z334,Z334⟩,⟨Z1391,(R (R (R Z5819 u45 45) u48 48) u117 117),Z1391,Z1391⟩,⟨Z2487,(R (R Z6841 u28 28) u68 68),Z2487,Z2487⟩,Z3716⟩,⟨⟨(R Z620 u14 14),(R (R Z5359 u90 90) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1672 1),Z6102,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2706,Z7092,Z2706,Z2706⟩,(R Z4074 u14 14)⟩,⟨⟨(R u65 Z840 65),Z5497,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u68 68),Z6340,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7287,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4523 u38 38) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4993 u14 14) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5674 u107 107),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6741 u68 68),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3512,(R Z7753 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5261 u38 38) u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,(R Z5858 u117 117),Z1485,Z1485⟩,⟨(R u57 Z2515 57),(R Z6862 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3787⟩,⟨⟨Z679,(R (R (R Z5393 u45 45) u90 90) u117 117),Z679,Z679⟩,⟨Z1739,(R Z6164 u52 52),Z1739,Z1739⟩,⟨(R u56 Z2826 56),Z7145,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4211 u38 38)⟩,⟨⟨Z883,(R Z5528 u117 117),Z883,Z883⟩,⟨(R Z1923 u117 117),Z6420,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3105,Z7419,Z3105,Z3105⟩,(R Z4631 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5030 u14 14) u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R Z5720 u38 38) u107 107),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨(R u12 Z2251 12),(R Z6759 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3574,Z7798,Z3574,Z3574⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5299 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1574,(R Z5982 u68 68),Z1574,Z1574⟩,⟨Z2599,Z6926,Z2599,Z2599⟩,Z3837⟩,⟨⟨(R u7 Z722 7),(R Z5427 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,Z6218,Z1790,Z1790⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z7188,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z4319⟩,⟨⟨Z961,(R (R Z5568 u48 48) u117 117),Z961,Z961⟩,⟨Z1977,(R Z6538 u28 28),Z1977,Z1977⟩,⟨(R u126 Z3200 126),(R (R Z7529 u28 28) u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1073 u117 117),(R (R Z5617 u45 45) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2023 71),Z6636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,Z7607,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5201 u48 48) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R (R Z5791 u45 45) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R (R Z6804 u52 52) u68 68),Z2401,Z2401⟩,⟨Z3654,(R Z7844 u52 52),Z3654,Z3654⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5343 u90 90) u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1639,Z6044,Z1639,Z1639⟩,⟨Z2648,Z7048,Z2648,Z2648⟩,Z3886⟩,⟨⟨Z799,(R Z5462 u38 38),Z799,Z799⟩,⟨(R Z1844 u52 52),Z6296,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2961 121),(R Z7254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4471 u38 38)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4970 u14 14) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1115 88),Z5641,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R Z2082 u120 120),(R Z6713 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3441,(R Z7737 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z339 7),(R Z5240 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5826 u45 45),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2497,(R (R Z6845 u28 28) u68 68),Z2497,Z2497⟩,Z3722⟩,⟨⟨Z626,(R (R (R Z5366 u38 38) u48 48) u90 90),Z626,Z626⟩,⟨(R u65 Z1692 65),Z6112,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7102,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4088 u14 14) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5510 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1870 u68 68),(R Z6362 u28 28),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u57 Z3034 57),Z7335,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4546 u38 38)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z4998 u14 14) u117 117),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u71 Z1169 71),(R Z5681 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z6745 u68 68),Z2198,Z2198⟩,⟨Z3527,(R Z7762 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z418 65),(R Z5279 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u94 94),(R Z5958 u68 68),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2542 121),(R (R Z6867 u52 52) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5401 u48 48) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1754,Z6178,Z1754,Z1754⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7153,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5537 u38 38),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1956,Z6440,Z1956,Z1956⟩,⟨Z3115,(R Z7448 u28 28),Z3115,Z3115⟩,(R Z4650 u48 48)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z5036 u14 14) u48 48),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u57 Z1248 57),(R (R Z5726 u38 38) u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z6763 u68 68),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z3593,Z7804,Z3593,Z3593⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5315 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1584,(R Z5994 u68 68),Z1584,Z1584⟩,⟨Z2610,(R Z6969 u52 52),Z2610,Z2610⟩,Z3858⟩,⟨⟨(R u71 Z736 71),(R Z5435 u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,Z6232,Z1814,Z1814⟩,⟨(R u57 Z2945 57),(R Z7200 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4350⟩,⟨⟨(R Z968 u84 84),(R Z5577 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6560 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z3231 63),Z7557,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R Z4715 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4929 u14 14) u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5590 u45 45),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6576,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3302 126),(R Z7568 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z291,(R (R Z5043 u14 14) u117 117),Z291,Z291⟩,⟨(R u121 Z1280 121),(R (R Z5733 u38 38) u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6786 u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3611,Z7814,Z3611,Z3611⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5323 u90 90) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1602 u127 127),(R Z6008 u68 68),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2632,Z6979,Z2632,Z2632⟩,Z3863⟩,⟨⟨(R u71 Z746 71),(R Z5443 u38 38),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R Z6256 u28 28),Z1819,Z1819⟩,⟨(R u121 Z2950 121),(R Z7213 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4392 u45 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4948 u14 14) u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5623 u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6664,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3380,Z7627,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z327 71),(R Z5214 u45 45),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,(R (R (R Z5798 u48 48) u107 107) u117 117),Z1375,Z1375⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6816 u52 52) u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3689⟩,⟨⟨(R u12 Z559 12),(R (R Z5348 u90 90) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u88 Z1650 88),Z6068,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2662,Z7077,Z2662,Z2662⟩,(R (R Z4058 u14 14) u90 90)⟩,⟨⟨(R Z809 u76 76),(R Z5482 u45 45),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1850,Z6316,Z1850,Z1850⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7267,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4486 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4980 u14 14) u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R Z5656 u38 38) u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z6732 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3472,(R Z7744 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z364 71),(R Z5250 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1447,(R (R Z5839 u48 48) u117 117),Z1447,Z1447⟩,⟨(R Z2502 u110 110),(R Z6852 u68 68),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3775⟩,⟨⟨Z635,(R (R Z5384 u90 90) u107 107),Z635,Z635⟩,⟨(R u65 Z1701 65),Z6136,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7128 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4114 u14 14)⟩,⟨⟨Z859,Z5519,Z859,Z859⟩,⟨Z1899,Z6392,Z1899,Z1899⟩,⟨Z3071,(R Z7358 u28 28),Z3071,Z3071⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z5007 u14 14) u38 38),Z194,Z194⟩,⟨(R u88 Z1210 88),(R Z5691 u48 48),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2210,(R Z6751 u68 68),Z2210,Z2210⟩,⟨Z3563,(R Z7767 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z428 65),(R Z5286 u45 45),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1557 63),(R Z5968 u68 68),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6876 u52 52) u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3827⟩,⟨⟨(R u7 Z707 7),(R Z5410 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1763 u106 106),(R Z6196 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7165 u52 52),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4286 u48 48) u90 90)⟩,⟨⟨(R u20 Z921 20),(R Z5554 u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1966,Z6468,Z1966,Z1966⟩,⟨Z3120,(R Z7472 u52 52),Z3120,Z3120⟩,(R (R Z4659 u48 48) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4933 u14 14) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,Z5596,Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z6592,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,(R Z7591 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z295,(R (R Z5052 u14 14) u117 117),Z295,Z295⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5739 u38 38) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,(R (R Z6791 u52 52) u68 68),Z2334,Z2334⟩,⟨Z3616,Z7824,Z3616,Z3616⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5332 u45 45) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1606,(R Z6020 u68 68),Z1606,Z1606⟩,⟨Z2640,(R Z7000 u28 28),Z2640,Z2640⟩,Z3875⟩,⟨⟨Z754,Z5448,Z754,Z754⟩,⟨Z1825,Z6272,Z1825,Z1825⟩,⟨(R u121 Z2954 121),Z7224,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4415⟩⟩,⟨⟨⟨Z35,(R (R Z4957 u14 14) u107 107),Z35,Z35⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5628 u45 45) u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2067,Z6688,Z2067,Z2067⟩,⟨Z3386,(R Z7644 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z331 71),(R Z5226 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,(R (R Z5807 u107 107) u117 117),Z1388,Z1388⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6825 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3712⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5355 u45 45) u90 90),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1659,Z6084,Z1659,Z1659⟩,⟨Z2694,Z7088,Z2694,Z2694⟩,(R Z4064 u14 14)⟩,⟨⟨(R u1 Z823 1),(R Z5488 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1858,Z6332,Z1858,Z1858⟩,⟨(R u57 Z3021 57),Z7283,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4508⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4986 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5661 u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z6738 u28 28) u68 68),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3505,(R Z7750 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z387,(R Z5254 u117 117),Z387,Z387⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5848 u48 48) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,(R Z6858 u68 68),Z2507,Z2507⟩,Z3783⟩,⟨⟨Z649,(R (R (R Z5390 u45 45) u48 48) u90 90),Z649,Z649⟩,⟨(R u42 Z1720 42),Z6152,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u126 Z2818 126),(R Z7133 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4199⟩,⟨⟨(R u20 Z877 20),(R Z5525 u48 48),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1920 u117 117),(R Z6410 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7409 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5023 u14 14) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z5703 u117 117),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R u42 Z2244 42),(R Z6756 u68 68),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3569,(R Z7774 u52 52),Z3569,Z3569⟩⟩,⟨⟨Z440,(R Z5293 u48 48),Z440,Z440⟩,⟨(R u63 Z1569 63),(R Z5976 u68 68),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6883 u52 52) u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3832⟩,⟨⟨(R u7 Z716 7),(R Z5423 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,Z6208,Z1779,Z1779⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7170 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z943,(R (R Z5562 u45 45) u117 117),Z943,Z943⟩,⟨(R Z1974 u110 110),(R Z6488 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7524 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4939 u14 14) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R Z5602 u38 38),Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z6604,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,(R (R Z7595 u28 28) u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z318 71),(R Z5196 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R (R Z5748 u38 38) u117 117),Z1358,Z1358⟩,⟨(R Z2344 u110 110),(R Z6799 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3644,(R Z7830 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R Z545 u107 107),(R Z5338 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6032,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2645,(R Z7043 u28 28),Z2645,Z2645⟩,Z3883⟩,⟨⟨Z788,(R (R Z5456 u38 38) u45 45),Z788,Z788⟩,⟨Z1833,(R Z6288 u52 52),Z1833,Z1833⟩,⟨(R u121 Z2958 121),(R Z7250 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4962 u14 14) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z5636 u48 48),Z1108,Z1108⟩,⟨(R Z2077 u120 120),Z6708,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3433,Z7674,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z335 7),Z5235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R (R Z5821 u45 45) u48 48),Z1392,Z1392⟩,⟨Z2488,(R (R Z6842 u28 28) u68 68),Z2488,Z2488⟩,Z3718⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5361 u90 90),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u1 Z1674 1),Z6104,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7093 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4078 u14 14) u38 38)⟩,⟨⟨(R u65 Z843 65),Z5501,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1867 u68 68),(R Z6342 u52 52),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7290 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4531 u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4994 u14 14) u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5675 u107 107),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6742 u68 68),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3515,(R Z7759 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z5264 u38 38) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1487,(R Z5864 u117 117),Z1487,Z1487⟩,⟨(R u57 Z2518 57),(R Z6864 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨Z680,(R (R Z5395 u45 45) u90 90),Z680,Z680⟩,⟨Z1741,Z6168,Z1741,Z1741⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7147,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4223 u45 45)⟩,⟨⟨Z897,Z5530,Z897,Z897⟩,⟨Z1951,Z6424,Z1951,Z1951⟩,⟨Z3106,Z7428,Z3106,Z3106⟩,(R (R Z4635 u45 45) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5031 u14 14) u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R (R (R Z5721 u38 38) u107 107) u117 117),Z1235,Z1235⟩,⟨(R u12 Z2252 12),(R Z6760 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3575,Z7799,Z3575,Z3575⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5301,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1580,(R Z5984 u68 68),Z1580,Z1580⟩,⟨Z2602,Z6931,Z2602,Z2602⟩,Z3840⟩,⟨⟨(R u7 Z723 7),Z5429,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z6220,Z1791,Z1791⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z7192 u28 28),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,Z4322⟩,⟨⟨(R Z964 u84 84),(R Z5570 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),(R Z6550 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R Z7530 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1074 u117 117),(R (R Z5618 u48 48) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2024,Z6640,Z2024,Z2024⟩,⟨Z3372,Z7608,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5204 u90 90) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5792 u45 45) u107 107) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2420 63),(R (R Z6808 u28 28) u68 68),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3661,(R Z7849 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5344 u45 45) u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u88 Z1640 88),Z6048,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2649,Z7049,Z2649,Z2649⟩,Z3915⟩,⟨⟨Z800,(R Z5475 u107 107),Z800,Z800⟩,⟨Z1845,Z6300,Z1845,Z1845⟩,⟨(R u121 Z2962 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4477 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4971 u14 14) u45 45),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1118 88),(R Z5643 u117 117),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2083,(R (R Z6721 u28 28) u68 68),Z2083,Z2083⟩,⟨Z3443,(R (R Z7739 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z341 7),Z5241,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5828 u45 45) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2498,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2498,Z2498⟩,Z3752⟩,⟨⟨Z628,(R (R Z5367 u38 38) u90 90),Z628,Z628⟩,⟨(R u65 Z1694 65),Z6114,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7103,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4092 u14 14) u45 45)⟩,⟨⟨(R u65 Z851 65),(R Z5512 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6364 u28 28),Z1871,Z1871⟩,⟨(R u121 Z3046 121),Z7336,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4547 u38 38)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5000 u14 14),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u71 Z1171 71),(R (R Z5683 u45 45) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,(R (R Z6746 u52 52) u68 68),Z2200,Z2200⟩,⟨Z3528,(R Z7763 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z421 65),(R Z5280 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u94 94),(R Z5960 u68 68),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6868 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5403 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1757,Z6180,Z1757,Z1757⟩,⟨(R u63 Z2836 63),Z7154,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4247⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5538 u38 38) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,(R Z6442 u52 52),Z1957,Z1957⟩,⟨Z3116,(R Z7449 u28 28),Z3116,Z3116⟩,(R Z4652 u48 48)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5037 u14 14) u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 Z1274 121),(R (R Z5727 u38 38) u45 45),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u12 Z2262 12),(R Z6779 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3594,Z7808,Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z5318 u90 90) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1585,(R Z5996 u68 68),Z1585,Z1585⟩,⟨Z2611,Z6974,Z2611,Z2611⟩,Z3859⟩,⟨⟨(R u71 Z739 71),(R Z5436 u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1815 u107 107),Z6236,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2946 57),Z7202,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4363⟩,⟨⟨(R u20 Z973 20),Z5579,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),(R (R Z6562 u28 28) u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7559 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4716 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4930 u14 14) u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1028,Z5592,Z1028,Z1028⟩,⟨(R u7 Z1997 7),Z6580,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3303 126),(R Z7588 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z292,(R Z5045 u14 14),Z292,Z292⟩,⟨(R Z1282 u90 90),(R (R (R Z5734 u38 38) u48 48) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6788 u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3613,(R Z7815 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z503 12),(R Z5325 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1603 u127 127),(R Z6012 u68 68),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2633,(R Z6993 u28 28),Z2633,Z2633⟩,Z3864⟩,⟨⟨(R u71 Z748 71),(R Z5445 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,Z6260,Z1820,Z1820⟩,⟨(R u121 Z2951 121),(R Z7217 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4950 u14 14) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5625 u45 45) u48 48),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2057,(R Z6668 u52 52),Z2057,Z2057⟩,⟨Z3382,(R Z7628 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z328 71),Z5216,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1376,(R (R Z5800 u48 48) u107 107),Z1376,Z1376⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6819 u28 28) u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3690⟩,⟨⟨(R u12 Z561 12),(R Z5350 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1651,Z6072,Z1651,Z1651⟩,⟨Z2663,Z7078,Z2663,Z2663⟩,(R (R Z4059 u14 14) u90 90)⟩,⟨⟨Z811,(R Z5483 u45 45),Z811,Z811⟩,⟨Z1852,Z6320,Z1852,Z1852⟩,⟨Z3018,Z7268,Z3018,Z3018⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4982 u14 14) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z5657 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6733 u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3500,(R Z7745 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z5251 u48 48),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1461,(R Z5841 u48 48),Z1461,Z1461⟩,⟨(R Z2503 u110 110),(R (R Z6854 u52 52) u68 68),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3776⟩,⟨⟨Z644,(R (R Z5385 u90 90) u107 107),Z644,Z644⟩,⟨(R u65 Z1703 65),Z6138,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7129 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4115 u14 14)⟩,⟨⟨Z864,(R Z5521 u38 38),Z864,Z864⟩,⟨Z1902,(R Z6394 u52 52),Z1902,Z1902⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7401 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5008 u14 14) u38 38) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1222 88),(R Z5694 u117 117),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2212,(R Z6752 u68 68),Z2212,Z2212⟩,⟨Z3564,Z7769,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5288 u45 45) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1560 63),(R Z5970 u68 68),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6878 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3828⟩,⟨⟨(R u7 Z710 7),(R (R Z5413 u90 90) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u106 106),Z6200,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7166,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u20 Z922 20),(R (R Z5559 u45 45) u48 48),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1969,Z6472,Z1969,Z1969⟩,⟨Z3121,(R Z7486 u52 52),Z3121,Z3121⟩,(R (R Z4660 u48 48) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4935 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R (R Z5599 u38 38) u107 107),Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z6594 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3321,(R Z7592 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z296,(R Z5193 u90 90),Z296,Z296⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5741 u38 38),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z6793 u68 68),Z2336,Z2336⟩,⟨Z3617,(R Z7825 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5333 u48 48) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z6022 u52 52) u68 68),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2642,Z7038,Z2642,Z2642⟩,Z3880⟩,⟨⟨Z758,(R Z5450 u117 117),Z758,Z758⟩,⟨Z1827,Z6276,Z1827,Z1827⟩,⟨(R u121 Z2955 121),Z7234,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4958 u14 14) u45 45),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1103 88),(R Z5630 u45 45),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2069,(R Z6694 u52 52),Z2069,Z2069⟩,⟨Z3388,(R Z7645 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z332 71),(R Z5228 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,(R Z5809 u107 107),Z1389,Z1389⟩,⟨Z2485,(R (R Z6839 u28 28) u68 68),Z2485,Z2485⟩,Z3713⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5356 u48 48) u90 90),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u1 Z1663 1),Z6092,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2695,Z7090,Z2695,Z2695⟩,(R Z4067 u14 14)⟩,⟨⟨(R u1 Z825 1),(R (R Z5490 u48 48) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1861,Z6334,Z1861,Z1861⟩,⟨(R u57 Z3022 57),Z7284,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4518 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4989 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5672 u45 45) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6739 u68 68),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3509,(R Z7751 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z389 1),Z5256,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5853 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z6859 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨Z650,(R (R Z5391 u45 45) u90 90),Z650,Z650⟩,⟨(R u42 Z1726 42),Z6154,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7134 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4206⟩,⟨⟨(R u20 Z879 20),Z5526,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1921 u117 117),(R Z6412 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3102,(R Z7413 u28 28),Z3102,Z3102⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5024 u14 14) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u88 Z1232 88) u120 120),(R (R (R Z5717 u38 38) u45 45) u107 107),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨(R u42 Z2245 42),(R Z6757 u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3570,Z7778,Z3570,Z3570⟩⟩,⟨⟨(R u42 (R u12 Z444 12) 42),(R (R Z5294 u48 48) u117 117),(R u42 (R u12 Z444 12) 42),(R u42 (R u12 Z444 12) 42)⟩,⟨(R u63 Z1571 63),(R Z5978 u68 68),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2589,Z6905,Z2589,Z2589⟩,Z3833⟩,⟨⟨(R u7 Z719 7),(R Z5424 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z6212,Z1787,Z1787⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7172 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z954,(R Z5564 u45 45),Z954,Z954⟩,⟨(R Z1975 u110 110),Z6492,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3195 126),(R Z7527 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4940 u14 14) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1060,(R Z5603 u38 38),Z1060,Z1060⟩,⟨(R u71 Z2021 71),Z6620,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3335,(R Z7596 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5199 u90 90) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1361,(R (R (R Z5789 u45 45) u48 48) u107 107),Z1361,Z1361⟩,⟨(R Z2345 u110 110),(R Z6801 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3645,(R Z7832 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z547 12),(R Z5340 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u88 Z1637 88),Z6036,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2646,Z7044,Z2646,Z2646⟩,Z3884⟩,⟨⟨Z794,(R (R Z5457 u38 38) u48 48),Z794,Z794⟩,⟨Z1836,Z6292,Z1836,Z1836⟩,⟨(R u121 Z2959 121),(R Z7252 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4964 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z5638,Z1112,Z1112⟩,⟨(R Z2079 u120 120),(R Z6710 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3434,(R Z7733 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z336 7),(R Z5238 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R Z5823 u45 45),Z1393,Z1393⟩,⟨Z2489,(R (R Z6843 u28 28) u68 68),Z2489,Z2489⟩,Z3719⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R (R Z5364 u38 38) u90 90) u107 107),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u1 Z1675 1),Z6108,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7097 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z4079 u14 14) u38 38)⟩,⟨⟨(R u65 Z845 65),(R Z5504 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1868 u68 68),Z6348,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u57 Z3032 57),(R Z7292 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4535 u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4996 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5676 u107 107) u117 117),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2194,(R Z6743 u68 68),Z2194,Z2194⟩,⟨Z3519,(R Z7760 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z402 1),(R Z5266 u38 38),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1490,(R Z5954 u68 68),Z1490,Z1490⟩,⟨(R u121 Z2535 121),(R Z6865 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3801⟩,⟨⟨Z683,(R (R Z5397 u48 48) u90 90),Z683,Z683⟩,⟨Z1744,Z6172,Z1744,Z1744⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7148,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4231⟩,⟨⟨Z909,(R (R Z5535 u38 38) u48 48),Z909,Z909⟩,⟨Z1953,Z6428,Z1953,Z1953⟩,⟨Z3107,(R Z7445 u28 28),Z3107,Z3107⟩,(R (R Z4636 u45 45) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5032 u14 14) u45 45) u117 117),Z247,Z247⟩,⟨(R u57 Z1239 57),(R (R Z5723 u38 38) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2256 42),(R Z6761 u68 68),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3589,(R Z7801 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z5305,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1581,(R (R Z5990 u28 28) u68 68),Z1581,Z1581⟩,⟨Z2607,(R Z6957 u52 52),Z2607,Z2607⟩,Z3841⟩,⟨⟨(R u7 Z725 7),Z5431,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,Z6224,Z1797,Z1797⟩,⟨(R u57 Z2939 57),Z7195,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4334 u107 107)⟩,⟨⟨(R Z966 u84 84),(R Z5573 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6552 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),Z7547,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u117 117),(R Z5619 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2030,Z6644,Z2030,Z2030⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z324 71),(R Z5206 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R (R Z5794 u45 45) u107 107),Z1369,Z1369⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6810 u68 68),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3663,(R Z7852 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5345 u48 48) u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u88 Z1641 88),Z6052,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2658,(R Z7051 u52 52),Z2658,Z2658⟩,(R Z3931 u38 38)⟩,⟨⟨Z804,(R Z5476 u107 107),Z804,Z804⟩,⟨Z1846,Z6304,Z1846,Z1846⟩,⟨(R u121 Z2963 121),(R Z7256 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4972 u14 14) u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,Z5645,Z1121,Z1121⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6723 u68 68),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3446,(R Z7740 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z343 7),Z5245,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5830 u45 45),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2499,(R (R Z6847 u28 28) u68 68),Z2499,Z2499⟩,Z3753⟩,⟨⟨Z629,(R (R (R Z5369 u38 38) u90 90) u117 117),Z629,Z629⟩,⟨(R u65 Z1695 65),Z6124,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z7104,Z2735,Z2735⟩,(R Z4098 u14 14)⟩,⟨⟨(R u65 Z853 65),(R Z5513 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6368,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z3048 121),Z7337,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4590 u45 45) u107 107)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R (R Z5004 u14 14) u38 38) u45 45),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1172 71),(R Z5685 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,(R Z6747 u68 68),Z2204,Z2204⟩,⟨Z3530,(R (R Z7764 u28 28) u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5281 u107 107) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1498 u94 94),(R Z5962 u68 68),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6870 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3809⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5404 u90 90) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1759 u106 106),Z6184,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u63 Z2839 63),Z7155,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4254 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5540 u38 38),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1960,Z6448,Z1960,Z1960⟩,⟨Z3117,(R Z7450 u28 28),Z3117,Z3117⟩,(R Z4654 u48 48)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5038 u14 14) u48 48) u117 117),Z287,Z287⟩,⟨(R u121 Z1276 121),(R (R (R Z5728 u38 38) u45 45) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,(R Z6780 u68 68),Z2285,Z2285⟩,⟨Z3596,(R Z7810 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z493,(R (R Z5319 u45 45) u90 90),Z493,Z493⟩,⟨Z1590,(R Z6000 u68 68),Z1590,Z1590⟩,⟨Z2612,Z6975,Z2612,Z2612⟩,Z3860⟩,⟨⟨(R u71 Z740 71),Z5438,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1816 u107 107),Z6240,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2947 57),(R Z7205 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4379 u38 38)⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5582 u117 117),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z6566 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7561,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R Z4921 u14 14) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4931 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z5593,Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z6584,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3306 126),(R Z7589 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z293,(R (R Z5047 u14 14) u117 117),Z293,Z293⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5736 u38 38) u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6789 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3614,(R Z7817 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z519,(R Z5328 u90 90),Z519,Z519⟩,⟨(R Z1604 u127 127),(R Z6014 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2634 u52 52),(R Z6994 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3866⟩,⟨⟨(R u71 Z749 71),(R Z5446 u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z6264,Z1822,Z1822⟩,⟨(R u121 Z2952 121),Z7222,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4954 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5626 u45 45),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2058,Z6672,Z2058,Z2058⟩,⟨Z3384,(R Z7630 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R Z5218 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1377,(R Z5802 u107 107),Z1377,Z1377⟩,⟨(R Z2451 u127 127),(R Z6821 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3696⟩,⟨⟨(R u12 Z564 12),(R (R Z5352 u38 38) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u88 Z1652 88),Z6076,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2664,(R Z7080 u52 52),Z2664,Z2664⟩,(R (R Z4060 u14 14) u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R Z5484 u45 45) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,Z6324,Z1855,Z1855⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7270 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4983 u14 14) u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R Z5658 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z6734 u68 68),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3501,(R Z7747 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z369 71),Z5252,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5843 u48 48) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2504 u110 110),(R Z6856 u68 68),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3778⟩,⟨⟨Z646,(R (R (R Z5386 u90 90) u107 107) u117 117),Z646,Z646⟩,⟨(R u65 Z1704 65),Z6144,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2815 126),(R Z7130 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4191 u90 90)⟩,⟨⟨Z871,(R Z5523 u107 107),Z871,Z871⟩,⟨Z1908,Z6400,Z1908,Z1908⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7406,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5010 u14 14) u38 38),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5696,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2213,(R (R Z6754 u28 28) u68 68),Z2213,Z2213⟩,⟨Z3566,Z7771,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z431 65),(R Z5290 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),(R Z5972 u68 68),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6879 u52 52) u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3829⟩,⟨⟨(R u7 Z713 7),Z5419,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7168 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4297 u90 90) u117 117)⟩,⟨⟨(R u20 Z924 20),(R Z5560 u45 45),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1971 u110 110),Z6476,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3123,(R Z7522 u28 28),Z3123,Z3123⟩,(R Z4666 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4937 u14 14) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,(R (R Z5600 u38 38) u45 45),Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z6598,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R Z7593 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z298,(R Z5194 u90 90),Z298,Z298⟩,⟨Z1341,(R (R Z5743 u38 38) u117 117),Z1341,Z1341⟩,⟨Z2339,(R (R Z6796 u28 28) u68 68),Z2339,Z2339⟩,⟨Z3619,Z7827,Z3619,Z3619⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5334 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6024 u52 52) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z7039,Z2643,Z2643⟩,Z3881⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z5452,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1829,Z6280,Z1829,Z1829⟩,⟨(R u121 Z2956 121),(R Z7248 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4427 u38 38)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4959 u14 14) u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1105 88),(R Z5632 u48 48),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2071,Z6700,Z2071,Z2071⟩,⟨Z3390,Z7662,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z333 71),Z5229,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,(R (R Z5817 u45 45) u48 48),Z1390,Z1390⟩,⟨Z2486,(R (R Z6840 u28 28) u68 68),Z2486,Z2486⟩,Z3715⟩,⟨⟨Z599,(R Z5357 u90 90),Z599,Z599⟩,⟨(R u1 Z1666 1),Z6100,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2700,Z7091,Z2700,Z2700⟩,(R Z4068 u14 14)⟩,⟨⟨(R u1 Z827 1),(R Z5492 u48 48),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1865,Z6336,Z1865,Z1865⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7285 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4519 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4991 u14 14) u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5673 u48 48) u107 107),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u42 Z2151 42),(R Z6740 u68 68),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3510,(R (R Z7752 u28 28) u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5259 u38 38) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,Z5855,Z1484,Z1484⟩,⟨(R u57 Z2512 57),(R (R Z6861 u52 52) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩,⟨⟨Z651,(R (R Z5392 u45 45) u90 90),Z651,Z651⟩,⟨(R u42 Z1732 42),(R Z6162 u52 52),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2825,Z7141,Z2825,Z2825⟩,Z4208⟩,⟨⟨Z882,Z5527,Z882,Z882⟩,⟨(R Z1922 u117 117),Z6416,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3104,Z7418,Z3104,Z3104⟩,(R Z4627 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R Z5719 u38 38) u107 107),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z6758 u68 68),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z3572,(R Z7780 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u42 (R u12 Z456 12) 42),(R Z5296 u48 48),(R u42 (R u12 Z456 12) 42),(R u42 (R u12 Z456 12) 42)⟩,⟨(R u63 Z1572 63),(R Z5980 u68 68),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2598,Z6920,Z2598,Z2598⟩,Z3835⟩,⟨⟨(R u7 Z720 7),Z5426,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z6216,Z1788,Z1788⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),Z7176,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,(R Z4307 u90 90)⟩,⟨⟨Z958,(R Z5566 u48 48),Z958,Z958⟩,⟨(R Z1976 u110 110),(R Z6536 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3197 126),(R Z7528 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),(R Z5606 u38 38),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z6632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3337,Z7605,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5200 u45 45) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R Z5790 u45 45) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u110 110),(R Z6802 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3651,Z7843,Z3651,Z3651⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5341 u38 38) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1638,Z6040,Z1638,Z1638⟩,⟨Z2647,Z7046,Z2647,Z2647⟩,Z3885⟩,⟨⟨Z798,(R (R Z5460 u38 38) u117 117),Z798,Z798⟩,⟨(R Z1843 u52 52),Z6294,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2960 121),(R Z7253 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4968 u14 14) u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1114 88),(R Z5639 u117 117),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2081 u120 120),(R Z6712 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3437,(R Z7734 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z338 7),(R Z5239 u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R (R Z5824 u45 45) u117 117),Z1427,Z1427⟩,⟨Z2490,(R (R Z6844 u28 28) u68 68),Z2490,Z2490⟩,Z3721⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5365 u38 38) u45 45) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1689 65),Z6110,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2716 u84 84),Z7100,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R Z4086 u14 14) u107 107)⟩,⟨⟨(R u65 Z847 65),Z5509,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1869 u68 68),Z6356,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4539 u38 38) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4997 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5678 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z6744 u68 68),Z2196,Z2196⟩,⟨Z3524,(R (R Z7761 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5277 u45 45) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u94 94),(R Z5956 u68 68),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2541 121),(R Z6866 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩,⟨⟨Z689,(R (R (R Z5399 u48 48) u90 90) u117 117),Z689,Z689⟩,⟨Z1750,Z6176,Z1750,Z1750⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7149,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4235⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5536 u38 38),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,Z6432,Z1954,Z1954⟩,⟨Z3114,(R Z7446 u28 28),Z3114,Z3114⟩,(R Z4643 u45 45)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5034 u14 14) u45 45),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z5725 u38 38) u45 45) u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R Z6762 u52 52) u68 68),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z3591,Z7803,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5308 u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1582,(R (R Z5992 u28 28) u68 68),Z1582,Z1582⟩,⟨Z2608,(R Z6961 u28 28),Z2608,Z2608⟩,Z3854⟩,⟨⟨(R u71 Z733 71),(R Z5434 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1813 u107 107),(R Z6226 u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2941 57),Z7198,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4342 u48 48)⟩,⟨⟨(R Z967 u84 84),Z5575,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),(R Z6554 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7548,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,(R Z4713 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4946 u14 14) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5620 u107 107),Z1076,Z1076⟩,⟨(R u56 Z2036 56),Z6652,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3375,Z7623,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z325 71),Z5210,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,(R (R Z5796 u48 48) u107 107),Z1370,Z1370⟩,⟨Z2429,(R Z6811 u68 68),Z2429,Z2429⟩,Z3668⟩,⟨⟨(R u12 Z555 12),(R Z5346 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1642,Z6056,Z1642,Z1642⟩,⟨Z2660,(R Z7072 u28 28),Z2660,Z2660⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z805 u76 76),(R Z5479 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1847,(R Z6310 u28 28),Z1847,Z1847⟩,⟨(R u121 Z2964 121),Z7258,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4479 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4973 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z5648 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6729 u52 52) u68 68),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3447,(R Z7741 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z362 71),(R Z5247 u38 38),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5833 u45 45) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2500,(R Z6848 u68 68),Z2500,Z2500⟩,Z3756⟩,⟨⟨Z631,(R (R Z5371 u38 38) u90 90),Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z6130 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7105 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4099 u14 14)⟩,⟨⟨(R u65 Z854 65),(R Z5514 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1895 u38 38) u45 45),Z6376,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z3059 121),Z7338,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4594 u48 48) u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z5005 u14 14) u38 38) u48 48),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1174 71),(R Z5687 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z6749 u68 68),Z2207,Z2207⟩,⟨Z3531,(R Z7765 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z424 65),(R Z5283 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5964 u68 68),Z1553,Z1553⟩,⟨(R Z2556 u117 117),(R Z6874 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3823⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5406 u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1760 u106 106),Z6188,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 Z2840 63),(R Z7156 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4266 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5551 u45 45) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1962,(R Z6456 u28 28),Z1962,Z1962⟩,⟨Z3118,(R Z7452 u28 28),Z3118,Z3118⟩,(R Z4655 u48 48)⟩⟩,⟨⟨⟨Z288,(R (R Z5040 u14 14) u48 48),Z288,Z288⟩,⟨(R u121 Z1277 121),(R (R Z5730 u38 38) u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6783 u28 28) u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3609,Z7811,Z3609,Z3609⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5320 u48 48) u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1591,(R Z6002 u68 68),Z1591,Z1591⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u71 Z742 71),(R Z5439 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),Z6244,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7210,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4380 u38 38)⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z5587 u38 38),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z6568 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7562 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4925 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29150 ok29150)
