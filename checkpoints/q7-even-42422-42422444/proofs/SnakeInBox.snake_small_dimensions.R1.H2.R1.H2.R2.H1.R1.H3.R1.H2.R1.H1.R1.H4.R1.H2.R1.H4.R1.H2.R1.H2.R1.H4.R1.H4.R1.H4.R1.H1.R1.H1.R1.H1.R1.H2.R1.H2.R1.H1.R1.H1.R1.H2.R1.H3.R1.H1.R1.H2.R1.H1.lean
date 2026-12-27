import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s40139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 6124985642184786214924) (lf 57349)) (node (lf 8338730055520019054755) (lf 85765799706652) (lf 107764488273988) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 900819985864540214) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638249672) (lf 1130507970409906202) (lf 15638249672) (lf 15638249672))) (node (node (lf 109960357789828) (lf 954848891969896476) (lf 6493992585651732906004) (lf 109960357789828)) (node (lf 26941055131661) (lf 94561490010152) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 1035947767908483130) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 134702523875376) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 9328607284) (lf 882787995034877974) (lf 11879456909)) (node (lf 3959857203) (lf 112156897542184) (lf 3959857203) (lf 3959857203)) (node (lf 14967005335) (lf 1035951066443448416) (lf 14967005335) (lf 14967005335)) (node (lf 3293443) (lf 138002265997386) (lf 3293443) (lf 3293443))) (node (node (lf 711654513434574986) (lf 1035933476740448320) (lf 792724798580326438) (lf 711654513434574986)) (node (lf 106115691372719) (lf 981879283881033772) (lf 106115691372719) (lf 106115691372719)) (node (lf 1153045214564942032) (lf 1130500272888872972) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 7010501413119470108680) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3482023) (lf 7674521151578461880332) (lf 1138823)) (node (lf 94569074278532) (lf 8486322014807327686684) (lf 936853182003937342) (lf 94569074278532)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 1130507971080994852) (lf 7449960495) (lf 7449960495))) (node (node (lf 80999653353768227677749252) (lf 94567328481320) (lf 8191102047635353419796) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 112155286732840) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 954868680830386240) (lf 16040730831) (lf 16040730831)) (node (lf 2023607) (lf 134702926594110) (lf 2023607) (lf 2023607))) (node (node (lf 14161207443) (lf 9328951348) (lf 765696604954247194) (lf 14161207443)) (node (lf 65425170161703) (lf 1035951066443415592) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901705) (lf 16845283398) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 1130534363923857512) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 119853479051275) (lf 909818390100131878) (lf 990878240020267148)) (node (lf 106115557171377) (lf 109955995090996) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604255219359170596) (lf 1103472078591655956) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3473729) (lf 8560036922513145774088) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 6272640659568023879692) (lf 1409392645)) (node (lf 1035923583015338118) (lf 864776897073512476) (lf 127550328864838) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 8486511180285328752694) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317522337872) (lf 134702523793446) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 253959) (lf 123151745089547) (lf 882786895523250196) (lf 253959)) (node (lf 7449468967) (lf 1035927976698888232) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 9150503904843137646664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056413) (lf 1130514569895690302) (lf 2056413) (lf 2056413))) (node (node (lf 954848892909928580) (lf 1035927979182309430) (lf 6494019616045590200356) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 94564711301164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1103475376321282056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 6124985639985762959368) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 136348770959460) (lf 999900283755282474) (lf 10671579287)) (node (lf 14161584323) (lf 918844280247222324) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 1130517865612050452) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260747) (lf 101164197281800) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 85764591550471) (lf 6272568606372032331796) (lf 1105927)) (node (lf 1400875) (lf 8486457122796149047324) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 918844280247222330) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1103512761730449446) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 864785690750451723) (lf 828752501456273430) (lf 1433759)) (node (lf 3288703017) (lf 1008911876090232872) (lf 3288703017) (lf 3288703017)) (node (lf 1728707) (lf 9150593979034708475980) (lf 1728707) (lf 1728707)) (node (lf 7449862207) (lf 1103509465208782916) (lf 7449862207) (lf 7449862207))) (node (node (lf 5972860937) (lf 123151745236999) (lf 909828290805055524) (lf 5972860937)) (node (lf 1414164371814563866) (lf 864785693166534700) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087583) (lf 134699301928968) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 7231799291609604079624) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207314882576) (lf 1008892084880736284) (lf 96762929397808) (lf 10625756967207314882576)) (node (lf 117111478853765) (lf 116555346772020) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032807) (lf 1130511268676403222) (lf 8121032807) (lf 8121032807)) (node (lf 3473755) (lf 74772696842248) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548871) (lf 3539303) (lf 7010429357724455305228) (lf 548871)) (node (lf 29140078370853) (lf 981870486713958428) (lf 127555697705030) (lf 29140078370853)) (node (lf 57729796874311) (lf 1008906378532044854) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076604459) (lf 1130517866014703642) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 981870490002604060) (lf 738671707447132180) (lf 106507)) (node (lf 1351106279510458380) (lf 918828887084204072) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 123152416636986) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 1130511270421233712) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 109960223064116) (lf 936831191234428950) (lf 14027202705)) (node (lf 3959840803) (lf 981901273039798312) (lf 3959840803) (lf 3959840803)) (node (lf 16510501014) (lf 1117015860944126048) (lf 16510501014) (lf 16510501014)) (node (lf 3449251) (lf 1130534361910591562) (lf 3449251) (lf 3449251))) (node (node (lf 981871590588432522) (lf 1008918476045942860) (lf 882806693175001126) (lf 981871590588432522)) (node (lf 105565935550622) (lf 94565114347564) (lf 105565935550622) (lf 105565935550622)) (node (lf 140752589668560) (lf 134699570216972) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522871) (lf 8191093033839028895752) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3473779) (lf 6272586616372495335436) (lf 1204363)) (node (lf 56628540153895) (lf 900805692213379100) (lf 1044942872669372484) (lf 56628540153895)) (node (lf 114912455598217) (lf 918834386253217846) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960551) (lf 1130514568150859812) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293082253) (lf 100064618266664) (lf 828759098391920660) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 6711312424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065200842) (lf 8486484164185122619456) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1693419988264583256) (lf 16845832262) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1946329107) (lf 136348502523956) (lf 101165405241370) (lf 1946329107)) (node (lf 11437512780695877238806) (lf 7114358824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 138004682154094) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 6051162634893771505672) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651824268) (lf 1117012563415990362) (lf 8560226090190170095654) (lf 990895282651824268)) (node (lf 1153027620231151800) (lf 126450682773556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1130496974890811412) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 765686709349597192) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 7010528436916257636364) (lf 4630683653)) (node (lf 26940786663461) (lf 7822320292945868685340) (lf 1044949469739286608) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 100062672486454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958563) (lf 1130511269750145062) (lf 958563) (lf 958563))) (node (node (lf 81605370723245044590002182) (lf 126452897726504) (lf 81369766608916) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 109955995090984) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 9150566955237920948296) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105565) (lf 138001460691006) (lf 2105565) (lf 2105565))) (node (node (lf 10671546515) (lf 100064887128118) (lf 7674611236765148987428) (lf 10671546515)) (node (lf 12886417590) (lf 819749694074175532) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 134702523547656) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 7010429355525432049672) (lf 3178789) (lf 3178789))) (node (node (lf 14966579351) (lf 1117019160754192486) (lf 936842186887659562) (lf 14966579351)) (node (lf 1017928978064244931) (lf 109958276907060) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407143526567) (lf 1130531059751780372) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 855758700689211400) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 774704900767711243) (lf 675621313871790100) (lf 581639)) (node (lf 58827831861283) (lf 8486484144393913319452) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082885) (lf 1117002666804314170) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 138001058709546) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 954857688331354156) (lf 828753600967917590) (lf 1187857)) (node (lf 4362477585) (lf 1116998268757737512) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 1008922871475208276) (lf 1744981) (lf 1744981)) (node (lf 210014103650366) (lf 134704133701702) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 32437539397651) (lf 7114014727) (lf 1071957877390688292) (lf 32437539397651)) (node (lf 12684992669) (lf 900814490185564204) (lf 12684992669) (lf 12684992669)) (node (lf 15101321423) (lf 1130531058946473992) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 675614716802023432) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 1116978477548240924) (lf 999895880608448560) (lf 2886000675)) (node (lf 918844288368394372) (lf 1117012562409111604) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032805) (lf 1130517865746268182) (lf 8121032805) (lf 8121032805)) (node (lf 3375457) (lf 7674755336560062316552) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 7674512144379207122956) (lf 548883)) (node (lf 55528894341157) (lf 85769020932124) (lf 114361558040656) (lf 55528894341157)) (node (lf 57729259986953) (lf 1116992771199549494) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545428901930) (lf 1130534358689366042) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1155211) (lf 1035913685531148316) (lf 6272640663966070390804) (lf 1155211)) (node (lf 97318390292621) (lf 94564711235624) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 126450951569466) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 1103496269726875696) (lf 974951) (lf 974951))) (node (node (lf 3422773267) (lf 116553870114827) (lf 936831191771381782) (lf 3422773267)) (node (lf 100067571941522) (lf 116555346772008) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769429) (lf 1117019159479009382) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 1103509466014089296) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 1008922873824018516) (lf 101166210547750) (lf 15944730714125)) (node (lf 1581121) (lf 954863182198259764) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1130517865075179532) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 6494001586253917896712) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3408249) (lf 693631313126834188) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1008892084880883740) (lf 8560226106682844512324) (lf 88859811120682653817520134)) (node (lf 114362699776136) (lf 954863183272247350) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407076245678) (lf 1130525563267301412) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552835717) (lf 105562444922920) (lf 855785094202769428) (lf 112711552835717)) (node (lf 3288719403) (lf 100059450884136) (lf 3288719403) (lf 3288719403)) (node (lf 5436448841) (lf 8486511185782886891584) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410315284712) (lf 16443179096) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5704687637) (lf 954863185621057590) (lf 6494001601647080685604) (lf 5704687637)) (node (lf 105015777091735) (lf 136347495776296) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224209946) (lf 1130484879457419272) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 7231754255613330292744) (lf 3293455) (lf 3293455))) (node (node (lf 516127) (lf 123154631311456) (lf 8560289140584953397286) (lf 516127)) (node (lf 1597507) (lf 918839882200645684) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 138001058529300) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 792708307113869320) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 7674728317161321299980) (lf 11074084997)) (node (lf 57727649128487) (lf 9150485866255372320796) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 918839882200645690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 1130514568285077542) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 9329000488) (lf 8560226080294565445652) (lf 1433745)) (node (lf 16040452267) (lf 6711361576) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 1035937872572366920) (lf 5704933395) (lf 5704933395)) (node (lf 2007229) (lf 1130534361105285182) (lf 2007229) (lf 2007229))) (node (node (lf 188437) (lf 105557411708939) (lf 792723699068698660) (lf 188437)) (node (lf 136352328261814) (lf 864785690750566444) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 1103489669972656136) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 666607517547266056) (lf 3227943) (lf 3227943))) (node (node (lf 532511) (lf 85765396955164) (lf 101166881636400) (lf 532511)) (node (lf 55530505183301) (lf 112156897542196) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071984270166999206) (lf 1130493676490096662) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391829) (lf 882780298453483528) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 85771235524636) (lf 828747003763834900) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 8486511165991677591580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 112157300195386) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056403) (lf 1130514568553513002) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 1008900883859898412) (lf 792716002487304214) (lf 5435957261)) (node (lf 864788446912544912) (lf 1008916274136809512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308434414017740820) (lf 116555346903124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303889002688) (lf 138003608223814) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738740763) (lf 136348502523962) (lf 8560226089090658467876) (lf 50031738740763)) (node (lf 4362592311) (lf 8043735273822407524396) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926708908190) (lf 1130484879725854732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 828747002958528520) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 7379472334386467536924) (lf 104465953243198) (lf 11476967587)) (node (lf 56630151028807) (lf 1117015860944044084) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738601) (lf 1130531059885998102) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490145) (lf 8781587002582412951560) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 8781316788803793485836) (lf 1138821)) (node (lf 94569074278532) (lf 7822239228152575868956) (lf 130854232637528) (lf 94569074278532)) (node (lf 48933166948361) (lf 8265006136212335362102) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 1103478676735262756) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 7231871355800711905300) (lf 1155085)) (node (lf 130304007577765) (lf 100059182432296) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 8265060184905422045248) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 1130525564072607792) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 123154362794036) (lf 6493992588950267789338) (lf 12013707411)) (node (lf 1387172460461588500) (lf 1035947767908483112) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901717) (lf 137999716098084) (lf 8120901717) (lf 8120901717)) (node (lf 3293449) (lf 134706147213400) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 116557561544788) (lf 7674728331454972461094) (lf 103914386186389)) (node (lf 106115691421873) (lf 1035927976698888244) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 1130534357749841932) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7453232278088559411208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3506553) (lf 8781343810401557757964) (lf 872488965)) (node (lf 127005338427555) (lf 7379562406379015110684) (lf 114355115524166) (lf 127005338427555)) (node (lf 1663051) (lf 8486484158687564480566) (lf 1663051) (lf 1663051)) (node (lf 7449944145) (lf 1103475378334548006) (lf 7449944145) (lf 7449944145))) (node (node (lf 7527046280383705464964) (lf 116553870016519) (lf 999900282278887444) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 954863182198259752) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1035933474525855808) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056411) (lf 138004280049768) (lf 2056411) (lf 2056411))) (node (node (lf 85771907383428) (lf 1008906381418037302) (lf 747687704002871332) (lf 85771907383428)) (node (lf 100617327796375) (lf 900814488306352172) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 1103472077786349576) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 630578720528236552) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 126450683117579) (lf 7231916403891613597738) (lf 6375596059)) (node (lf 5570617411) (lf 105559827677236) (lf 5570617411) (lf 5570617411)) (node (lf 65427854647335) (lf 134700107087892) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424585) (lf 882806691161735176) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 999876089399148556) (lf 13221601413)) (node (lf 57727112224777) (lf 9150503880653881835548) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 105559827677242) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 137999850078246) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 94567060111404) (lf 6272586621870053474326) (lf 1695883)) (node (lf 8781505959783715651750) (lf 900825483422728232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 9445858999802391134396) (lf 1130517868833275972) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 729111) (lf 116553870163979) (lf 8560081973902582349860) (lf 729111)) (node (lf 34638576050203) (lf 94565114003500) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1103492968507588616) (lf 14832738461) (lf 14832738461)) (node (lf 3408169) (lf 6124994647185017716744) (lf 3408169) (lf 3408169))) (node (node (lf 6510092317) (lf 900805692213231644) (lf 8191210149419573297200) (lf 6510092317)) (node (lf 97926681079912863791333380) (lf 981901273039798324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1130500273559961622) (lf 1908841) (lf 1908841)) (node (lf 3178841) (lf 8560172030501967134728) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760605864921497911300) (lf 85765799510027) (lf 7674539170375017906196) (lf 79791760605864921497911300)) (node (lf 94569476931722) (lf 85769021325340) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724033677) (lf 116555346772026) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 1103509463463952426) (lf 1728691) (lf 1728691))) (node (node (lf 401425) (lf 1116987274648551468) (lf 936849887629803542) (lf 401425)) (node (lf 105564995960976) (lf 1117002666804314152) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098999269653364884) (lf 9150593986731289870426) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3219847) (lf 138004682096710) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 1008911876090232843) (lf 8560289139485441769508) (lf 85232590957989897477251082)) (node (lf 4228341807) (lf 9150539918246993887276) (lf 4228341807) (lf 4228341807)) (node (lf 6510288977) (lf 1103473177566429196) (lf 6510288977) (lf 6510288977)) (node (lf 3391797) (lf 6125057697579801018376) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 774704904525938716) (lf 1044939579503476798) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 126450951569460) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047028777) (lf 765696606900404250) (lf 7047028777) (lf 7047028777)) (node (lf 3424613) (lf 8781695088973470040072) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 6272559594774731063308) (lf 155653)) (node (lf 1351717) (lf 864776894657495068) (lf 1044942878038360132) (lf 1351717)) (node (lf 57729259987013) (lf 918834384642457654) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093896) (lf 1130511268944838682) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 109960827576454) (lf 954848888546885643) (lf 828752501322055700) (lf 109960827576454)) (node (lf 24741897609229) (lf 819749693805658152) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 119853881704506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 138001058758704) (lf 958517) (lf 958517))) (node (node (lf 14026940557) (lf 105557411659783) (lf 7453367393773962166294) (lf 14026940557)) (node (lf 3557187619) (lf 1035940071326973992) (lf 3557187619) (lf 3557187619)) (node (lf 16510599378) (lf 123152416669792) (lf 16510599378) (lf 16510599378)) (node (lf 3318163) (lf 1130525565817438282) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 1116998269764829248) (lf 792724799788285990) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 1008900881242652716) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958095056) (lf 134702523580428) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359031) (lf 738665110377365512) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3539313) (lf 675616915825278988) (lf 1204359)) (node (lf 11544076420) (lf 819740901202378780) (lf 936856480001867844) (lf 11544076420)) (node (lf 57730333745161) (lf 900819987743703094) (lf 57730333745161) (lf 57730333745161)) (node (lf 909415) (lf 1103489671851704356) (lf 909415) (lf 909415))) (node (node (lf 81000833945388945089052676) (lf 9060122664) (lf 6494019607249497178132) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 116553870114856) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 9150539929242110165056) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 138001461477438) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 126452897726516) (lf 792718202718519322) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 123152416636968) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691900407449987481672) (lf 138002266234954) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260685) (lf 5460866824533992112136) (lf 3260685) (lf 3260685))) (node (node (lf 990895282651873428) (lf 119853881704455) (lf 8560199068592405823526) (lf 990895282651873428)) (node (lf 141300197695665) (lf 116553870164020) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678058756990325784612) (lf 1130493676355878932) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 8781397851398063046664) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 828753600296828940) (lf 2483134469)) (node (lf 1035927981061849222) (lf 8486367050803601473564) (lf 8560226109981379395658) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1008906379203444790) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317522337840) (lf 138001058676774) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 385055) (lf 9060515880) (lf 7674728321559367811092) (lf 385055)) (node (lf 7449600047) (lf 100062672109608) (lf 7449600047) (lf 7449600047)) (node (lf 8265082710607389065360) (lf 954873078876897352) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056381) (lf 1103496270666399806) (lf 2056381) (lf 2056381))) (node (node (lf 116558702747780) (lf 100062672109575) (lf 828755800930730020) (lf 116558702747780)) (node (lf 9076626847213796245654) (lf 1035922479140732972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 1130496974085505032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 6272559592575707807752) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 126450951569419) (lf 1044936280029069354) (lf 12819095707)) (node (lf 15235326147) (lf 954873077803057204) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 137998642118676) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375437) (lf 999900281473581064) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 85764591550475) (lf 6493929535256949604372) (lf 73735)) (node (lf 58827831877675) (lf 9150539909450900865052) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 981894675969933370) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 1130534359494672422) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 900814492802809900) (lf 738672808166719510) (lf 1695903)) (node (lf 4362477613) (lf 105559827677224) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 112157300392012) (lf 1728659) (lf 1728659)) (node (lf 210014640652382) (lf 1103512763743715396) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 729097) (lf 123154631229498) (lf 101166076330020) (lf 729097)) (node (lf 1414162721943142426) (lf 864785693569187884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393756454942) (lf 137997836812296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 675614715594063880) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 85768618180636) (lf 999895880608301104) (lf 1335331)) (node (lf 117111747289221) (lf 1117009263874179124) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274569) (lf 137998776188950) (lf 7047274569) (lf 7047274569)) (node (lf 3490139) (lf 999873890375745544) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 7231790286609372577804) (lf 286731)) (node (lf 55528357437477) (lf 1008892084880834588) (lf 130854232637510) (lf 55528357437477)) (node (lf 44535120453641) (lf 100062269489206) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 137999044771866) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 221195) (lf 1008892084880637963) (lf 7674584206371291693076) (lf 221195)) (node (lf 1351104630041640972) (lf 954857684640038952) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 1117015860944044090) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 134701986136112) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 109960491499572) (lf 82469278236694) (lf 1204243)) (node (lf 3959840787) (lf 1008922871206674472) (lf 3959840787) (lf 3959840787)) (node (lf 16510599318) (lf 126450951569508) (lf 16510599318) (lf 16510599318)) (node (lf 3482023) (lf 134704133767248) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 112157300195339) (lf 101166210400294) (lf 1286173)) (node (lf 105565935485086) (lf 1116987273641754668) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589652176) (lf 137998105100300) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359035) (lf 8560027915313891016712) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3506547) (lf 828747003226963980) (lf 1335435)) (node (lf 56628540137507) (lf 918820090991296540) (lf 1071964470836248644) (lf 56628540137507)) (node (lf 128106595131529) (lf 8486421108292781178934) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 1103496268921569316) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479126669) (lf 9328607272) (lf 7231916391796985692180) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 126450682724392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 981890278997311552) (lf 1712209) (lf 1712209)) (node (lf 1693419988130267224) (lf 138002266783818) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 29139004465171) (lf 136347495333899) (lf 84668301492250) (lf 29139004465171)) (node (lf 11437512784544503480342) (lf 136347495727144) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 50033349713947) (lf 1103458883646619656) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 6124949611188743929864) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1117012563684425818) (lf 999890383050309670) (lf 1302559)) (node (lf 1153027620231151792) (lf 7114014772) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029942616135) (lf 1103478675661520916) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 828759097586614280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 828759097855049740) (lf 4630814725)) (node (lf 22542605918217) (lf 8043681221830785957916) (lf 8781695128555888640080) (lf 22542605918217)) (node (lf 113813212455107) (lf 1116992771199893558) (lf 113813212455107) (lf 113813212455107)) (node (lf 958547) (lf 134701315047462) (lf 958547) (lf 958547))) (node (node (lf 1187979) (lf 126450682626059) (lf 909808494495481876) (lf 1187979)) (node (lf 16040468655) (lf 116553870164008) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229187940496) (lf 1008916274405441608) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105533) (lf 1130525565012131902) (lf 2105533) (lf 2105533))) (node (node (lf 12282159251) (lf 1116992772206690358) (lf 828759099465662500) (lf 12282159251)) (node (lf 136352328261814) (lf 819749696892747820) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 138001058430984) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 7231790284410349322248) (lf 3195173) (lf 3195173))) (node (node (lf 14966841503) (lf 136347495776267) (lf 855785096081817648) (lf 14966841503)) (node (lf 1613893) (lf 1117002666804314164) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 1130534358286712852) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 7453340364479616499720) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 774704907143184412) (lf 8191029990041315360788) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 981870487788011548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 1008918473160097850) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023635) (lf 1130507971483648042) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 981879282806915079) (lf 747680007421476886) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 918844280247222312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972369477) (lf 8486511196778003169364) (lf 48933972369477) (lf 48933972369477)) (node (lf 17249018081) (lf 138002668585030) (lf 17249018081) (lf 17249018081))) (node (node (lf 50029725442067) (lf 9060565050) (lf 855774095059959844) (lf 50029725442067)) (node (lf 1564735) (lf 9150485875051465343020) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1103512759717183496) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 8191029983444245594120) (lf 3522861) (lf 3522861))) (node (node (lf 3422904355) (lf 774704901304713244) (lf 1044931877553242160) (lf 3422904355)) (node (lf 954873085387358340) (lf 123152013983796) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258185) (lf 137998776336406) (lf 7047258185) (lf 7047258185)) (node (lf 3408225) (lf 909801897425715208) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 666609716570521612) (lf 548899)) (node (lf 55528894275589) (lf 1116978477548339228) (lf 1044949475108126800) (lf 55528894275589)) (node (lf 48933703852101) (lf 7379562420672666271798) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 1103473179177041956) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1269899) (lf 85769020735495) (lf 6494001592850987663380) (lf 1269899)) (node (lf 95119232770189) (lf 1035922479140667432) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 8043681241621995257920) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 1130517867491098672) (lf 974903) (lf 974903))) (node (node (lf 5570256915) (lf 116557561364532) (lf 8560226081394077073430) (lf 5570256915)) (node (lf 1387172460461703204) (lf 1117009263874179112) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510288981) (lf 137997837049864) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 1103512764549021776) (lf 3178761) (lf 3178761))) (node (node (lf 1946329101) (lf 116557561495636) (lf 999900283486847014) (lf 1946329101)) (node (lf 4362592305) (lf 981884780365135924) (lf 4362592305) (lf 4362592305)) (node (lf 6778806339) (lf 1130525561656688652) (lf 6778806339) (lf 6778806339)) (node (lf 3506491) (lf 828753600028393480) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3424633) (lf 7453178237092054122508) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 85768618328092) (lf 999906875724726340) (lf 88859811120685952419553286)) (node (lf 1044949476249731208) (lf 954863183674900534) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040706222) (lf 1103509463061299236) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552966797) (lf 109960223064104) (lf 101165002440724) (lf 112711552966797)) (node (lf 3288719399) (lf 864791188308672552) (lf 3288719399) (lf 3288719399)) (node (lf 6510223437) (lf 9150593972437638709312) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812360888) (lf 16845832280) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801187861) (lf 954863185889493046) (lf 828753601907441700) (lf 46732801187861)) (node (lf 135802505339063) (lf 819749693805723692) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558295504352788506) (lf 1103464381204840456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 630578719320277000) (lf 3326223) (lf 3326223))) (node (node (lf 778271) (lf 1117015861950873696) (lf 8781695105466144456742) (lf 778271)) (node (lf 4765294659) (lf 954868679756480564) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 1130507970007253012) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 8560081958509419560968) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 882782498684698636) (lf 13221568645)) (node (lf 57727112241161) (lf 8265060165114212745244) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 954868679756480570) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 1103496269055787046) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 136347495235591) (lf 999880487445659668) (lf 1695889)) (node (lf 12819226791) (lf 126450682773544) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 9150620998433449492552) (lf 6107586627) (lf 6107586627)) (node (lf 1941725) (lf 134703328313412) (lf 1941725) (lf 1941725))) (node (node (lf 1543675913) (lf 105562444922938) (lf 7453277329477995986980) (lf 1543675913)) (node (lf 16644571321) (lf 900814488306401324) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 1130511267736879112) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 8191020976244990836744) (lf 3260711) (lf 3260711))) (node (node (lf 237585) (lf 819740897712603164) (lf 999900284157935664) (lf 237585)) (node (lf 55531042054213) (lf 1035940071326974004) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108013067185963174) (lf 1103473178237517846) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424597) (lf 7453367386077380771848) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40134925950981) (lf 819740903416971292) (lf 7010456383720266088468) (lf 40134925950981)) (node (lf 783720904639398026) (lf 1008892085552283676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 1117004865827602490) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 1130517867088445482) (lf 2056371) (lf 2056371))) (node (node (lf 139273) (lf 94567060504620) (lf 7674638250666331865110) (lf 139273)) (node (lf 105564995961004) (lf 109957874253864) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486509076) (lf 1117009263874310228) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162371) (lf 134705744511046) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 136348770959418) (lf 999889283538681892) (lf 50031738707987)) (node (lf 4362592303) (lf 8265096202707324796972) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130485979237498892) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 693629114103578632) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 7822194192156302082076) (lf 936853188446388286) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 126450683117620) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731139051561) (lf 1130534358420930582) (lf 57731139051561) (lf 57731139051561)) (node (lf 3514795) (lf 1044909887320686600) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 6493929530858903093260) (lf 1204357)) (node (lf 11544076450) (lf 8043600157037493141532) (lf 1044957171689521246) (lf 11544076450)) (node (lf 57729259970569) (lf 864791190724673590) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960551) (lf 1130500274499485732) (lf 7449960551) (lf 7449960551))) (node (node (lf 24740957921293) (lf 94560953106439) (lf 747678906701889556) (lf 24740957921293)) (node (lf 103915728511117) (lf 3892740136) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 918839883811356736) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 1103509463866605616) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 123154631229492) (lf 738675007189975066) (lf 14161191059)) (node (lf 1499191) (lf 119853881704488) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 138000118751274) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 138004682096728) (lf 3326217) (lf 3326217))) (node (node (lf 103914386137229) (lf 1117009264881107028) (lf 882796792335859750) (lf 103914386137229)) (node (lf 106115691389105) (lf 100062672109620) (lf 106115691389105) (lf 106115691389105)) (node (lf 126459072495778) (lf 1103464382010146836) (lf 126459072495778) (lf 126459072495778)) (node (lf 3375425) (lf 7674593206973476683784) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 6493992581253686394892) (lf 1409359877)) (node (lf 127005875298467) (lf 7822284264148849655836) (lf 999913472794427462) (lf 127005875298467)) (node (lf 50032947060803) (lf 981884781439172662) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449944113) (lf 1130496976098770982) (lf 7449944113) (lf 7449944113))) (node (node (lf 7527046286980976582794) (lf 116557292929064) (lf 1044936278552674324) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 981884780365135912) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 1116998268758081600) (lf 123709085556937) (lf 123709085556937)) (node (lf 3113076) (lf 138004682702958) (lf 3113076) (lf 3113076))) (node (node (lf 954848892909928580) (lf 100064618643510) (lf 8191102056431446442020) (lf 954848892909928580)) (node (lf 105015642742935) (lf 954857684640104492) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 1130493675550572552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 5534689829625983565832) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 126453166162020) (lf 7674638261661448142890) (lf 4228112407)) (node (lf 5570650179) (lf 1035933474257109044) (lf 5570650179) (lf 5570650179)) (node (lf 108203214782563847118798918) (lf 137998641971220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490121) (lf 101164197134344) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 5682272796012252938260) (lf 11074183301)) (node (lf 57727649128457) (lf 8043735265026314502172) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1035933474257109050) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 1130525563401519142) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302663) (lf 94561490010123) (lf 828747003898052630) (lf 1302663)) (node (lf 1450033) (lf 918839882200645672) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 8265123241897275113548) (lf 14295916739) (lf 14295916739)) (node (lf 7986864223) (lf 134703328460868) (lf 7986864223) (lf 7986864223))) (node (node (lf 5972877321) (lf 119855827861562) (lf 8781442902787499622436) (lf 5972877321)) (node (lf 32439015923739) (lf 1116987273641410604) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1130514566271811592) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 6493929528659879837704) (lf 3457321) (lf 3457321))) (node (node (lf 532497) (lf 918820090991149084) (lf 7674728336952530599984) (lf 532497)) (node (lf 117111478853827) (lf 1008922871206674484) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047274597) (lf 134702523662358) (lf 7047274597) (lf 7047274597)) (node (lf 3359067) (lf 8781532959386884407304) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79174032212100) (lf 85771235573788) (lf 693635712381304852) (lf 79174032212100)) (node (lf 95668988559498) (lf 1116978477548732444) (lf 95668988559498) (lf 95668988559498)) (node (lf 130306155323533) (lf 1117009263874179130) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056518695862450) (lf 1130531061228175402) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 663569) (lf 1116987274916986924) (lf 101165136805910) (lf 663569)) (node (lf 105564995944592) (lf 954875276826345512) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098995421161226388) (lf 119853881786458) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 1103496271471706186) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 105562176782400) (lf 8781695104366632828964) (lf 85232590957989897410068490)) (node (lf 4228341791) (lf 8265123224305089069100) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315920) (lf 1130494775330652172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424565) (lf 6272631650169745866760) (lf 3424565) (lf 3424565))) (node (node (lf 15235080355) (lf 774704904928591900) (lf 1071961177267748926) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1117019159478976564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 1130496975293464602) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457381) (lf 5534689831825006821388) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 6493920523659648335884) (lf 286725)) (node (lf 29139809902627) (lf 900805692213329948) (lf 114361557975110) (lf 29139809902627)) (node (lf 40136939708425) (lf 954863182198292534) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644907208) (lf 137999044624410) (lf 16644907208) (lf 16644907208))) (node (node (lf 109960827576452) (lf 954848892238331932) (lf 7010501419716539875348) (lf 109960827576452)) (node (lf 26941055082509) (lf 94561892663336) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1117012562409111610) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 1130507971886301232) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 105557411659787) (lf 7674728322658879438870) (lf 11879456905)) (node (lf 3557187603) (lf 112157300195368) (lf 3557187603) (lf 3557187603)) (node (lf 14899888278) (lf 1117015860944076896) (lf 14899888278) (lf 14899888278)) (node (lf 3350935) (lf 1103509465611436106) (lf 3350935) (lf 3350935))) (node (node (lf 981871590655615114) (lf 109960223293512) (lf 8560081975002093977638) (lf 981871590655615114)) (node (lf 864796144030826654) (lf 9150593961442522431532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668572) (lf 1130507969470382092) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 7674584199774221926408) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3359091) (lf 6051225687487578062860) (lf 1335431)) (node (lf 1368103) (lf 9150404801462079504412) (lf 107758045675588) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 9150485880549023481910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 909391) (lf 134701180829732) (lf 909391) (lf 909391))) (node (node (lf 81000834017446539126980612) (lf 3489988619) (lf 828755799856988180) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 119852807651368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 8265123235300205346880) (lf 16040714443) (lf 16040714443)) (node (lf 13872496543863466164312) (lf 134703329247300) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161240211) (lf 126453166161972) (lf 909828290133966874) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1117015860944044072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 138002668888144) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 5534653800828964536328) (lf 3293453) (lf 3293453))) (node (node (lf 990895282651873420) (lf 119853881704459) (lf 8781559997477323096102) (lf 990895282651873420)) (node (lf 869299194305118384) (lf 123151745237044) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134604253569890156580) (lf 1103473178103300116) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3547567) (lf 7010528434717234380808) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 747674509863337996) (lf 4630618117)) (node (lf 1035927981531652230) (lf 864776897476165660) (lf 8781695125257353756746) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 9150593966940080570422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657385142991847472) (lf 1130507971215212582) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 647199) (lf 6711214091) (lf 882786896731209748) (lf 647199)) (node (lf 11879702699) (lf 1116992771199516712) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 9150539933640156676168) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105589) (lf 1130517868430622782) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 100064618692662) (lf 7010528450110397169700) (lf 1237015)) (node (lf 9076653868811560468630) (lf 94565113954348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1103478674856214536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178785) (lf 6493920521460625080328) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 126453166194790) (lf 8781505956480817807402) (lf 14966579355)) (node (lf 14161633475) (lf 1008916274136809524) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1130525562193559572) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 1044936277747367944) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 85771235426332) (lf 828744804740546580) (lf 188423)) (node (lf 32438747488291) (lf 8265123215508996046876) (lf 32438747488291) (lf 32438747488291)) (node (lf 1495239061920104460) (lf 109957874253882) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007219) (lf 1103478677137915946) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 918828891312324652) (lf 8560027923010472411158) (lf 1695919)) (node (lf 4362477609) (lf 1035933474257109032) (lf 4362477609) (lf 4362477609)) (node (lf 14698569923) (lf 1117004865827799116) (lf 14698569923) (lf 14698569923)) (node (lf 210014640652350) (lf 1130534361507938372) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269787) (lf 9328951354) (lf 999900283352629284) (lf 1269787)) (node (lf 12953559213) (lf 9150449846254446313516) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 1130525561388253192) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 7453160220494521352200) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 1035913683047612444) (lf 936845485422542896) (lf 2617548835)) (node (lf 954875284611965122) (lf 119853479051316) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7047274537) (lf 1130514567211335702) (lf 7047274537) (lf 7047274537)) (node (lf 3277151) (lf 1044909887320539144) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 666609715362562060) (lf 548875)) (node (lf 29139809902597) (lf 85768618278940) (lf 999910180299456586) (lf 29139809902597)) (node (lf 57730333745223) (lf 1035927976698921014) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545429098570) (lf 1130525562596212762) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 352267) (lf 85770967482396) (lf 738671708655091732) (lf 352267)) (node (lf 1351106279510409228) (lf 981879282806915112) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 7114358842) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 138000521019440) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 112155286732811) (lf 999881586957139990) (lf 1812111379)) (node (lf 12282388643) (lf 116554944118824) (lf 12282388643) (lf 12282388643)) (node (lf 135254830104726) (lf 1117019159478976612) (lf 135254830104726) (lf 135254830104726)) (node (lf 3514795) (lf 138002668650576) (lf 3514795) (lf 3514795))) (node (node (lf 1946378261) (lf 1117004867103031372) (lf 909828290939273254) (lf 1946378261)) (node (lf 864796144030826654) (lf 100059450884148) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 1130514566540247052) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 8781388844198808289288) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3252619) (lf 7010456379322219577356) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 954848888547131420) (lf 909834882774548548) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 918834386655871030) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040902862) (lf 1130517866685792292) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552868493) (lf 105562176487464) (lf 7674638249566820237332) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 7113965608) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 9150566950839874437184) (lf 5436465225) (lf 5436465225)) (node (lf 136905775456441) (lf 134704134553680) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3557007381) (lf 136348770959412) (lf 909811793030365210) (lf 3557007381)) (node (lf 101717107957911) (lf 126450951569448) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 1130480481410842632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 6272523563778688778248) (lf 3244303) (lf 3244303))) (node (node (lf 253979) (lf 123154362826848) (lf 1044926379995103270) (lf 253979)) (node (lf 1153027620231119024) (lf 136347495383092) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616103) (lf 1130500273425743892) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 7010555456314998652936) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 7010555458514021908492) (lf 9463472261)) (node (lf 57727112241189) (lf 8265042150715703230492) (lf 1071984262045827160) (lf 57727112241189)) (node (lf 120410282221763) (lf 1035927976967716918) (lf 120410282221763) (lf 120410282221763)) (node (lf 958515) (lf 137999849930790) (lf 958515) (lf 958515))) (node (node (lf 1187975) (lf 126453166161960) (lf 936830092259754004) (lf 1187975)) (node (lf 11745452199) (lf 119852807700520) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 9150593976835685220424) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 1103509464806129726) (lf 2007277) (lf 2007277))) (node (node (lf 12282224791) (lf 1116992772475125814) (lf 7010555471708161441828) (lf 12282224791)) (node (lf 136352328261814) (lf 819749697295401004) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 1103486371437723656) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 666607516339306504) (lf 3162407) (lf 3162407))) (node (node (lf 999903581552459926) (lf 136348770959466) (lf 882806693846089776) (lf 999903581552459926)) (node (lf 55530505150531) (lf 954875276826345524) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365787996386) (lf 1130488178931875862) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342673) (lf 855758701897170952) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 85770967089180) (lf 6051225691885624573972) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 9150566931048665137180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 112156897542202) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 1130511270018580522) (lf 2023603) (lf 2023603))) (node (node (lf 139277) (lf 981879286095626284) (lf 8781397859094644441110) (lf 139277)) (node (lf 106114751783085) (lf 954873077803057192) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486623812) (lf 9150593983432754987092) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249018049) (lf 16442392646) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738724379) (lf 7114014731) (lf 7674728330355460833316) (lf 50031738724379)) (node (lf 35738356244535) (lf 918828888695078956) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 1130534357481406472) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 8559964864919107715080) (lf 3178801) (lf 3178801))) (node (node (lf 6644129827) (lf 774704901707366428) (lf 1071953475720118320) (lf 6644129827)) (node (lf 954875284410613892) (lf 1035951066443415604) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258153) (lf 1130525562327777302) (lf 7047258153) (lf 7047258153)) (node (lf 3440993) (lf 936823495189987336) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 8191020978444014092300) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 819740897981153308) (lf 122058139484248) (lf 88253503491431971867082756)) (node (lf 57729796874309) (lf 7822284278442500816950) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906480301) (lf 1130494776941264932) (lf 15906480301) (lf 15906480301))) (node (node (lf 1400971) (lf 85769020735499) (lf 828753600833699860) (lf 1400971)) (node (lf 103915460059277) (lf 94565113888808) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 900825485301841984) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 134701986283568) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 119855827861556) (lf 999881586957287446) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1008926169741606952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865737) (lf 137998105485324) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 1130534362313244752) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 1035944471588290644) (lf 1044936279760633894) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 1008906378532012084) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1103509461450686476) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7010510420318724866056) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7674539165976971395084) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 85769020981276) (lf 1044946171204288582) (lf 88859811120685952352403462)) (node (lf 127556839309448) (lf 9150539923744552026166) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407076245678) (lf 1103512761596231716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 112155286634503) (lf 936849887495585812) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 900819985864507432) (lf 4228259887) (lf 4228259887)) (node (lf 6510223433) (lf 1035933474257403968) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410315284664) (lf 138003608961118) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525670547) (lf 981884783653765174) (lf 747687702794911780) (lf 117108525670547)) (node (lf 101717107859607) (lf 94561892728876) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 1130485978969063432) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 7453115184498247565320) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 1117015862219309152) (lf 828759099868315690) (lf 2080595991)) (node (lf 5570601027) (lf 981890277923356724) (lf 5570601027) (lf 5570601027)) (node (lf 65428391780391) (lf 1103489670777962516) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342663) (lf 8781442887394336833544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 936825694213242892) (lf 10000375941)) (node (lf 26940786647049) (lf 918820092602056732) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982156300426) (lf 981890277923356730) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811091) (lf 1130517866820010022) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 136348502523944) (lf 1044916484390453268) (lf 1302667)) (node (lf 16040452263) (lf 7114014760) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 8265096220299510841420) (lf 6107586579) (lf 6107586579)) (node (lf 1941693) (lf 138001863196740) (lf 1941693) (lf 1941693))) (node (node (lf 5972877333) (lf 109955995090955) (lf 7674638258362913259556) (lf 5972877333)) (node (lf 34638576115755) (lf 981879282807029804) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 134699301781512) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 5682272789415183171592) (lf 3309863) (lf 3309863))) (node (node (lf 532509) (lf 85765799608348) (lf 1044936280431722544) (lf 532509)) (node (lf 55531042086981) (lf 112157300195380) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365787996326) (lf 1130494776001740822) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3490133) (lf 7674728314962298044424) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2751602697) (lf 85765799510023) (lf 7231817312605183361044) (lf 2751602697)) (node (lf 783720904639398026) (lf 9150593952646429409308) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 1008922871206674490) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 138000118513706) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 94567328940076) (lf 792716003695263766) (lf 3288473609)) (node (lf 97318457409680) (lf 1035937872303685672) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330671253) (lf 1008926170010091610) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 138004279394374) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 900825487650652224) (lf 1044925280483475492) (lf 85231410240267290920763402)) (node (lf 4362592287) (lf 954857685714108460) (lf 4362592287) (lf 4362592287)) (node (lf 6510338137) (lf 1130488178260787212) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 7453178234893030866952) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 8043555121041219354652) (lf 104465953390654) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 7114358836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 1130493676758532122) (lf 8121032777) (lf 8121032777)) (node (lf 3375461) (lf 1071931485487562760) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 7231799293808627335180) (lf 1335429)) (node (lf 94569074278532) (lf 8264961085922410414108) (lf 1071978769453793374) (lf 94569074278532)) (node (lf 57730333810761) (lf 864791191127326774) (lf 57730333810761) (lf 57730333810761)) (node (lf 909419) (lf 134702523777060) (lf 909419) (lf 909419))) (node (node (lf 24740957888517) (lf 94567060045864) (lf 7674593213570546450452) (lf 24740957888517)) (node (lf 130304007577741) (lf 105557411659816) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 8043735284817523802176) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 1130531061630828592) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 9060515892) (lf 828753601236353050) (lf 10403111059)) (node (lf 34638307680295) (lf 1117012562409111592) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 138000521404464) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 1130534363252768862) (lf 3178765) (lf 3178765))) (node (node (lf 121506572181645) (lf 1117009265149542484) (lf 909818389160575014) (lf 121506572181645)) (node (lf 141300197744825) (lf 1116992771199516724) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139018789) (lf 1130485979774369812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 747672310840082440) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 828752500785184780) (lf 2483101701)) (node (lf 127005875364007) (lf 8043645193033766928412) (lf 1044949469739221062) (lf 127005875364007)) (node (lf 58829979623499) (lf 9150566945342316298294) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449747505) (lf 1103478676869480486) (lf 7449747505) (lf 7449747505))) (node (node (lf 7527046286980775231620) (lf 116553870016523) (lf 1071957876316946452) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 1008906378532012072) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 7822338331533634011208) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105595) (lf 1130511271360757822) (lf 2105595) (lf 2105595))) (node (node (lf 116558702747794) (lf 100064887078966) (lf 8560036937906308562980) (lf 116558702747794)) (node (lf 135801968320663) (lf 981879282806980652) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 1103473177297993736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195163) (lf 5682263782215928414216) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 7114358795) (lf 909828291207708714) (lf 6375596055)) (node (lf 6644392003) (lf 105560230330420) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118798886) (lf 1130514567077117972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 909828288926007304) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 94567060045835) (lf 6051207677487115059220) (lf 13221666949)) (node (lf 10920940888539839889416) (lf 8265096193911231774748) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535388921925) (lf 105560230330426) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 1103509463195516966) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 94567328546860) (lf 693636811892932630) (lf 1433735)) (node (lf 3288719401) (lf 954868679756480552) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 981896875664425036) (lf 14295916691) (lf 14295916691)) (node (lf 7986864191) (lf 138001863344196) (lf 7986864191) (lf 7986864191))) (node (node (lf 172041) (lf 119852807700491) (lf 855785095276511268) (lf 172041)) (node (lf 1414164371814629418) (lf 8043645201829859950636) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338139) (lf 1103496267042521096) (lf 6510338139) (lf 6510338139)) (node (lf 3522857) (lf 828744803935240200) (lf 3522857) (lf 3522857))) (node (node (lf 794641) (lf 954848888546983964) (lf 882802289893998640) (lf 794641)) (node (lf 117111747289283) (lf 116554944118836) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 138001058545686) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 909801896486158344) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900799099506311300) (lf 864776894657298439) (lf 6125057704176870785044) (lf 900799099506311300)) (node (lf 1417261) (lf 1035913683316555804) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1008926169741606970) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 1130534359763107882) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 100064618266676) (lf 1044936278686892054) (lf 5436219409)) (node (lf 1466419) (lf 981896874993221672) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1117012562409193562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 1130517869235929162) (lf 3252619) (lf 3252619))) (node (node (lf 120407194837147) (lf 105562445217856) (lf 828755801064947750) (lf 120407194837147)) (node (lf 4228309039) (lf 981879283478380588) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212113) (lf 1130496974353940492) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473717) (lf 6493992579054663139336) (lf 3473717) (lf 3473717))) (node (node (lf 12013887651) (lf 9150359765465805717532) (lf 107764488126532) (lf 12013887651)) (node (lf 1646665) (lf 136347495776308) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 1130500273828397082) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506533) (lf 5682263784414951669772) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 828743704692031500) (lf 548869)) (node (lf 55528894275619) (lf 954848888547082268) (lf 12348751942) (lf 55528894275619)) (node (lf 48933703852103) (lf 981884780365168694) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076801099) (lf 1130514567479771162) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1138699) (lf 981870486713761803) (lf 7231862348601457147924) (lf 1138699)) (node (lf 1351106279510458404) (lf 864785690750451752) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 123152013983802) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 1103489672657010736) (lf 2007253) (lf 2007253))) (node (node (lf 14026940553) (lf 105562444922932) (lf 882787996242837526) (lf 14026940553)) (node (lf 3959873587) (lf 1117004865827602472) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104726) (lf 1035951066711900256) (lf 135254830104726) (lf 135254830104726)) (node (lf 3416479) (lf 1103512764146368586) (lf 3416479) (lf 3416479))) (node (node (lf 981870491076804746) (lf 1117002668079775816) (lf 855785095410728998) (lf 981870491076804746)) (node (lf 105565935550638) (lf 1035922479141126188) (lf 105565935550638) (lf 105565935550638)) (node (lf 1153045214564942032) (lf 1130511268005314572) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 738665111585325064) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3424627) (lf 6125012663782550487052) (lf 1597575)) (node (lf 30239724216359) (lf 864776894657544220) (lf 999906875724578884) (lf 30239724216359)) (node (lf 128107132035269) (lf 8265060179407863906358) (lf 128107132035269) (lf 128107132035269)) (node (lf 909359) (lf 137999715713060) (lf 909359) (lf 909359))) (node (node (lf 86321394720901) (lf 9328558120) (lf 765693306419363860) (lf 86321394720901)) (node (lf 8707655931444491223180) (lf 123151745187880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 981890278594658368) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 16443179078) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220629) (lf 7113965579) (lf 936849887898239002) (lf 1220629)) (node (lf 11437512784544503578646) (lf 126450683117608) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 138003608412254) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 5682227753418909384712) (lf 3326221) (lf 3326221))) (node (node (lf 8117414155484147122316) (lf 119856096428122) (lf 936839987864404006) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 6711361588) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604255219358924836) (lf 1130494775867523092) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3178821) (lf 765686708141637640) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 828755799320117260) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 9150449837458353291292) (lf 999913472794493008) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 1035927976699265078) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317119488048) (lf 1103489671985922086) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 647215) (lf 9328951336) (lf 936830091722801172) (lf 647215)) (node (lf 11879702695) (lf 105557411708968) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 981894676641169480) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105581) (lf 134702925807678) (lf 2105581) (lf 2105581))) (node (node (lf 10256632915856606773254) (lf 100062672109579) (lf 7231889378995314442276) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 1116987273641361452) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 1130500272620437512) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 828743704423596040) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 1117019160485757030) (lf 882798991359115306) (lf 12819095703)) (node (lf 15235375299) (lf 109957874253876) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288167) (lf 1103509461987557396) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178833) (lf 1071957875511640072) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 774704906874748956) (lf 675621312663830548) (lf 319495)) (node (lf 58827831894059) (lf 981870487385358364) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920055308) (lf 1035937872303685690) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056439) (lf 1130500274902138922) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574581133446) (lf 954857684640038923) (lf 6494001593950499291158) (lf 7600842271574581133446)) (node (lf 3288670225) (lf 105560230330408) (lf 3288670225) (lf 3288670225)) (node (lf 14698569875) (lf 981901273710936148) (lf 14698569875) (lf 14698569875)) (node (lf 210014640521278) (lf 138002265882694) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 32437673631771) (lf 126453166161978) (lf 1044936279626416164) (lf 32437673631771)) (node (lf 12953559197) (lf 7822320301741961707564) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 1103509461182251016) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 7674521149379438624776) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 85769020833820) (lf 8560226095687728234544) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 119853881704500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500754985) (lf 1103496267982045206) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 1071931485487415304) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 7453151215494289850380) (lf 286739)) (node (lf 55528894308389) (lf 1035913683047710748) (lf 1044946176573243466) (lf 55528894308389)) (node (lf 48933166964745) (lf 100062672142390) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098538) (lf 1130531060154433562) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 614411) (lf 85771235917852) (lf 8191093040436098662420) (lf 614411)) (node (lf 97318390292645) (lf 1008900880973791272) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 136347495727162) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 1130514568956166192) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 116557292929076) (lf 7674755344256643710998) (lf 1812127763)) (node (lf 12282388627) (lf 1035944469373550632) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 136347495776356) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 1130525566220091472) (lf 3547567) (lf 3547567))) (node (node (lf 1946378253) (lf 981901276059746388) (lf 936849888703545382) (lf 1946378253)) (node (lf 105015575691422) (lf 864791188308672564) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1103496267310956556) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 6272640657369000624136) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3375481) (lf 7231817308207136849932) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 981870486714007580) (lf 936856480538820676) (lf 88859811084653856798556166)) (node (lf 127557309112516) (lf 8265096208204882935862) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040902830) (lf 134701180977188) (lf 16040902830) (lf 16040902830))) (node (node (lf 112710479093893) (lf 105557411561483) (lf 792714904183635988) (lf 112710479093893)) (node (lf 1433647) (lf 136347495333928) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1008911876358930496) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956185273) (lf 138002669437008) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5704491029) (lf 100064886734902) (lf 936833390794637338) (lf 5704491029)) (node (lf 105015777091751) (lf 1117019159478976552) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 1103463281693196296) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 7010393326728413020168) (lf 3260687) (lf 3260687))) (node (node (lf 253975) (lf 123152416636939) (lf 1071947978161979430) (lf 253975)) (node (lf 1153027620096901296) (lf 900825483422728244) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273252903) (lf 134702523645972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 792708305905909768) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 101164465717260) (lf 10000343173)) (node (lf 26940786663433) (lf 900805694092541980) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300482) (lf 900825483422728250) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974947) (lf 1103492970520854566) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 9060565032) (lf 8191291198819703324692) (lf 1302673)) (node (lf 12819226795) (lf 123151745237032) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1117002666804543560) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 1130531062570352702) (lf 2007261) (lf 2007261))) (node (node (lf 819742003734659206) (lf 105557411708935) (lf 7231916400593078714404) (lf 819742003734659206)) (node (lf 16644513974) (lf 9150404810258172526636) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 1130507969201946632) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 7674512142180183867400) (lf 3211559) (lf 3211559))) (node (node (lf 253981) (lf 774704900767809564) (lf 101166881488944) (lf 253981)) (node (lf 46734412161093) (lf 1008918473160097844) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 1103472078725873686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 8781505937789120135176) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 85765396856843) (lf 6125012668180596998164) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 1008892085149630492) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082829) (lf 1035940071326974010) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 138000118366250) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 1008900880973791243) (lf 7231916392896497319958) (lf 3288473613)) (node (lf 106114751766673) (lf 981894675969933352) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486623764) (lf 1035944469373681748) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248821441) (lf 16845045830) (lf 17248821441) (lf 17248821441))) (node (node (lf 50029859659795) (lf 9329000506) (lf 936838888352776228) (lf 50029859659795)) (node (lf 4362592315) (lf 9150503889449974857772) (lf 4362592315) (lf 4362592315)) (node (lf 14967070879) (lf 1103463281961631756) (lf 14967070879) (lf 14967070879)) (node (lf 3211569) (lf 6051225685288554807304) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 7084324429206577840156) (lf 8781695110963702595632) (lf 11208532131)) (node (lf 954875284611965060) (lf 123152416636980) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66527500738633) (lf 1103509462121775126) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473761) (lf 8560226073697495678984) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 8559955859918876213260) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 7527091322972686172188) (lf 127555697705048) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 8043645207327418089526) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906472108) (lf 1130496975964553252) (lf 15906472108) (lf 15906472108))) (node (node (lf 1663115) (lf 1116978478555529244) (lf 7010510426915794632724) (lf 1663115)) (node (lf 97318390243469) (lf 1116987273641295912) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 9150485886046581620800) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 138000521166896) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 119856096297012) (lf 1044917583902081046) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 119853479051304) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5973385289) (lf 137999045009434) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 134705744511064) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 116555346771979) (lf 1071957877524906022) (lf 86322065875085)) (node (lf 106115691421881) (lf 100062269456436) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 1103512759985618956) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 747672309632122888) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 3473785) (lf 693631314334793740) (lf 1089541)) (node (lf 100617059360931) (lf 1116978477548388380) (lf 1071967769371164742) (lf 100617059360931)) (node (lf 127557309112456) (lf 981884781036519478) (lf 127557309112456) (lf 127557309112456)) (node (lf 131407076245678) (lf 1130534359360454692) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7526974222789667537028) (lf 112155286634507) (lf 101165002588180) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 918834384642424872) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 105560230625344) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1121531563521933496) (lf 134705745166440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 117108525670533) (lf 1008906381149601846) (lf 7674593222366639472676) (lf 117108525670533)) (node (lf 105015642841239) (lf 864785690750517292) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350171) (lf 1130488177992351752) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 7674476113383164837896) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 126452897726564) (lf 7010555475006696325162) (lf 4228112411)) (node (lf 5033746499) (lf 1008911876090232884) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1130511268542185492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408201) (lf 855785093397463048) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 8560226075896518934540) (lf 11074117765)) (node (lf 57727649128485) (lf 8486421093999130017820) (lf 57727649128485) (lf 57727649128485)) (node (lf 981896882577490058) (lf 1008911876090232890) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 134701315194918) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 136348770959400) (lf 1071938082557329428) (lf 1433739)) (node (lf 16040583343) (lf 136347495383080) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 954875277900152908) (lf 1745107) (lf 1745107)) (node (lf 1810621) (lf 1103496271069052996) (lf 1810621) (lf 1810621))) (node (node (lf 188425) (lf 109960491499578) (lf 792723700276658212) (lf 188425)) (node (lf 34638576115739) (lf 94564711350316) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 137997836664840) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 6051207670890045292552) (lf 3326247) (lf 3326247))) (node (node (lf 794653) (lf 864776894657396764) (lf 1071957878195994672) (lf 794653)) (node (lf 97926090784102505085681668) (lf 1117004865827602484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 1130496975025029142) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 882780299661443080) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899282953) (lf 85770967138332) (lf 693635711173345300) (lf 4899282953)) (node (lf 95669055742090) (lf 1035913683048103964) (lf 95669055742090) (lf 95669055742090)) (node (lf 130306155323589) (lf 116554944118842) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 1130525563669954602) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 94565113888779) (lf 855785094336987158) (lf 5435957257)) (node (lf 864788446912544912) (lf 109958276907048) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364932) (lf 1008926170412744794) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 134706147213382) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 954868679756480523) (lf 1071946878650351652) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 8486457131592242069548) (lf 4228341815) (lf 4228341815)) (node (lf 6510338129) (lf 1130493675819008012) (lf 6510338129) (lf 6510338129)) (node (lf 3375413) (lf 693629115311538184) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 8264916049926136627228) (lf 999903583229689918) (lf 11476983971)) (node (lf 12027736542807803314182) (lf 136347495727156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032745) (lf 1130494776270176282) (lf 8121032745) (lf 8121032745)) (node (lf 3391845) (lf 8560289124092278980616) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 7453160222693544607756) (lf 1597573)) (node (lf 11074289796) (lf 819740900799725596) (lf 1071984267011932264) (lf 11074289796)) (node (lf 48933703852041) (lf 9150449851752004452406) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960527) (lf 138001058660388) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217805837) (lf 94560953106443) (lf 747678907909849108) (lf 42334217805837)) (node (lf 103915460010125) (lf 109955995041832) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 8265096213702441074752) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 1130534360165761072) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 6711312395) (lf 828755800259641370) (lf 12013723795)) (node (lf 34638307581975) (lf 123152013983784) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967257) (lf 138001460928574) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 1103512766159634536) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 1008926172627337306) (lf 91265371258918) (lf 846763051944411276)) (node (lf 141300197744817) (lf 105557411708980) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604255219359170628) (lf 1130488178797658132) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3440961) (lf 8191102041038283653128) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 7010501415318493364236) (lf 4630585349)) (node (lf 819750800901554310) (lf 8265006121918684200988) (lf 122052099637318) (lf 819750800901554310)) (node (lf 58829979639883) (lf 1008906378800791606) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047094321) (lf 1130500274633703462) (lf 7047094321) (lf 7047094321))) (node (node (lf 253969) (lf 123154362794024) (lf 855765298966937620) (lf 253969)) (node (lf 4228243495) (lf 100062269456424) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 8265060189303468556360) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056429) (lf 138001460543550) (lf 2056429) (lf 2056429))) (node (node (lf 116558232961156) (lf 1035927978913873974) (lf 8781397866791225835556) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 1008900880973856812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1130494775062216712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 6051198663690790535176) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 136348502524004) (lf 101166478983210) (lf 6375858207)) (node (lf 13624713411) (lf 1116998268757737524) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 1103496267847827476) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 936849886690279432) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 100064886702087) (lf 6124994653782087483412) (lf 13221798021)) (node (lf 10920940892388331913224) (lf 954848889621086236) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388921869) (lf 1116998268757737530) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 1130531060959739942) (lf 2056437) (lf 2056437))) (node (node (lf 1695879) (lf 819749699509993516) (lf 6493992586751244533782) (lf 1695879)) (node (lf 35737416605737) (lf 981890277923356712) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 1008918473428697164) (lf 1794259) (lf 1794259)) (node (lf 7986733119) (lf 1130525565414785092) (lf 7986733119) (lf 7986733119))) (node (node (lf 729109) (lf 119856096297018) (lf 882806693040783396) (lf 729109)) (node (lf 1414164371814629402) (lf 8265006130714777223212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087631) (lf 1130517864806744072) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 7010438362724686807048) (lf 3162411) (lf 3162411))) (node (node (lf 794689) (lf 981870486713860124) (lf 936845484885590064) (lf 794689)) (node (lf 117111747322053) (lf 1035944469373550644) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 1130507970141470742) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440987) (lf 936823494653034504) (lf 3440987) (lf 3440987)))) (node (node (node (lf 900799099506311300) (lf 864776894657298443) (lf 6272631656766815633428) (lf 900799099506311300)) (node (lf 26941055131685) (lf 1116978477548781596) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 119853479051322) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958565) (lf 101166881873968) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 100064886702132) (lf 855766398478565398) (lf 9731940489)) (node (lf 3691421747) (lf 1008918473160097832) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 1035947768177016922) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3285391) (lf 134703731114058) (lf 3285391) (lf 3285391))) (node (node (lf 120407060603027) (lf 1035933476472012864) (lf 828759099599880230) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 8486484153190006341676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490641) (lf 1103478675124649996) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 828752500516749320) (lf 3506485) (lf 3506485))) (node (node (lf 15235113123) (lf 819740897712701468) (lf 936856486981271620) (lf 15235113123)) (node (lf 44535120453701) (lf 864791188308705334) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644907238) (lf 138001058578458) (lf 16644907238) (lf 16644907238)) (node (lf 3539301) (lf 6051198665889813790732) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p40139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c13e86c30d7a1ae4056810301fe115478a83af1ada3c2498b832f00c6023c73182b3049e4c2293fc45b0d7211cc2378ef91dca3c54034848b07660ffc9a58f1d094615c42b9927ea69b20f43d5534b891601a40dc934981921cb49a3c6fd0f5e0fca3e0c73d0dff20fc395400982ee1cf439f86f90dfe1cac3e080c90012110a134c2691d754d1639f88170f814bd636186bd25e94c2e064930b0e894d0e35c934181260612982d305031e02446cc53318d861af41c3838f05920eba97fc6730cce01b4037834325fd09a6134806b01ba4d02134d33104d23a7c1cd838b019e0bc2134d3191cfa09a413f8e3705023664998933b268335b499fd33f038e4cf299fc38f06624cf60ab8df2a677015c99cc0ff00f54cde0e19258a66309a498c8e7d01a203841648e9f04fe0a0471b8d9900ae4cc4996933582ba055c6e58df3266704540a7533181a24c6473e826905923a7c13f8e37050236641988df300ae055c996c07b1ad94cae41e871284d34cb475d839b1d3e12f4134821b1c6e0924731932b265f0cbc1c7532d897a0e2c995c26905a60b247318e9f0492086c71b532990a22092993c39b1d754c6604a9318a64711bc22a5297812e4a5a964c7030ea912f633886670396071c28642698ce2199c96482690713072c2864269952a2a1445093191cfa099c13483890b22226c44e889f0d722a3498b836b097a0e1c1c5831b01a20b4c1648e631d3e08b43a886fd0e5a4c8c06480ef01ea36646b69325809a01ea991d301087e4c86374860d263b214c983c845101912f675d8391152a2a1445093191cfa099c44d889f0d722a3498b839b1d3e4c2407c8f15261a121c980843f260e3c747848571097a1152964ca851142227435c8a8d0d861b0435e81c7261e38440b689cf034a068c08a92c9263a0ebc98fc331029d4c76164810105e94c6e3aa80c90e061cc2964d2c9070d4c3e35c930ea6330b3c13b421b84360074111531783561ae40d681af1c2237cc98ac093261d030606180c1262707a41165311a59237ca987c11d03114c3617580c90eda4c2e41e8728a61303f4175876d0dea1ca4064848b1df14c1e35c80f905d61db43b986f50dfe1ca43a380c926023c742b8857303c2062c98281851c214c160c5818d031e372c6cc930380aa02d2980c4971df14bfe06d80dd071d4bf606780d1071d4bee16992f983de08fa040c06b01014bde42b881f8c861c2e385881ea5eb034408292f3875e0e2a978c01f00660862977c05324e14bb696f86e4a4b31ae43c4c0930311173e345925887130dac1c4878917161a2c372884f0e2220bc2e7832f1d754b261988eba8b9f1a2c694866f0cce1a9c2ec85cf0bc22e1a934c6710cce14223c4c3890d7a199c32f86b51e360cc40ac8df287131e24934838917151e2635c8b7d1706157478e81cb0f1203942b843898d821af49768b4b01a20b4c1648e631d3e4b2473188f30cde199c2e785fb1522093c0418d6c870f0e240708386a4d32d2c1b586930dca213c388884124d14bb61c781cb0b094b6634383df0aaa13da3c4c1cb25b20e3a387c70f0f114b36966878aa5d71a1c35a41f983f207ec33d52e18d0a17ec358483989de1f54354870d8e1a20e296cd2e117162e0c28f867d25d64b62055c0ab09094bae1b5855b25d320bc973c711109e4b9634586e6a5c720c43bcc8450ef14b865c192dd03be2d8296fc84f0e221f4e42086ba8e131f4c3848847908e1aea96ec69b0d0a1bb41a386b4a5b7194437352d98d161aa296bc05704394b56388884f25a71a4c373478390a21e0a968c57b0fa221143f552cf909e4b364288776a5370c543bdc6bb25361dea965c67d24d54b265c3822915214b1e33e86a8904f209c32d52c5906a1f4a961c05b04391f6e42887daa5831c243c38326a57f20d43bd52bd805e00c42cd52bb86ce1b621dac6bb1082211c38887090fb620043fc852d0b3e168432883b5009616f40f284d5899e13541eb80150f4e20f437947ed8dc6190442788511031132e2bd8833106a1fb2260c4c101a6132a95cc69306e20c9295bc01b00620f9a95ac06b2567041403d52b1823204e2957c11502714ab69568fed08123f82956c41d1fde10347ef52ab827200bc10f52a98dd61812953c74d107a1db2952c0cf01a615c235bc6990d6d4a8e1b286d8883b10742038fe48e6f1ec440b8736a543036406f8034a53f19fc2d3929d8d761fe494dc835108d4a660f981f50cf54a5e2518458a52b1a643585293894e039a948c55109014a3e34b86b6a51b01ac03d528b8aa21212944c06b085a01fa943c6150db14a1624f84c8a50701ac082807ea50301ac215807ea4ff0fcc25b87ab107a1f1a93ec2cb0c6949ee33385068a17142c3358504a4f31af4360858aa4ef15fc2be86d8a4eb356c2948d64a4df025c1df926ea4e7127c2b8527180d6041c214807ca4df11a424e8450a4db1aec1ca8843108a1e72935c68f0a3e1aa2933c61524cd49a633e86baa4cf19c433192658ab20da436c52638a5a1aec3ed926190a22102139c1f704e5497e33e86a70b4220c43fbc8450fed497635d87691042212292dc6710cc618542a886d8897312e425f80e6a4b31a9c3729257905e4956428884ea4a704940c144dd89b6137401a461f8c3e1884064525185c6191a352c67d0d49493e25884b519c1) (ReplayFast.packedGroup 6 0x362c2378eea9973188c65c53c384fe35da9e0ce510b6e3b9a988d31101494efe41f871ea77b0c6c98953bb9bee4ee62db8e04a4c3196c35d926110494ede96f86e6909f19f496f92e48e231c4442786e6a76b49543fa53298b42196c99487f4a767040c9d8c05701694ebe3a793ad907e1d829b5d36b0ea14eae0339384a75306b40c793a78192028c9d2c729107a1c729d1c091009a02d29d0c61d19214e7e036807d273b1b0c360804d009e069a9cdc0390e0601e4117871300261bd43d583f4a64712749915345892a126477347058f6a032438287328e071d343aa86f50e061c4c3d99344a7331bf49cbc72d01914e5631e8e72a7270324394872d0dea1bf438987af268b4d1403c539181920fd4396938f905a1eba9c6c7550fce1eca9c5c06700d239329c4c2b70c7a3954775938509321d5438187b307f14e1e0f1827aa70b07a411753839d1a4e062db937ea647024435c9322a6ff0edc1fd537da4b20b3c9bdc02f04f54de6033822d2626078c7339377859e09ea9bac4991d194da630483b70a521122987c093261d1be6085810f266e37ea004c26900121be4169806f0d861af41d7838707160cec0678ddd26d2054403d804f1b614dce0289288a6e301ec02780511b454dbe31e8eaea6bb028417593118e3e1dbe41f876e91d7013c03d46f9a6a64c64169806f0d861b0435c832f070e4bf41c7823f0722035407181ab0396070c00e803303c607bc0d2845911d61be46fe8d811c36399c74c8e8f031e14a414189f48df301949b793110df209fc1408d76a6230194714935d26214dbe36186c1034a1ae46be8e171bf639c473b8285031e14a44fa48eb838e035498c88eb1bad4db630e8ae6a6d720b4396536982ae352a004d33f00114d9e064872d0dfa1cd40a347758e061dd29b2c63d1c114d8e9b08e0d037a37329b0c1b5037237b29a2c00707e94b5e045808d1bf53a0e07e80f51abd1cee0f792d680130b4c36186bd00120e2c1c7832f075d002606781c7001201bc6e8815102ae368c69d805500f500260e380cf001237640ab8d47009a1c1e037807a801309a4169809126be002438381e7038e06ac071806f04fe1cec04886b90c7a377475780650df24c8c7554b8185a601bc39dc32f047d1c1e169806f047e0cbc73440098d861afc169809126be0a9413486b9003a00bc01993370e0e3a0c06780e30356072c05c80b508b2116c0c58009038e1cea004c02f266e078c00e806f011a0af45c0806500124d746fe8e991d1e043c24d85290c12111c9a281768e7f205c39f535d84aa09fc37c807b1ab51be615e808d092a182413687610df21cac07c80c88013386c6fa8e311c52043c07c80089d070b4c037838f065e4bcc03d8e1f1d0609546a54b818d861afc169935f054a23ac1c7832f06763772475c02f266e00cc35c80e30396071c22c8dd91ba237346f28ded04fe18242948b808e771cec6eb47078d861afc169809126be0a941348707065e08ec475935d15a639a2979c6c30d7a033c979535d8c462cb2569c2630c522b4a475ca950c522a4a383c02f266e00cc00e86c30d7e0b4c048935f054a089435c836b070e4bf41c78391017202d407181ab0396071c22d818b08b21c1c6ec8dd71bda37446e68de5056e023407c849b0a5209fc475930c8e0f1b0c35f82a500ca1cec98886090e0e2b0a988c2bd011a3a3c7148f0304fe03e424d930c8e0f1ae43048a9515aa2c6c1838693064a1e14383878d06be14a4718827f1d311cee7338dfb1cee39c407c82b70116043c004c49b0a520022134c6c30d7e09a439d8091262202b4169935d054a4d7e0fb827aa6bb02b498b8ebaa64f16a41fd531787360cbc1c340ada62238dc39d80ad1cc64c5c125935ca62f4c5c993535b86360e449ac52a7a54e0baa993d3111c6e398c0f280670e760244056826926b63a7c16482911cfa023415c935f264e0e3c1c5831b073608b43a8882d25fe1cb4073848701914c9e134873b052239f415c808d00ce072c78e930101921cb437e875126260c6c993535f8e7602b4079935d9ada01349465327a64e0e1a9add3111c6e398c0f2873b012209a413e86c30d7e0b6c15282cf04f600bc99b8e1101164d6c07c932ca6b70b3c39d809104f6009405684872602039c0e58f1ca65b0acc03380c9261a1cb41c886fd070e1d4418d822ca6231cec056826904fa0a4c14b80571cfa3a7c04682b12622036c0d581cb038e3c746f9930100ca03e4064872d0dfa1d449ad8e63265a4c34989839106360e1a996c24f26594cae995874ca6b71cec99fc057266b07bc10f5311a67e0374988935b1ad94c4699f80dd266a055c988535b8e76015c056807aa6b30bac953822ca6af20f43a6533f8e7609a414b8057015a1b0c35e838b075e4cfc9468d6c8e771cec06a93568e7709a49a986c30d7e1cec1559357038e37cc0ab815126b14d5e134935305924d5a9accdcb1ada016c95a5357a64e0e2a9aac83f0e791cee6cc826926a603b498b82c9011209f435c828f04f638dc017803300864cdc708818f01421c7437a873b26aa0e2c07181cb038e116478e8df31e12043c2948176a6ab09a499393538d861afc15482ad012a0b3c9a740ad84d21b0c35f80cb019e03441c582ef015a0aa49a8c2ad269f07c413d40ad84d2033c068838b05de3a7c1c892fd01a6)) (q (ReplayFast.packedGroup 6 0xb4c9af4893a8021e2c6fe92fd25f6016c6fb824f00f634da3c5c39b070d0e26a22838904064cb45cd43898f165014a22943f0712070c1c782cf183a0e6c35486c30d7e0a945cd8b4d0d060c0410493cc871330741cd838905ae224a1c4c6670ce2504c1c4543f8f1650fca21478ba88a2e6c68f94450d520c041af878b10a21ddc189820f1891513e34586a6a6634cc40e18dfea89b00bc00d821e9127224c6fe544b81261ae40c481850d861b04017801b022e086414b81a88deb1bd471f47dd908a1f72a24c6670ce2141aa22d449288a1e12a24c3070d260c9c0a2944725a6511442954478cce19c42ad8506a88b21143c6940ca87b4c3c1cd81c3266e4bf41c7801b05ae01eca1e81571126351aa1ed44502ba34d2a02c6a9287a0c1ca02543d8d522e6c180940586be1e2c428879b05ca0e52419c83510654f6e39880c8908338049878dde8d532b5436186bd10820dac1b7837715ce2b0c1d583a9068e2cc4556867d0d160c0435493db062a1e043d2883b0d4e17a459453db919e1b0c360865f0ce2049c098812d02ba2c444f384fd034606a402c930f020201ec69a46a9868e2cc433e8aad0d524b8ca1e4841a7b6210446788d10d861b0435c9443288a049c0ae94470662373469a81c3266e061400d9404a88f2b5456183070d260c9c3c288450f1a0d7aa22d445038e4c3c198814f022a367aa22cdcd28023672a21cddd28834c3c6ff47d1908a1f42a1fc1511bfe50046d8543d8d06054418a53db95aa4f6c3c588510eee2ab40a8943b8d060c0418a5439820a23aa354c34716621a2c0ac86a8908321049edd3db15a921063c588511082347c35d543788b23b02a18c27b1cd550be1c89431285d2d665ac836f16c550d6a188c5ca8670e6c6ff543186ee0dbc60e542f86e2303aa16c2710ec620b43a8942ba70a50a62d4862ca84f0c0418954259d821254768542181265082a11c1c3071d508613c8277005e038492c530f83824c3aa0fc0930d72045c0cb8186a81b0c1c1bb835ea7b70d7c1808aaca6df0b5c70fc4a10c65226e44d82691c3e4f6a75ccdfb0c12381a70fc2db1136002413482231c86092412782511c3e352c75c936f25eb033c97a536fa6e64dba44dc22305ae507c44d8e430492093c70f8d4b00a2503293ad2751a6d226e98c84bd0cce19cc16b838f0446507c1a1930f25ae50541c583910d722a14546889b0c66121c25284a1094e158498680fd1e1e3bf42948e088ac305c42b08e0ca83f0b5c25e838f0676199c338850d283b129c31954198942039aa0ac2b1056638eaa08c4a70ae11be60328e770df206f40a352a7876e0052111c2db254e1bd416b9411282a5064197941b1a7e095470a805b0445506e027940ca8334a9c16d86f5282f0b5ca05838ea82b0b5ca0986670ce25054197838987120e3aa0acdd502a2369aa09c1c706620e3a9d1c0ff2745504695382db0dea504435c8a8d05ae1b0435e80e30942129c1c78587065e2a3c2ae8e5aa8234a9c16d86f528130b5c3195401822e4cda981c0cf01aa4c0a9fdd3fb1ae206346ba53fb8326063c6cf532d8d065002953d409254e4fec16b93190d861b0432f8671281a006c026804f00a2014c99b931f034a13f407c941125ae092499654119b4605446e8532da6324cb44e78a8b025e36a2a06c06b00f6034c3195409a54e4fec98c80f92812006c99b92d7263e5034996824f27ae34d402d940f82a234c2a04d409281e4c7e03681c7263d503e98c9409266e4b5c9fd80f9254e5034996822327ad50369f48d42a65b0b5c0f49407265950269fd82d72812502e0718632a81300bc9fd82d701f24a9c159806707160e4410c93d7113e4c34a03c4870c654a9e9fd82d705664c6436186c10d7206ac05f93fd071e0e2c18d833107224ffc0499259030a00bc011801b022e06a410c933927ae4a9c0605405a67206a2a01c1af1bc9500618093cca7ff06bc0d68dcca7fb06ac0d681af1bf64c3c6eb53fb85b6224a9fcc26d27a3032437f8760a7874f449e18d7c9127199c13486f5112619c428453f78932123c24393c526894fd60ab8dcca7e712649f753f182ae37929f7c1571bc54fa60ab8dd68dfb019c15b80c90e5a1bf43a893e8a7db187459653eb812a0b3c13b827b04fa078c99653e98c464e129f3c6b908aa4f1422d803901454f960f485b704694f8e06493e1a6d64c4a9efc82d0ea14f760879366a7b7187454a53d78492093c69d53d1850a0a0470b4893838e0cc497e838f01ae0394167806d1126053c00d811500f636a40ae8d428e2f20b438b489391264c3c036814f0036045403d8d9f26fb057469b4893a61e01b436186c10d72053c00d8031022a01ec22c81a3112634c46de824f0c122b5458d816d13cd224e0ae815f1ac51bd613482b700124f449be93d700da071c1988387071e0e4406b80e5059e38ec0a7930f1bee06b49e986c30d821ae4018811508b2369c0d18e51031a18244498a6b019214a43948e5b0dea15c43a2857303c14f6631e8e54a6fb021c045808d1bee38ec0e1937ca7a303a407a8d3f00d64f429ebc0091baa056472c53d58c1239429e9c4991c994d9e0329366a7a303d40778d3f264a35ea9e7c0fd01914f3618992cd06bd4f2e428878aa79316b42db8ef49d0703d40778e83264634b29e3c0e3071d4f1635c809708aa) (q (ReplayFast.packedGroup 6 0xd6e3708e6a80e7126c07981ab00c6022c064872d105a1d443d7872b107e1ef4394883d0e3a370c0e380e301aa1ae41ad845508b2116c1d883bb077e12ac9918d1f00e6362c0c793e69a3f022c7248d7b007e063c05140738116018c2db938507ea01cc20293a91b0d1b6e2db94768777370c06a86b901c6071c24d81ab00c6022c064872b107e1ef41ad845508b61ca441e87c70dc23b1475f8577081612da1adc08b09361ae43708d1f1d8214a43048c8308920d6c36d83ba9b87187ca2443bda63608ba1ddc3bb077a498230fc15724f619cc33381cb03920d146ef8dcd1baa187c127824b1bb23744a218dd706b2521c6f98dc3045218a46074dc382ae07246ea861f049e3764a43927b1b9a072c6ef824b1ba2510c6eb83591b8619bc33385d71921370e0e48157290e18746f9461f82ae07246ea81cb1bbe038c070861f1b86524c93d8dcd01160afc07981ab00c652543aa87e70e624fcc0645495857e0dc4116461f82ae07246ea94930396377c15f80e301c2018c30f822f0b5218dc6f985b71bc5524e07080d503c607a413d8dd68c3f018c0ab81c90396377c93d8dcd01e6022c3398667068a06ac07180e10d861af43aa87e70e62524c1d594350c3e370aa49c1c902ae03cc93d8dcd011637540e58ddf057e06ac03187550fce1cc40648751105a1d8c39280e301c2524c6eb81e906b209c43158dc2a92749ec0e48dcd011603cc07080d504ee0a4413e94811ae552463048e6a99730b0403180f501921cb44168751045e186c2d48cb8a91f0dbc558548d83d20d64a45c27d04d5301e1b88c06982f1ae460b837718a952261ac837ea90f038ca42c0e10c6550c607080d503c607a4a18548180725202a41c5a90c6d52060c780a0a8ff39f4a218e36a8fb18dc74f547b85760ac47425479858639f270bd4451c2e4be607080db25f151de20283f4a8eb16a4120547387220be2a38c0e301c2171431b527b82ae49ea980c49b26014dae9b58232980f1ae41b78c06a8df1b8473e546d819e038417c527ba61e070c6ef80e124f551ae1c8827d05e151a624980c8a8cf3a1418f8dd8a8cb0b24a11534fa85e317237fc01501921bfc37b47658fce1d92759c1631d65386e70d8e67012a4d3aa30d4611c21510e0f89442a8c71164714546186b239f2a2fc4591d1d51760f882a8a8b7045498f47998f321ed2a2cc39b05f10a46048829104ed515e1658632a74b4e94064545580ae0a4c0f88218a8a720fca28c72b01911f0606487c102e9513e73383591d09511604a820ca88702541478278970307bc5c0543f8e2e1c82a1cc35904d5224e0378892a837070ca02c2c907154fd6046826aa6bf4d7c06453cd8cfa513a9d8d259022e06a29bec36f07294cd6162827aa663088c998930f28094cc66cf82229bd7214c3c6c8450f19367e92c8117261e055c0ae8d9c98f3016c10f4c3b819e0be2511c0710d5337ac63c4223830a1aa45118dfd044634dc1278dff1bee0cd49fa4223944637f41118d9f00d6013c03d80d1020e506c704863d1c212d3602d93349447088c6cf8945128f01aca1c49459a6e058c70549438dc238323e6c7cd0e4f1e64393478b8eca1f9c3924701858e0be21c4c09102020a5c9d8422382be382a106c1f7059a09ea102c4051c050616111838906ee1af43618223285e50d41b583ab030a1e2c36081a314464fec0808d9f07121aa44a2937c830b1af43618223285e50d41b583ab0f160e2435486c10d72024c1bb8205041a07140c281a902021c044a281571a611c06354822307121e2c0a88204841b1aa411183890f1608141bb820d02a23712106c6b9187650bca1a836b0dc21574621933102a2372a102c37706f21ae461d930f285e50d41b58205041a07146f686e10aba4f346f9420d8d7a1b0ca17943506d6512c1d542058d7230ec4a38943261e024c35e86c3285e50d41b583ab0d8237445cd8205041a08245a682ed24f6061492c81a9016600c40858291185a115c6eb8de504da10ec3b280150fce1c0293dd30f24f550f6163823e9b471a9c624c6bb106221144214c338efa1d6e410875a928b2514360865f0ce201ec028805309fa31245cd8c33041e04c46d1496b803601340d481868f1725ac987878aa80b0714a2453cda662310a985d30b03c14d7e40b872e9bd705640b18d3498f337ac0ab8d62928b0ddc4a2496b844650bca1a836b0d861af44b58dcd02ae34dc035804f00f604141d54c1d819e036c475496b844601b408a814f01c2038c0e48e0d0dc218cc7084389844650bca1a836b0d72320c4b58389183a373463c8115029e0724a028e0c98f330746cf93cd26be31e29e6c6c30d82068c9e654058dc21574708933119114f360978a34a6bf1b0432f867109f14cc636186c10d7a0eac2c392fb8596387a60ed30f0712088c60e811724b2038493dc0e3038a37b43708dc38c6637ca60ec6c10cbe19c427c8c79261e0e246ce8131175520e633e84cf0a3220e2386c70d0fa9224e16392f887130e240ac8e0a871305143388389112605646e1489397561b0432f8671024e04c427c8c788447088c4208e01028a1e2c0a88db28f1719c41c4c11724b2071493d4223a6620e245d583870d5225bc4b58223287a1b0c3608d9f034604b451a42238d861afca008dff0f1637f44498df5041209241118df7054a) (ReplayFast.packedGroup 6 0x524c9b48ec0a92749ec039944525ae51c40d5806306fe521c7688e6b057a032407180e101b6035435c930388b251f41df8ebc944705a451181c70c4a01cc98b8ddd82ae3772511c18b06fe51c4a43862524f601cca2292d70356018c7358ed1057a06340c780c91b6636143958389260620fc710827d0dee1d84511437f80e6521c93d944525ae51c40d5806328f203241bf948ba8e2521c039927b01c6038406d80d50d72527422c947d077e380a1bfc073288a521ca49837f24f601cca2292d728e206ac031948728f20324395883f0ec21cf431280cf01c20d640ba800f04d609f417a4d8788b611521bfd27b00e6511496b94710356018ca43947901921cac41f87610e7a189406780e101b603540c5837f1b0e4feca39835928d605ec007810d04d636dc13e8059016951ce0c68da89b0f0dfc0c5947324f601cca2292d728e206ac031948728f20324395883f0ec21cf406780d529160d640bd818f0022003c6c3826b04fa02d4a50840b1b21522e0c5947324f601cca2292d728e206ac031948728f20324394883d0f8e033c06a8e730816063c6be8055016e371622d81d7096d0dfe039944524f64b5ca43947928e206ac03180c90e5620fc3b0816d0c4a1cbc40b879706fe063c0c58dc50392522c0c681571b39522e93d8073288a4b5c0ab8dd71ae6374498181e729153716a43927b02da062c1b581cd031a063ca4a8dcb0dc23712a4ac1150272361e0399445290e51e4a38862524f64b5c0d580cf01c2036c02e80551afa51ac6c3437f80e65114a3c81ab019e038406d81ef06fd51ce0399445290e51cca49ce7d292e5252a39d4872926527493d8073288a4b5ca3881ab00c651e4064872b107e1d841ac947304d609f4a525473a90e524ca4e835924f601cca2292d728e206ac031947901921cbc40b87970c4a033c07080db03c65114a3c837f847e0c6ca39837ea94b1894a51c0cf01c20bd2a50d27b00e6511496b94710356018ca43947901921cbc40b87970e5a20b43d78625019e038406d83f50b52527e12282f106360e441bf546b80c6032439788170f2e1cb441687af0e5620fc3b0840507660fd42d48241048a078c18d826b28d60dfaa4ec073288a49eca4dd33129333ae470844498c121122a4bc073288a07249f454958dc239daa3cc2bb28f1524ea38948724f601cca2292d70356038c07080db01aa018c35c845508b211a4991845b292639f473682c328fa0322a49d47124f601cca2292d70356038406d806305760324a3e8e031b0e00e49d4547d8e5a20b43d783b10066018c202947507e951c6a438499092e3c740e4933ca8c7116473853dda62e3ad274ed3171bb918963128e9d1d0a071c9ee4e9d8c4a038c0708e9d26ea18cc74f4a29831e28a274ec6251d3a3a32a2fc1ed03d64982a1bc2bb06b20044009817b088209c274ed27b00e6511496b86251cce0aec0d5806301921cb441687af01c6035435c94371d3a1044a3183f507620edca2f546381c603842d485ab28f950de312807328e23a7c3708e9903924f760ab8dd8a727096c208936d80c64e4a97cc70507f13aee1f984051dc908161d883bf040a0fca70bd3dd1bad288e03994451cd649ec96b80e301aa018c35c803d03ce005413683b10c1250da312c073288a038c07080d50d861ae435e86bf0c6600241d5936d0c4a0e4c1728ed11cd63a8c511803303de11641528ec10c122a52511c07301c2036c11f83352925189603980e301c218cc00486bd0d860eac9b69445263649ec35f92f90c4a384473e93b9054a07bc03980e101b608fc75d83352679189693d8073288a4b5c0d580e301c2036c06a80630d7218949868255144608fc70b9435006607bc3049462944749ec039944525ae06ac031862501921cbc40b879706360dfc30e822306b239a419a8a22a5f349ec039944525ae06ac0318ed10c4a4be4986536d81c6038431982e305c252549b68ed0a92b0b841718ac705c20b8c07180e10c6649ec039944526da518297cc25525f2524e0ab8ddea68b4d1477c84911e11520676581c91bbd51de39480c8a7e74c8c76053b987260d645a852f99c423a8c19a92f8a63751ec15a8e6a80e7038c070863300e5373696b8dfb03d20ef26e1c4971c0932e61ac8c7c8c3f125c75f40739b86071c03983bb87760b041618e448777398c15f8ed080e701cc0b18f1a80e703cc6e181c70c3e49ec0398e5b1d9638341dd8e7706b232e424c8ef099730eec73b81e924f6383404581ab01c6035403186b901921cac396883f105a1d843d782710c123c0c22c8ef107620efc2db94771dbd0eee93d8e0d011606ac07180e101aa018c35c827b0066078c0f884591c623c0c1258495077a16dc778407381e6370c0e383bb00e632e46e686e11c893736070931b1b9a093c1258e1aa637071c37094309b9b126c0d580630116188c1de4cb99b86071c93d86e11c0101ce35e86c31b86071c1dd83ab093649ec0d5808d00e637dc7008dfd03d2093c1c98cb88777126c079927b0356038c06a80630d720eec9988df71b9a4b5c75c80c908b21cb49dd8e0507620efc4168e030f5e51da6e6d27b0356038406a806304f60a44a2181e31aea37d4044824b27720ef21ddc49b01e606ac031808b019201cc394883d0e3a370c0e386e10116038406a8e6b04ee0a4413e94811b09)))) (q (q (ReplayFast.packedGroup 6 0x1892953c0630c4b102c1fa416f81763c0c78780d91de20edc20594c31d9605bc73b8625254e4d8238fd3130abe1c0a312c073071e102c05d8f03076e1224031871f0c4953161cd8eb48e3f3c0c24480f70116018c3d7882d0e5a032415c8e5b0df70cec37d416f80e60e3c18d8f0f01ee022c031820d04f6396c0f181f11c62092c01e80790e2620f4379801502de05ac38f54c381763bc420583b701b2122407b808b00c606dc1328e7705765296064872d105a1ebc312c3f50abf16a4317426580c6083413d8e5b03e20afca528e308177099425580bb05a20b5416582af01ca035c29481b901161ae43128455264611a422c83b125e652ec031862d0b525304726855f1d1953060318497273252daa5dc0f501d63602a5bc0630f5e1d441fa84051c923a240f4824f045d4bce0dc808b00c652547338e6f1c7639b40758039092e093ca5b462585a20b5416582af01ca018c7388e8f1ca203d42afc24f03d218b42d4855f0779099605d82d7055e039406b85290d72099475f8ec11d8a11641d894aa84cb02ec16a82cb055e039406b85290372022c35c82650c4a11641d883bf28524bcaa5bc4052943528406452f38372022c9798e551d263bac76c824f01ea125ca3ac40526d94bce0dc808b00c603dc24694ab1c9a3a340f4824f077918960318efd1d1e394407b848d03d2093c30fd4290779099605d82d101ba06e430f40bb8c6602ec29486670ce21294a5b850c8177387ca5c8265057651d429481b902e6022c0318e9d1dfa043c07b848d01921ca4395872d107a20fc41687c70e7a1d843d7817529763bf424680f701b2037c0698ee708164bcc05d826a84cb14a40dc808b0d7209943128097094a009c22c54759c3e51d2a5fcd8d055252f614093b8a8eb01b40b98625057652e429481b90116018c77e80f7091a0324396882d0f5e51d4a5dc6370b523b9ca59c48d2953018c20583f8a8eb022c2948efd01ee06e4031848d01921cb441687af0e5620fc3b0873d0e5220f43e3806d01b2034c773840b25e609ac05d817528c700441f952f380c6078c00981e907ea51d472840bb83161b0435f827d25e602d405d805908fd4bce77e848d1b1a027c2ae84b68c4b14a40dc808b04ca52d430fd4a91cdd099677e848d294e3b9a0b9c1730c4a05b40b8808b00c6099497984ab28c60abc16582d705a24fcc735861f1d0a03ac01c8281274a02829a5c02701cd4bce132808b0d821ae435f92f3012e129422a845907620efc242809928c60abc16b93f326963afaa31d4b925e54f8e13f889aa5e705cc37dc1571d39099629486b906b252cc0128021004e037406f827b28c505ce0b9817104ca1bec76582d7254f504c75a471f9e1e022c244871f1cee0ae49f1471f9e1e122421c808b02ca1b0c36086bf27d63a641488d930902069422f89da8df7022c1ac8e77012a083416894b504f6396c78181e303e20afc718803d0df6387c78746fb80c603dc24480c90e5620fc37b92a71de1099603694b304ca3afc16b94ba84cb01b4a59852902e605b40b8808b00c61ae424b92f3297a12ac250936f27e63b040758039012e115422c845b0762028c390871f105a20fc37d872b002a099406454bd8a5201b4a5986c10d721afca5b8097094a115422c83b1077e121404c94bb055e0b5ca5593f2a97714a4a5b94b9894a18caa5bcec105ae52da979d2f3094252bca048e6aa5e701b403986c10d721afca5c8097094a1154a5a84591cd60efc16b9413090a039c08092f2a97339c476082cf296f504c75554b38a520d64a598e6f1dce52d604a82d104f600cc35c84a508b152ce1ac81712953125c294808b00c61ae4a5484ab094252bc7389495012e1154079803908b64ea4a58c2af0c6552be25094ad85a218caa54c4970a52022c03986c10d721afca538097094a115422c803307620efc2428099295252aca4a82d104f552ae045934b81ee102c9a554a9855e0ad4073827b0202399aa53c0631ce23bf40798095041a0b4413d840b1ca207c415f8e29294b0324125803d29431cb438b8078a93b364c9918f0ea92f36649918f14a7e73b2c7628d850a524fcaa4ace771afa39cc29493231ce101ce0798072a92737cc768810f29170d640bd547d9df24d14247818f278951c698b8e68a8bf3b44982835904fa05ec007826aa6d339aca378e768e671ccc064527b86b21824294852b04e2349c36e945e9d3b37b42948de49bc3378415d8ebe9bc35114737437f905a1bea039c37f039201ca511d47928f918960ab8dec86ff0dfc039c07327dd0dfe03981c7290e3bc475f81cd8dc23be2039d27b00e6511496b81ab00c6521ca3881cd1c2237eca4582bd019107361bf948700e6511435c8625039a320c51181cb1cd63b44a4986091d81288e9b494488c4b288c9b4837f28e2521c93d8073288a4b5c0d58063039a18940649495289118969b4837f0c4a49ec039944525ae06ac395883f0e7a05dc0878e9d1bbd07369b4837f28e2521c93d8073288a4b5c0d580631bc203240e69495839651f673582bd1da10736039944524f6073413482bd27d137861bf8de10ab6072c0ab94809bc3055c9b4947100e6038c07080db01aa1ae46f685291bca1164a3e83bf1bc14da61bf9471290e49ec039944525ae06ac0318145038e52047358ed1057a0324395883f0f7a) (q (ReplayFast.packedGroup 6 0x996778809700e60b14132941308163c3a2b0c0f30ac14fce2d58c90a7bb396c78e866f0cce3bc468fc5d715ab16dc6484291858a0a422b0c0bb0c3e3c7478184951a3e3b2c75e8e770c12158437ece5b27ba00222b0c0bb0c3e3c7475e8e770116059493d8e99049e1bf42b08ad4a4f701cc16494c507153af6045807300c6025410682cf1cb609ec1c782c103c607c418d8e31049608b43aa87e70e62390e0d680c89a3f02ec30f8f1d092a022c03181b705860324395883f0ec2347ca22927b1ced347e30f8e5b01763c740318d1f1de116d630392608b6316d42d892609a3f125404581b70586032439686fb905a1ebc9c046f98b6e0fea21dd4cb014210ec36dc16b0029187e07986f90176187c36d86fb0e6a0af404b93010372022c03186b901921ca441e871d1a3e0024742863d1d8a390c9f94d878502361a68fc0bb2602022c0dc86f90c3e1b6c37d8735057a018c064872d105a1ebc394883d0f8e01cc163941329ae347a75dc61b2951347e76293171d5d1bee0dc808b1a3e0b1ca698d1f058e1bea68fcebb0576347c37dc6e126020aec03180c90e5a20b43d78729107a1f1c38e8ef91d3e1bec04b86b9292e3c54721c281093a361e6c394ca9a3f1b8403994132602018c064872d105a1ebc394883d0f8e3be437d8f148db7187c05d8d1f1c861b6c07a80eb01ee4fcc16494ba8db702ec30f86f91a3e390c39a80970d72039422c83bf07620abc98081b90116018c064872d105a1ebc36d82c9298653042db86f48db702ec39a80631d7e391436d8ebc9c87025c35c80e508b20efc1d882af260206e404580631c86032475dc0eb01ee1b84a4b4e438dc21cb441687af2602018c75d8ef89a3f03cc37c80bb28de1cd415e86b90c3e025c98081b90116018c06487290e5a20f4416871d0ea25344a618e43292a4c8c937849d08aa116422d83b1296e16dc68f4e43a602022c0dc8735057a018c064872d105a1ebc72185b72965390e72286f58dea390aa61c7351c9a530c74654d181764c0404581b90df251bc39a82bd00c60324396882d0ea21ebc394883d0f8e187c039941329a2535e03986fb29ab3afc1c5839b1d515346a4a8eeaa98f01cc9ccce4527320e2aa55c31b071d504e04b86b92825525615e807300c6395476281e90b6e0e3c18d8234a8df02ec30f86f90372022c1ac86e128dd51d61df8101090951bea3780eb01ee525aa37ce6303d20aec35c80972602018c06487290e561cb441e883f105a1c4c3e387610f5e09aca378e9f299e0a041df8d9908e6115aa37c6b91df2025c98080730df63c54a09c49d02124d2e9a584588df7018c20580970d7215741f984b70762116c22b46f980e6199c33886fb0df2511473582d325e70e3c19d850c8df302ec37d87350c3e025c98081b901161ae437c92f301ca0abc16782c508b23afc7228e85077e16dc07a824f28ea3af2979c6f901761bec39a861f00e6533497983bb056e0b041c58e3f27330e6c72152f38d72025c13d803308ae116c22c849d03e209dc13e86670cde175c98081b90116018c0648729107a1c74a6594c701663b4630e8623274205b453e473584d23b4237cc6fb0c3e02ec98081b90116018c73e8e3b1cd60b0439a94cd27321be239ac0bb1cfa38ec16086fb1cd639bc30f80970d720394164845907620efca5592f28df31cd4039838f06361be46eb94131cd11bee30f809701764c040dc808b00c61b0c35c86bf0df60394157845508b2116c019801f07620efca379445058e39bc7368e67295600fc07a94950192026439482a9107a1c74052821d278551be30f86fb01ca0abca3782c529a2534e07a80f7297752ec9918e92a9a302ec35c861f012e11641df93010372022c03180c90e5220f438986e1299f018c7318ef91d3e3b94127803f080a01e2a37c0bb28dd1bee30f80bb299a1beca22946ea99b025c03980e901ea03ac07b949504f60094073849d1d260a446c846fb81760dac1dd861f260206e4045806301921ca441e871d0dc21beaa65c0390149531e6c88d7b1b1635dc20585b704964db237dc097011601cc35c8e7d04ee09ec13e803303e2115c71b845b24fe00f40528d988c3f14a405d93010372022c784861f0df639c4a658ec105a60b2407994c6a99714a405d816e8df7187c05d85291e120b3c3708ec08c3f02ec2948f090c3e39c415e93010372022c03186fb01e6032237dc0bb0a523c2430f8e71057a01cc396882d0ea205bc760838f07160c6c0b986fb1ca1532606982f88c3f02ec2948f09260206e4045861f01ea03ac74782911b19531e7288e8f2987093c37e542d8c7a3a3a30fc063012a083413d8e5103c607c41608e2904964f041de417380c64c4c1278eab07363a3a0b7c6e11e1102ee04580630d7205cc05d816f012e1294a5a84591de239dc1df8edf007e101430f8f0f2646364c07594b9055e0b2c16a8e991cb60a040f4824f04d601e438b87628c3f022c03180f7091618cc15782cb05aa0b5c74c8e5b1d96093c0db94a082df02ec0b9808b00c63c0c0b784a129860abc16582d505ae0b4474c8e5b1d9639dc07a81e9049e06dc30f843f2859187e25080630c3d530e70f816f81763c0c04580631e1e03dc244816f01ca0abc16582d505ae0b4474c8e5b1d9639dc12781e9036e187a0b7c16f0c6518962448063076e) (ReplayFast.packedGroup 6 0x5ae35c80bb00e616e425185710ae6025c22c83bf0762115422d85b1057606dc045806301921ca4396883d105a1c743e387af29c23b5401f816b1c9a4f9c74694e5278a0a0405254e5882e12da9f3c0970d7211641df802708aa1afc163941301ce0404945416b8b72025c35c80bb094611641df80730ae2115422d83b10b620aec04581b700c60324394883d0f8e1cb441687af29c23b5401f872b107e1bdc38e857303d200540b593e71dde107c25b54e180c60fcc76ec40f080a3b722dcc5b91a2a3b9c2d885b91a2a0d6421f94e0a9c752cc77c54e1890e536ca6fd4572689536e1b586c30d7a3a341d58f018726317268ac49102c63c022dcc5b1057606dc045806301921cac41f873d0ec21ef42dc8d1503d63b9a68ac5b9017625bc77c94b31a29536616386329a2b02ec4b785b10576022c0db8e4d03d23be468a92638c5a346603185a9077a093c7464d15859634522b0c1b70116158268ac96f0c663be24b7c4a71df116e62d882bb011606dc03180c90e5a20b43d7872b107e1ef43b0873d0176156c2dc81eb1a4611141dc83f2888b103c78043b98772498a0f6c0d301ca0bd20f5c359057606dc045852b286e1824222827112de09bc22d800f03ce07b40f5827d0dba05d40c5809f24c2345468c80570179530e9e093a08b7302ec2dc94c31e12535e25394b2a98716c415d808b036e018c064872d105a1ebc395883f0ec21cf4a1b94d905aa530a2dcd4d70b620aec04581b700c60324396882d0ea21cac41f876106b202ec2ad94db1ca23a3c0f4824f04e24e142ca860d0b722036406884510a61b8aa6dc5b10576022c0db806301921cb441687af0e5620fc3b0873d04c20dac05d94371c9249ec98882d928520feaa6cc5b10576022c0db806301921cb441687af0e5620fc3b0873d017650dc7249310a9af02eca6b861f1e11535e2d882bb011606dc03180c90e5a20b43d7872b107e1d8439e80bb286e392498882cb298753041f9531180c649ec1f983fb081e16a431b8f1aa4f7127c2538f149c93018ca6b45b1836e02ec04586b90b62025c251845508b2116c01983bf1c9239d410694b504f609e4162827d24f63be47268e8d1daa123c127803f278a4c44a6c527b8932122c7729497299e00fca1f80a49ceb025c35c84a308b20efc039857108aa0dac0b286c30d821af47378e6d0932122c2028e7d1ce64c8ca5c84bb1afa069416583ab031e399c1c98a389c931ae4251809708b20efc1d8802700660dac0318e75041a52d413d83bb058a0324394872d107a20b438987af299e3924a6d8e4c9c93018c1f983fb080a16dc7244e758d72128c04b84590762018c7378e750f5e20b439680c9055e52e4a3c45b1817649ec9a294c3058606dc045806301921cb441687af0b6251147388e6f29bb51141db8e7580c60fcc2078e74a9af102c1f945b1a9860b0c0db94cd0876535c77381b70116393429582c300c603242d880dd29b70254396882d0ea21ca441e876d058601cc0318e8d049e536413e8279005e078c116831b063e053c6f154d985861d261c982ea8b63025413b827b04fa078c0f8872d105a1d44394883d0e920b0c0318d211d1a389c127803d042a08bc11682ff0b61535e161808b036e018c064872d105a1d443d786f91ca24f04747824f045e004c1fd46f98116018c064872d105a1ebc1db86db0df20fcaa69c0950e5220f4389806304f607c470a803d04aa01e437cc40f1cb11b6e1db806301921cb441687af0df110ee04a808b00c603241629443052209dc13d827d03c61b6c21d8ee69aef04242c5443b8e5620fc37b8729107a1c7404580631c4e362c01e843a8db7022c03180c90e5620fc37b8729107a1c746bb803d29a239446bd83b70db5534603185b704960ef26bbc72b107e1bdc394883d0e3a022c0318e291aee0edc01c86db8db60282a66c2c3011606dc03180c90e5a20b43d78e711c7639bca62c0632701530e05d927b1e124d1473e8095041a0dac1dd81b70116018c064872d105a1ebc77c94bb876e52eca60c40f1e3552ee03183f2a96f1cb441687511cfa02541068e6306d60eec039806328fe0b1412581e504f608b4012802f06360c7c0a78df2a4f7129c93d94b385aa18ca93dc61f293a49eca54d4a71dce39bc24494af1dd5529e248848b1ce252bc77e549d856a0afc71f527b8c3e129c0db808b00c60324396882d0f5e1d4493d8e6f28de52561689482a8df018c7268e6f1d1a0254168827b049e078c117527b894e018c76f83b707f60fcc2d4840f0c6e0b4473a4edf9ce252bca53461f894e515a2b0c10f04cb0c7c9b340bb8176187c2b08ef104ca3b7c75e8ecb035a1bf678e86fd057a1264045806303d249ec2db946f07793af676f808b036e0d6475e4edf81d603dca4e4ebd9e3a0af435c8ef10932025c03180c90e5220f438e8ebd1d3218f47879323093a361c6c94ebd9dbe3c747788499057a018c064872d105a1ebc75e806f0e5620fc3b08073058e504c7879495254e16a412081e30c5209c2a4ac2bd002618741384ebd9e3a3bc424c80631cb616dc1fc42658176187c78e85611de2126404b808b1cee083472d82c10b6e525475e8ecb036e0992a4ac61f1cee158407a94cd058a3a62132c097041a396c76f8ef104ca4db4a37c24f1d313b7e35c8ef1080a102c76f926f1e1d))) (q (ReplayFast.packedGroup 6 0x1c9e6c282911cd505de24584ab0116018c0db8727077612a4064872d105a1ebc395883f0e7a1ca441e87c7036e0364205848b0176022c03186b907e60ec400884571b8a05da393c4a5036e039406c840b0916022c03193a101920aec15f8edf1c760edc148827707e635ec13e87b508be1c9ca6553a180c61cac396883f105a1cf43d78e8907e53b260db80e501b2022c017810b022a09ec0bd817706b251ca744c1b70176022c00883b702f60d6476f40bb81e602ec21dc1631ddd09bea04873482d71ae493c8570817709bc0b5843b017652cc0048e4382c63b224f8c00707e502ee21d826f02d6022c03180bb0e6a126472c8e491c85113e2db93a0817709bc0b5942d04de10ec22794b11d12124405d86b900e615c40b581650d861b0435f863301ae0b5c1688ec51d0a3b04735932308aa361415481a50976063c14089f09d1309bc0b58e89285b103ca048ec89d1310ec137808b00c606b406487290e5a20f441687130f5e0fcc1d88007076e525c03c8e8f049e3942227c43b04de05ac22794b3285a1cd2227c40b091610ec35c80bb00e609bc2b8857302d6022c03194ab0e6a3924744817101923aac2274e898cce19bc2eb8e88a957102c24580630c660abc16b82d11cd6391474281e9049e35dc1f983b1076e525c7604d778f661f9c3aa9429045d10ee35c80bb00e609bc2b8816b0116018c333867108764f9c16394d90e6a4d14a6282bd035a03246bb94ab1d81531e19d838e9aef0edc163806f00e6018c36086bd0e5a20b43d783fb0b5209040158d770b715316a2286670ce239aca55c38f06761422757c1010b7110ee137816b011601cc03194570e6a126421d8eaf1cb2390e3d7882d0e5a390a72cc49900c639641d883b7292e4f0422283f8a92f1ae4a38c09708b13abe15782bd05820eec1c58e3b1caa0e6c04a810925fe039a72cc49900c60fcc1fd840f0b6e396221dc16b04de515c39a84990d7202ec03985710ae6022c031840b1d5e113c21d9471057a390a21dc06304de02ec35c80730ae215cc0b594570e6a102c757844f0932199c33785d7011610ec9d054718d724f042db809708b238ec0199334889f126435c87290e5a20f441687c70f5e12dc1f983f908b60ec422793c09d5f102c0b5826f28ae1cd424c86670cde175c0458063076e0fcc3d7882d0e5a4d1c21dc17101920abc16094c684df05ac05d84a70e6a09bc514843b0c7a3a3221dc07301ca05aca6a826f82d602ec2538735093e19bc333826f1d8a10ec74980091caa175c2db824f27d910ee03980e502d602ec24f826f1d8a0e2c1cd8eae84df05ac05d84a70e6a09bc21d942d80124e2631e8e84887702ec253849f04de05ac39a843b057a102c25184870116018c33786670bae3b6475580c902e24d1e31193a09db3018c7478e512782093c9c44eab8e5a20b43d787638816018c93f426f82d602ec2518ed904de3b0498b8eaa84df50b476c816b0176129c39a843b057a102c24380d301ca037c0458063076e1824137824103c609c49a3876284df16a431287ad05ea20fc13e876104dd50b676c80bb094603940b58073285a3b041c7833b27e150b6243808b02d602ec253873508760af4031817127330324396882d0f5e102c93fc3b707e53b660b580bb0876128c07280731db249fc760838b07363aaa93fc0bb094e199c33785d702d61cd407280730c1232442db93989db305ac05d84a70e6a10ec15e84a3090e0394045807300c605c4064872d105a1ebc3a894c703d216dc312823529563b0221dc0bb094e05ac21d8ed9288a00247354ed98176129c21d816b0e6a128c243866f0cce175c37c81711d134e842db863d1c7d1be672486f92859392615b82c11c7d347e9ca8e66887705ac21d944528e239aa21dc16b0176129c39a84a3093e121c04580630cde199c2eb8d1f298631c421d82911c760b04a6293fd0e0910ee0d6843a98e31b0435f809908be1204638862918dd347e0b5848701ca022c039817102da392468f843b052239ac1c5839b1cd110ee0b580bb094e1cd425184871afa10ec6bd4e4982d602ec25387350946121c7388e5108770b0421d4d1f80720edc22f80a30e4220b43d78e4882d703cc0b54c0f863e2d4e3048c0e9453127c77545b980de0b1c07343b59dfa3c5430483b48b6339f41488d9883d71cf43b087bd03d50ed633786671a3e39520b5c0bb00e61ae42d882bb06b216e4251857102d628a41da93e72966536c3158ef88ebf123ca7143b5812e1ae405d84a308b20efc76a8d210762115422d843904c2156c04581650d861b0435f8e4d16a61864a2b8e8d076a4f1404c8281055206940c789ec876b093c0f4803f00c6105c03c87130e2a20f441f874d0ebe1ea4117827107b216542ed83b496a7128c0b286c30d8219bc3338ef90bae123c9e28099034a3b42514c16b017616e425185b106b20aec24c848b24fe52cc379c0970d72128c22c83bf076200c401380730ae211541ac826106d61b0c35e86bf28ae1bcc99184bb05520eac5148edd16a60b8c6274a298d861b040b281a51d1236042028a288de70aec045807300c639547498ed903d2093c01f840500f21c4c41e86f30e9a0054989810f0636053c6f4527f812e1ae405d84a308b20efc039857108aa022c0b286c30d823b9493f94971e2a101425d81a51451) (q (ReplayFast.packedGroup 6 0x1b8436f8ee5022604446948f1524de05bc30592609a4b022c35c84a509423bf47628d25291a39ca6eec35928f90de60d6837902ee01cc1638ddc86f30de40bb93031bc252cc98b8ebe9dab3b547605317a88a02ec03986b91de215c477c93e71cde0d6464192f98c123b9a6f0c08b00c605dc9818de10192524497c8ebea6070de40bb94450176022c03980630d72102c981931714460324395883f0f7a522c73587351d9611242b893e71d81522e396882d0f5e1cac41f87bd0e7a05dca2280bb011601cc03186b91d7a15c49f383f329820044a454ebd8176022c78e8e771d7a1124781530386f205dc163944500de02ec04580630d72524451180c90e5620fc3de92f91cd61cd42248ec1012e4c0a97cc55b0dc24be2a48c379262f53640bb437982ee0b1c03983791bbb0e3c98b833b1bb911261db84488dfb1bf473b52a7894e14323dfc1b71d7d0de63df8ebf02ee51141bc87bf01761ae477c8e6f06b2318e30e8c828f7f0de40bb80bb0116018c2058c63036e06d467b87351bbe128c76083b729ca1efc41687af2921318e0bb944506f2288c05d808b00c60324631872b107e1ef49538ecb0e6a128c76083b729c94a9e0bb944506f2288c045806301921cbc40b87970e5a20b43d7872b107e1d8439e8c6301a60b1c03780bb29ba0d640bd8011001e4a9c13585a904fa527aa6ed4451cee128ca60c72d105a1ebca2294dd1ce1318e205837902ee022c03180c90e5a20b43d78c63288e5246a488ea298c7022c03180c90e5620fc39e84ab0ab612a420580d301b205dc163806f01761ae4a5b835928d6318c0bc817b0dc23b940c5810b021a0efc6e5845700ba0f7c09d54b78dc252daa48c2c700de0cd412285a907f10de60bb94450176022c03186b9094e129467b83791d7e34847378ef11dce52361ac82bb28fb320c064860b0dbe1cac41f873d291a05ea67bc1b703723b2a133c4ab0d821af42bb858704cd0de625284a7095605dca2280bb0116018c36086bd0b0e51f406482670aee3b2c15d8e7684cf1ae463e8cf704ce0de4735547d82ee0b1c9b5c55f1d671cb441687af0e5620fc39e8625254e3a24760417780e605dc164838b07363aca777d36b0191073615c931282ef073405d817728ae111c75f4ed58d720254a4889a6888f1cd4a798e4482ef05dc0e68ec51c8a02ec35c866f0cce128475f85d708774e1c39a41cd82ee10ec24381cd28ae111c2d9c6b9090e01cc2b880bb02ca1b0c36093451dd6025c22a932324de12ec0d28ed528fa3bbc20c8a4a888f1ae424380730ae202ec0b28499268a3c5404b8455282649bc25d82c51dba518463141cd888e4c0478e84990399111e24394568877111c0bb85b3036e022c031945707760324396882d0f5e1ed472c843a8f6b018c77c94c10f6916ce05d86b90cde199c24f84a724f628a4a788e54888f111ca2b94e1036e022c031844728ae0eec06480bb0d7219bc33385d7039a16cc9c3c5b729dd16ce395883f0e7a06dc05d808b0d723c7469494b706b205ec64086df022604442d99260888f05dc22383bb039a19bc33385d729c206dc045806301921cb4416875101ca036405d86b929da16dc640835906ee1b8473b9387046953b60db808b00c60324395883f0e7a02ec35c8f1d1a523c54a5b849d02de0d64641817b0c161b7ca46c11302224982223c0e5036e05dc0458063094a128477e8e551dd60edc15f80c90e5a20b43d7855f07f505dea4684471c8a05dc05d94ed28ae1cd475f94f38d7219bc33394f18b6e175ca77c61d19fd53b605d808b094e128c75f87351d8216dc1db862529ca53563d694cd907e1ef2223c447291b121c245848f28ae3be2223c177095601cc36086b90d7a111ca39c58b0ae1389e04a82c501cd25be04b84548ec7018c20587b4888f06dc0bb808b00c6129c25183bb01921cb441687af088e39343b18e50888f022c0db806301921cac41f87bd0ec21ca441e871d0946039406c80bb1c4e102c4b78ee728e6111c2218609000e5232713c08b036e018c064872b107e1ef43b0873d0e5220f438984a7094602eca668ee728e6389c22154cd811606dc03180c90e5a20b43d7872b107e1cf405d94cd06b2518ea31817aa99b022c0db806301921cb441687af296e53342db944326da18941258e2882ef05dca6a8ebea9d7123477854d5a9aa05dca2b81cca9d3040407354e780c60324394883d0e2601e400283bca9ab05dca6a8ebea9cb11242218e6b08be0a446c254e38dc23c0aa6ac17700c602eca6a81cca9c3396ca6dc6e11cc507360e68ef0a9ab06dc24380e501b2022c2528ee71c9a0afc06487290e5620f441f871d0e7a1d843de94730886001ca1b948d9cde0a4413b8d8b04fa0292a39c2bf01a60364045845b08ba117c76a8d8b05220164737948d0171389e0db808b00c6001ca1b80791cde092ca218e2682ef022c031848b081605dca2b83bb29aa3b2c0dc9472a9ab05dca2b83bb0816122c0458063036e51ce064872d105a1ebc3da542d9c760a446bd52f989561af4360858701761ae478e94b7197315dc65c47b587e60fe41d883b7292e4f0478441778816122c045806302ee3b2c72281b90f6a1cd41dd85b725f11ed6072848b0176022c03184a51d820edc3da8dc58abe18923dac7ad0f5e20fc41687bd0e5a110c064845f0572) (ReplayFast.packedGroup 6 0x34a473a46f5849e34a20bbc24f0de902b637c8177015a1c7a3b1c08b00c60324396882d0ea202ec127930d045a0c6c603471f8c7a3be237cc111015a3a320bbc0ad00e605dc16b838f0df20cbc75446f982223a34a04807305ae0e3c18d808b00c6129c7268ef1049e0acc0dc93eb01924f847374177815a044405d808b00c61ae40bb86f9288a52cc98d84a7094a33dc6908ee71de23afc6ee8e6e8df302b43df80ad02ee1be4088808b0e3e3914a5682b302e639aa38fc08b00c602b40bb82b501921cac41f873d0df2044405d862d0e3e0d640bd800f1a32393238fc0ad02ee1be431685a90116018c064872d105a1d44088946e8df30444045806301ca129c67b8e4d1d7e0afc12780c90e5a20b43a8855f1c9a018c9c2946e82ef0444746417383d2498a056c11101761ae4337866702ee05cc00480ad0bae18f49c38e3e82e704440bb80bb02e6511438f8de102ee05cca2280bb02221be20b9c11102ee05cc045806307761d8c06481b727121cd23b1c72d105a1ebc3b14c639d0a27c674f86e11d3105de0b99409022205cca598177036e52aa0bbc40b0222022c031817728f60324394872b0e5a20f441f882d0e261cf43b087af1c92318c1ac8e45049e27c403c4e498116018c088947b01921cb441687af0e5620fc39e82610176513ca314177822205dc724949d05663912724c17702e6102c045806301920de4a5a82d129063aca1bcc08b1c76093ca1494e682ef04447428e67296a05da0b9c111017605cca22837900121c7c7248de1836e3782724c0bb022205cca22837900121be638f8a230816022c03180c90e521cac41e883f0e261cf43b086f918c60d646f0c63d0e69318e05d808b00c605ec001800f00f20b84135471f8d72513c6318e9e8df3399c31e8e7c86f305cc0728073094e0de467b94c726c10de6253817301ca01cc333867125e61294088808b00c60de4a3d80c90e5a20b43d7840b00c64e8493f8ec086f312940b9944508160de20b9c40b0956044405d86b90cde199c0b985d70e3e1be40db81b90e6a18f47428e3f1d3237842db84a319fe182476c4de181ca018c71f8e1b1daa16dc12587028df304440b9871f01ca022c039806301921be4396882d0ea237841c780ad06364f9437a4de1822205cc38f86f904c2022c03180c90cce19bc2eb840b017637847728e491cb6391473184a306b23aaca614ee58cce19bc2eb86b91c7e513c74f85b71901378613081110e3e378472494db1c893926045806301921cac41f873d0e5220f438980bb02ca093ca7380790b6e000c39a946102f5378674286e11d3d1c7e1dd8e4901591be635f86c30222039406c84ab02e6347c13b827b03e20ab4019808b00c60324394872d107a20b438987af0e3e378437c94bb1e11378635c845708e618f4a674d1f9a3e39f238fce3f1c363a7c0f294d082e70394205811100e6018c2538173018606e467b8e5b1d320e2c1c7824f07220c6c6e2871f1ced371607280d904f609dc0f1827d26b105ce0888dc504c205cc37ed415057238fa0b9cdc500e6039437e838f06360e2c252808b00c60324396882d0ea237840b98e509bc3022c03193989b8b039437e84a501b2102c088808b00c6378413d81f11dca4a9c1598e511c2a00f412a80790e2620f43d58dc4a54f039408880631c7e3a3c70d83b7007a092c03c8713107a1eac1f94ee581ca0364205807307160e446f0827704fa129403180c90e5a20b43d787511daa18bc98685a9049e18947284ed580e603941c7831b01b238fc70d824b26f137867338e3b0566093c2af94e69a530d6456646fd894a039406c840b0222022c0318d290dfa09ec0f881771c8a3a1471082b3049e00f4a504177881604440458063293a05da694c4a501ca0444045806328f64dac06446fd894a0de6088808b00c6399c73582b502ef4e84064411180e605dc1638111090e0de437e8633260228a62d98ef08dfb0de424382c70922125c37e941329bd1bf635c8f0f1dfa4f9c2b84379890e1ae4245848929d615c49f38ee6822306b40bb82c700e604441bc838f06764fba1bcc11106f205dc163944500de02ec03984450c6634a498b8a290df934a676287350212504c76a80e694531ae469446fd86b639f2222ca29088a3afc3708ef0888b3be4089c4a11dd504460bb82c7011601cc088836b071e0c6c089945704d2378408794c5057a4d9a089c11102ee01cc163838f06760de4a2280bb0116018c0898269288e1bf424f84a31ce63bf415e84449bc304440bb8073058e0e3c19d8379288a02ec04580631bd2375ca0982bd1bca11160648449299a1caa089c6670ce24a9a088c37902ee0b1ca2280bb011601cc03186b9022218cc51180c90e561cb441f882d0f7a1ebc0898de129163af42b893e7298211141db844926213786045806302ee51141638379022218cc51180c900de02ec03986b9296e34a61ac895f0dc2039c0848f1482230de40bb94450116018c0888d25144603246948ec5093e3b2a694c72b107e1ef41bc8d2502ee511405d808b29ba3af424f84a324f6112477e4d25894e1284787411186f205dc16394450176022c03980631a4a288c064872b107e1ef408881139cd63b1439a941308923b02088c08b00c60324395883f0e7a034c1bc8177058e01bc05d86b9296e0d64641946b02f6))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec3af82bb0ec70afc71d475f876e023c20580f300c64d22379c011094e05dc24380f3059637dc15f81108b67024c9a181890046045c2d980e684cb4c3c0c48de5021609922d9c1010351123e9a6871286b7004403986b91c0e39c49bd818882ef06ec0df8ded261e3832088c55f0177018c04787050c4900460798010815b391439a86b90cde199c2eb8ebf0b6e33fa008c0bb02220044056817704d200241bc93d3049e0d6a0bbc0ad0022121ca0440ad8022044405d86c30d721af40bb848f06f21d7c008848f260202b439a8ecb093216ca247c011091e0b54a03448f8de63afc2478177022202ec36186b90d7a1d7e1ac83ab0e630e4c62a46f38e62123c0bb8011090e02ec0b280730d861b0435c8491092e1bcc7658ec10ae2025c991926f08aa12ec0d28d851dba063c52546f38022125c24880ad022202ec1ac875f0de634523afc2610d861ae435f8f0326460aa46c9828116a91cc60bb80ad1d8a3bac0088487296602b424884971dfa1bcc787448f8022121ca5981111d0a05dc2478e8c8df3301c60b448f802202b40888491092e3a3c3798e9882ef00440568111017605dc9808379041a1264514420d8d861ae435e87351cfa02541068e630756093c1c98ade86f34dd474f41778022044c7358e6f092e529c73a8e768227121ca564011822202ec2478011022609a4004817706b71ae430e8b1a82e7018c1278dc48227004416b80ad00e60e3c2478113056205cc70f831b0116395419d8de9021e06d49b34173891e044c158807300220b5c1c7831b015a022c031824f26261d543f38731019206e469286328227123c056801105ae4dbc039838f06360e2c1c880631ce60254106931904f6395413e81e3049e0acc9ac4011891e02b408880bb0116018c0d68113288a4c6c064872b107e1cf43b0817306b6004475f8445263606b404586b906b2320c4af817b02f21be4007810d031609ac13e828104fe4f1497c837880230d6c0b980ad035a022c031848f0222044ca22931b01921cac41f87bd0e5220f438e80bb0d720044762873508923b0404b9323093a361c6c2401186b605cc05681ad0116018c24781110226511498d80c90e5a20b43d7872b107e1d8439e80bb0d720d64641895f02f605e4008800f021a062c135827d050209fc37c83790e3f18a41fd43799b96366471b805b06f11be635c8c830c3a3c521adc113288a39a408994451cd606b42478111263602ec36186bd06b610ee60383ab182d0d6ea22808b06360cd470b4173815a06b40458063091e0444089944526360324395883f0ec21cf416a817306b63b1425086370b52171475f93931d9d0d6e16a80ad0176022c35c835912be05ec0bc800f021a062c135827d050209fc70f8dc11b2238b4a59805b01a602d20b9c2d5288a39cc25086370b52171473793931cf5044e0d6848f0116018c08983bb01921cac396883f105a1cf43b0875102e60d6c75f80bb015a11141dd81ad01161ae41ac8c8302f6003c1358281278a10ec37ad3d51cc510ee0d6808b01760d640bd810b0d72256c0398063049e4c4c9c2831b0c46053ca49435b82e63afc0b98e4d02e606b4045806302260eec24780bb049e10ec1ad86231df110ee0b98e6e86b702540648729107a1db477783bd0636078c603827904fa0baa0b9c0ad035a022c031811307760324396882d0ea21cac41f87610e7a1ca441e8713091e02ec0b9835b08760d647228735049e16dc9c2443b8cce19bc2eb81110176022c35c8c8312be05ec0bc8c81001e04340c5862904d6372ca67827d050201746cc8379820602d21adc667022619bc2eb80bb0d720d6c21d8e4486b7044c0d6808b00c60eec064872d105a1ebc247835b1cc638ec72c80e529a50d6e08981ad07760d6c333866f0bae02ec35c93870116018c064872d105a1ebc3da435b817602b40898173035a022c03183bb01921cac41f87bd091e0364072849f06b609ec37c827686b739f41ad8ebc82e7199c33785d70d7239549c38f14822702b40d6811101160de408986f528f61c7c3af81731c891d7e045806301921cac41f87610e7a02b4089848f022202ec35c835912be05ec0bc800f031609ac13e828104fe498c3af471f815a06b404581110dea51ec1bc811302e6395237ac0ad035a0de408994ad1cdd0de61bc86f5022251ec24780bb0116018c35c80c90e5620fc39e87610e3e39141ac895f02f605e4007818b04d609f4140827f0ebf35ec9d98e148e3f1cb441687510942018c127942a8deb123c05680bb0d72395437a8ec486f3123c05d808b00c61ae438f84a1295e52c473581b701920de439583fd080a20fc736873d0f7a49bc74486331dbe0344221845b09891c7e24780ad1caa39cc76282bf012a0b4413d8277036e1be60f1827d0ec5123e056811101763a4c24786f91d1a002471f8e9f0d861ae433786670d7e16dc2eb8cff19022c64125871f04c218241318e8f16fe4c8c154471f9cce0b3c70d46f9891e0dac05681111d261864250826e891f044474681111d0a06dc04580630df23a7c16180c90e5a20b43d780ad0e3e5114247471f9d3e3a4c631849f1cb11be60888e8d02223a140db80ad1d2652bc247ce671c92103c74b40ad822202b4243848b091e3be43af94091d1a123c24584891df253ac05d86b91c9a3afc773824f296a) (q (ReplayFast.packedGroup 6 0x37f47038df70642121c24a826e8643093c0088e07011e02ec039806301924fac39682651bf620b416b8751277a0e3a102c0bb002201cc339866705920e2c1c7839b28820d0a05dc01101761efa088c4911d7d02ee05d81110642511418e843b03621ae404b801100e6199c338820507b23812102c6b9012e01cc333867109a20d6c0088063040913460088063261e08166fe92d71c2203d424c80c90e5a20b43d784d1040a525a268c0111c2237f424e936488771294a59432183621ae40888097002201cc3af80bb02221ae404b80730cce19c419083d9a61e0d6e0c4803108b2128c2864321a93a083400880631c2237f46fb93bb093203d41278943292e0efc701840529ce1c0c005822e841b00440398063094a52d4a4b8031077e49647018dfd1c0a37dc6fd803f080a03d412780790e2620f43a6942a82230444106944504ca1ae404980730312045c9878b1b02220834a2282650d72024c0398189022e4c3c0089331288a0d6a106c1b108761bd435c809300e6062408b930f163604441dd80bb08761bd498786730cce0d140089331064209841ec8379092a10fc10643d9a8421ae404980730312045c079930f182e1e9c3d5808f00c60324396882d0ea21ca441e871d04fa0044998824f261a186c60383bd046610f400281e5063e02946e882931ae50c861ec83208877044421d944509a209921adc6f306b618245aa46f398c637ca36dce8f1cce182474f443b817604441dd843b08ab01cc6cf443ba68a00447088e071bee06c404780111bfa03d436d4111822252cc0d884550dea024c98780730d72062408b87ab022218b408886b900e602ec22a86f501264c3c0798189022e18cc168810b293a018c2d487b5049e1bcc9c2808d03d21d5468c87e70e7210ec6f2831f028d10ee3398667068a02ec00893310d861af421f843a8f6b02ec3d3cdd902a636b23b6c52724c1115608894b30222115498781b1017603cc35c809300e6062408b863305a22c6c1db8491011e527435c809300e6062408b930f00c60324395872d107e20b437b87510eda1e9c3d5cdd502a6369a3d3c6b9012601cc0c4811702164c3c03181e9002a00ec6d68d9d049e0c7c989476d8d72024c0398189022e4c3c37944558222004470394b3076e124405d80111bfa0ad46fb824f0c660b446fd81e91c16018c2078d7707e50c76a3d931b1ccd044605d84a7149600442538177094203cc24380631bfa381c7048e05056a023c9cc40bb802201cc35c80bb1c02210404987b48177044403986c10d721afc05d831d288a0b1c2d9895b04ca12ac04b845508b251d42dc431d8176004403986b9063a1db404b84591c0a00c40c4476d863a044405d80730dea16cc16284d18d72024c0398189022e4c3c1908b1b07b31ae404980730312045c98780112662182437943218d72024c0398189022e4c3c60b431d82220eec05d801100e6018c35c876d012e115422c845b006600c41d883bf24b2380c7088df7277600fc202849907f61eac3d687b3107a20fc3f387a70dee1d541ec83d7266a004499885911a2e018c96b8dfb03d24e149f2801504a6092c190831d09a24ca23b6c07302220eec6cf93450022018c7088df71c0e09942db83b728860fec6fa87b303ca092c3f38755045d16ce36186c10d7216ca132c011293502ee088801101761db40bb8265288a51e407280df022251144ad930f0d7203640398189005e042c243943d063633fca0980f31bd239cc046936699ff004499893e9267a18249f8495b80224cc40398e091c22504c75c4265802202ec3b680e501b2044403986b904ca38149878189005e045c13d895b28263baa3b6c0e501b2004499880730d72127c93d84a31c123bf40c48609005e09ec73942658cce02ec072801100e619c43b6941304c91db6008817702220eec07280d900e61ae43b6930f031200bc08b827b12b51db624380e501b200449988e111bee381c75c808f28860a4413d8df51aea078c07594d0817702ec3b6495b80224cc43798c170c122c6a37ac0111c0902ee07280df01b20444008933100e61ae44ad930f031200bc08b827b28f21bd412085a91a2a128c67f80ba9a2b0444525895a8deb039406c86b900e60624017827b022e4c3c00893311496128c37a8cff837637cc6f28c638c12375a37ad47900224cc405d8a290dea16dc60bcdf316ab054c6e540bb81ee121c05d8b1b9bca054c6de4a4ba61e5122514ce7d0b6e38ea4adc0f7090e004499880631c220b0c4ad944525ae3ae4251817701921cb441687af1d75256e0088e110586102c07b8487266237dc2db895b1d72250e251894292b700440319443052237d46ba824b2735250e00889431c2104460888e428f7f210470086b9012601cc3dac189022e054c6d94111859618cc97d80110cce19c4253876d022209961328e088edb004406c80730d721d7e702930f0312378c08b81531b75044600884a7094a199c33881111c0e0996987850c82230994a228011094e05dc24380df01b203cc16580730d7204449878189005e045c12085a901760aec379cdd706b7054c6d4411184ca511400884a702ee121c07982cb1bf60aec08842658022129c0bb84a5090e036407982cb00e61ae43798e5106b6381c15f808d04c91bce00884a702ee121c06c82cb00e61ae43798189005e) (ReplayFast.packedGroup 6 0x3540e484a9041a113c9b4417781163c542d8947f08be03c402193a8817705dc00480bb1a6d113e268827a82ef05dc22746df802a1bdc41f87ad26fd113e0048d4f0177041405d8095058a113c13d46dd863e37a46b9837718e110ee35c843b187116ce2db8eeb1b16117c3148c2c8877313421e8c2a82ef022c0db817686af0d5c36e926082ef05dc9a2938b01760254162827b004a09dc13e8291288616cc2da84d1087516d6084849f01cd16ce0bb80bb012a0b1413d84a909a3041422744a9801235b422ac6e11ac905de05d8095058a09ec004845501a605dc2278d3682ef02ec22a80d3012a0b1413d800902ee113c6a74455858a18ca0bbc08b02ee4bec05d8095058a09dc13e827b0522510c130938b28ae52a4069844f08750dfe1bf87208877002421d8d5a889f0094223c01d00f510ee0048d3f1abe34ec69682bf0086117c0788171a74a029205dc66f0cce02ec0bb810d036e3b047228e6b0e6a18242eb8ebf015a16dc0b88c9082ef10ec700861f02ed10ee30f8cf6877314a474e831f1cb502ee05d926886b70c7c6f18df30de62b521aac0091a7e34d46078d6c83bb39f468d86b90cde199c73785d71452303461c8c4d01830d5c29586dd0b6902fe36f83550ed902ee06080bb021a02fc0ee426f831e36120bccf1d0d821af40bc41dd8cce19bc2eb81dd020a01b41378ec11c8a3afc39a84470b6e1824648816d14fa4e7403d426f8cce19bc2eb835904de3944773844f1e1109be1ac86670cde175c36086b90d7a08342b8858b04ca09bc3048c91279239342d58e5e84df199c33785d70d72398c77c8f1b1e4210342d78c811922319c21e84bb18dd08361ac820d0c121b849ee420d8cce19bc2eb86c10d7a3be478e852904de09940bcc58708763c52086d499044502fe06080bb03ba121c069806d017e4b5c35c866f0cce0d6c2ad849f2716175c0868ec11a463944773820d1e120d642db80c919021cb441683b90f5e0fd41fe8082821b199c05d866f25ae03040ee835b0bae4e2c24f848701a602fc0868e451d7e081439a83b70b6e0324304872d015a3244416816d0f5e29f41fa83fd273d04369c5848701a61ae41ac83b5021a320c30480fb01921cac41f873d0ec2517c0bc43b5876a3baa086c3592716121c22a810c88b303ec064410d890e034c0368e6303d203ec064872b107e1cf43b0826b04e209f421e930502ea000c08693a91b96366402a933888ab03ec222d45303d510ee35c8cb887b315dc63e435b8cde199c2eb84a9095609941ad8ec102de3c0a1adc35b1d963c741ac860927b90d6e333866f0bae14a4222826f015a182439a426f8d720d643708c811cc616bc7904265885a18020eec0090cde199c69f8d4f1ab635b41ac86090bae2b546ab40bba5f602fc0ee8e0901f602eca2b41dda8ae4bec06080bf094e02ec102820d03ba03ec692420d81f63bf20eec3590d7a1b042c386b90a52077463e420581f63b120b9c00901f6357a060ce71018239f424a8e3b00ce00246a1810500da02fc96b8173019203b49928d7c82e739f424a8e3b00ce1cb441687af1cde0edc51483fa810b014c04240c180da515c73892fb1ce6122471d80670012350c05f92d7094e030406480f11afa03160269338818339c473783b71bf639dc29484890012350c96b872b107e1ef4221845d08be39b46be8053267102fe05f82bb0572391205fc7631cd502ee9c584a7090e4bec96b80c90e561cb4397883f105a205c39e87510f2e02ec05f80c0818714a475a40c181a60b2c17c40bf894e034c0368009017e0c6c06080c31a6d0306069806d001203046a780c380f6006c0a740c181a601b4004814f00363b2403d9274817f0e449c580c1291202fc6fb40c1a716391405fc2cb03d2157c11a40bb8e5e205c3f284871ce237ec7398e7700e714a4008c5770ac5002603980bb041a0044169838f067602fc00493ff04de128c2d94009817e004400480ba817f02ec008807305a60e3c197838b0d861af41d780bf0176004403982d3071e0ceca2285b307b209bc2538268817f02ec008807305a60e3c19d9445041a4d8ca6b8264802301cc35c80c1012e00440c4803108b2128c13740118182025c102820d017e030c05d801100e61ae46fb8dfd018a37ec167838b071e09ec1c8831b006605cc22c40c5840a00446fe8df7049e0304702820d018a02fc06180bb2662018c337866706b609a42eb93bb15a62a4c9c293530e064c8c2058e0886b702ec16b94b8818302ec03986b90182024c0c4802f26ee030498780bb06b609a41ecc20d00224cc49fe860928050d6e05d82d7283a09be987820d02ae06cc6f640c1840a083405f80c30176004403980631bee37f412780c1012a4c64167827b04fa0e2c1c781e326b5030612780111c0e083405d807304ca37ec16b838f063603043aa86330c5e1f9c25085a90f6638243128e04801310ec004420d88aa01cc05d80f306b61154137820501760044031866f0cce37dc7028dfd049e0acc10682690bae12642db8dcd11964faa137c455017609bc039835b85a60e3c19780111bfd09be079826e8643506ca32839b068509be05d80730d7219cc333826f055e0e2c1c7832101264c3c0c48343005e0e6c13d86fd27d10c8605d8073055e0e2c0088df7056650cc6fe426f88aa081405d836b0022))) (q (ReplayFast.packedGroup 6 0x32439686fb1b150d5635c85b2818302b403e80c104ca12a2060c6bd0d860eac36081a501810b6647593fa81831ae41c982d90dc2349c0608d9285b31ae478e8d990a52063c51e426ba93a38fc1bc8e9f0dea019c0db808b1b0203b4064872d105a1ebc9c14113812a1b0c35f935104ed02ee35e86c3015a0eac03e949d036e022c16c8113089e077403580bb012203fc0738487093e4e2c1aa8359076a0f64395883f0e7a1d84135800f03d205ec0f58e6284d703fc02680910d821afc135827104fa182405c847f250218fc7904355a72a39f205dc0ad00fa1af436183ab02261b0435f82a9034a0ee405d844f0d7a1b0c05683ab293a1ae41aa849f0ae215cc36e4355815a01f435e86c30756044c36081a507720d6422c844f0d7251cc0f4806706b252740db808b090e1c9c41f872b06aa0ed2393c35901161d840f5826b050236621dcc6b91cfa346c6be83930183063c51e8a27018229120eec0091ada350c30483591e01044ea4e86b90db638fc733944f06f23a7c4b48c8318ba0dc40f5883f0e9e4f94746407d80fa0b4404a827b03e209dc13e80ad293a06dc04581dd1ca23a3c714806704920e4c07c811326190776056807d05a2502c35f86c3012a0b4413b827b03e20ab40f1802f004a09f4a4e81b70116002408981dd094e039c07f87271a8d077635e86c3075652740db808b0d821ae437e872701fe039c250858727160ee472a81dd1cb50ee604581b7293a0d6c396882d0ea21af436183ab0ce6199c39c83450df214a41dc8e31049208b239cc08b036e52741ad872d105a1d442af82350636053a393c0091a7e03e49eb806707264c3237ec0090d821ae435e8d471d3203fc29480e70942161c7498577194a0dbc63e407da90e01f205dd4bd1af501f6056807d1ce20d640048d5b00d63a3c36186c10d721af41d58393017603fc02686df094e15c42c5807f077719bc333842d07751b7e35c8c550d821af4781855d0b0a315a05dce711d1e1b0c35f94be80fb02ec25080ad293a06dc04580090d861ae435e83ab0dbe34fc71d8e3f00d6041c1ac839301f2253c62e8c55087a10fc2948c510192396c3948571107a15cc25d874503c206340c78da71af6015403e46df8d7a1b0c05683ab01761284a4e86b9089e15c42b986dd0dbe0d6437e82650e4d1cc625d807e8e4f002435c8d630726317462a843d18a211e425d8d53189e10046ab46fd815a02ec227949d0d7a1b0c1d584a10d7215c42b986dd0deb00241328d468dbf00241328d428dbb019c36186c10d7e0aa40d286dd0dbe1bd41ac84590d821afc1c993b918ba4f0c21e805118a249c424146f5801252f469646df86b2019c04580090d72351c6c0806b020e03b40c789ed146a28bc141843d087e4ea402093708dbb06dc04586b91cce35f40c780ef072616ce0f08a45147a1d1c21f935e8b631cbc064444f8d7a1b0c05683ab08760994222c6c30d821afc15481a5088a0d6422784590a5252f46c944598d721cc2227c6b91b023a640c78529145d111635c8e671afa39dc0c783930a5228f221dc0090d72350c6a3927506b21cc21ecc489279d0eee2e9862c86ff0ff403e4265809a01ac99c40bb8d821ae435e80bb04c90d6e1aa8e931e1e03e4a34435589121162132c6670ce2140a106c6bd0d82161c35c8e671cee39cc0eec3930a5215dc65240bb894e51ca056c0bb01aa03840d580ad1c02381c6fb808f00ce0afca43810d1c22510c148827704f612546fa8d7504fa007402181dd01da05c20eec0091a6e118422f8e0324e238220bcc5290dc205e20bbc6bd0d82161c00486b924ea35941ec8d5e815b022c05d80e32716515c9a281771d82391439a8ebf28620edc2db81dd1bbe043c05686091cd61c9ca218e2100861b7a056c6671c8a038ca2b87351d7e16dc0048d4f0cde175c36186c1015a32440b68a7d183a068a0eece4501c6515c39a8ebf0b6e199c33785d70d861b0435c8145290214a405686091cd61c9c148818f034a29a20bbc6670176038ca2b866f0bae19cc0bb8e511e124f0422280e328ae10ec784417782ee02ec07194570776199c33785d7268a4e2c04581ab01c2035436186c10ce608341a2844f03ba0984a21829104ee09ec0d2827d03c60d541328e4d1baa50b470a83b7021e063c02180ed002a0dfc050426580120c7c69a8de31ba235cc13285b701da37c412683bc86ab00241ad83551c9a34fc2d582651cbd0d561ad835504ca4f221adc6b9181a30e40b68a2086ab00246ab8d2d0b6e063c51041dd8cce19bc2eb835503ba09941ad8e4d1c76397c1ac860927e5113e333866f0bae002436186c10d7235b47318df31df2099418f8f210b5e303461c946102da0a440d28a2082ef199c05d80e328ae19bc2eb867302ee394478493c1087611161a28de5063e1874626443b8392538a0bbc0bb01c6515c1dd86670cde175c9a2938b011606ac35c8673041a0d140bb8099052210ec0ee835b285a39541ac860901f61114641435b863e0d6c1ac8dd683bb07741ac8b5286ab00246a1835906a910ee9a2808b1cc637cc78a831f021e03ec9b341778cce19bc2eb934527161b0c36086bf090206940bb843b1caa35ec22f8c71031e0ddc50b443b8d7e1b0424086dd0b6610ea0bbce631be63c546cc8177063e117c1ac8c02841b02ec071945701c2) (q (ReplayFast.packedGroup 6 0x1b0c03e83ab002251140608e8f1ce20e4c1ac8c5d0dbe535c30e8f088183004403e86bd0d860eac060816f02f207ac1ac81dd041a03041ac81dd00de4ce2106c6c3288a1afc1548359020e01bc337866700fe10b42e6820d268e1b0c35f82a91d3e4f0c9dc420d83de08720f5c6bd0d860eaca22831d1cfa511473383930dc239dc24f80f9092a06dc96b86b90cce19c4737806901921ca441e8745041a02441da81eb0ae1083624a92d7036e399c07c806901921cb441687af076e0e4c36186c1034a35f40c7871f148905e6008807d0d7a1b0c1d580c1288a05bc68f835903ba05e4037807b0d821ae435e80cf01a651ca0bcc20d02f20d6474c839306a905be00882d51c3e05ba0eec6c10d721afc027804d273a014c9fd8483145e28d421e8a2a82df004416a807d0d7a1b0c1d580c1036e511418e92d700de52cc06c80d301c6129c222820d02de1bf4026835b0e561cb441f882d0e7a1d843d794370c5e51140b7806f0b5217141bf826707ea3bac31f8ef4818351140048d470876535c0ee407d80fa004400480c11a9d01f603e80091ab6030400841eb8392142203ec01100fa0304a2280090d7235b46a184950c120d6464181eb107e1eb46ab8495076e25a431183fa80fb01f400882c72839099e24884891dd508160048d4302e6357c6ab8d690576122403483b708124e4203ec011288a4b5c03780090d7233dc03e8d4f1d8239ac7658105092614a41028735144618244d18ebf08921ef441f872b019203b49928d84840b3b2c249944525f63b141028ebf04ce15dc034827781921cbc40b87e50ac501f6008807d018212a20bbd3d104e101f6008944525f6030403e416f8d7a1b042c380691cde3bc477583590aee2582060c6c3015a0414163944500de1afc17a9325055502b602892b480fb00246a1835902ed00460088df700ce381c04780ad1c0252746fe822303620e4c07c807d018204347088095092a09dc0b7930d04fa186c13c81e3077909de70893651bf903067008df70182124470240c181f206c4033808f01921cb441687af094e18b42d4937f1c0901f605680111c021af436183ab1bee52746fe80f9036238346e18393001234dc03e816f04ee04347088095018218ec707427780ce1284319862d05a216a46e6416f801234dc083824904a237d49b98e0e80fb38340048d3700d6381c11186c10d721af435f8e090b0e15dc652843d19320314240401180fa02b4760808b035a0044a12816f1d0a03e4722806705660324395883f0ec21cd40048d4f00d602ec083842d04ee01fc7358019018109de15980091a9e01ac0f4860904da09fc1408e21267636120b7c7351d0a044e31d8ece8183041c03586c30d7e10b49b9807f003a0134156827881771cd4742863d1d8900467428e450012353c00880bb02de04440048d4f020e05ac71081e50226129c07c81ad0566019c04583bd292a0302137c2d10c6d05ae035816a818339ac07c81ad0566019c04580c1019105be25383ba82d7014403f41138012353c035824900fe014471040c18e5a20b43a88729107a1d1425380f9035a00246a786b9018218cc06b80e10ae215cc1da826f03c102ee253948502d500460d686bd0d860eac0458ecb092614a400894af09423a1407c806705660324396882d0ea239ac05d80c18566019c172942a817739ac0048d4f020e3a1415980670d861ae435f8c551956098c5ae930d054a09449b98ece802306b40458e8501f2019c1598ecb0926032439788170fca14a40088ec480fb01f405686c30ce6199c35e83ab017603047478f09072605bc78181c9068a0f62060c0bb01c2035435e86c3015a0eac03e80c103920de413b8113052609f43398667068a1be4a4e81b701160d5c1c980f9286a10fc1dc83d98c3a50d21dcce631c6e019c124930c86af19cc33383451c7e347474f946706ae1874a1743578df214ac1ab943486f319cc33383450d7a1b0c1d5949d06f21be40db808b072603e4a1a843f0de60194064872f102e1e5c1dc86090ac238ea1dcc1b71cc639f418f948886f31b6ca27934e818302b403e80c113e10d5635c8c5518ba14a4135c6091e3902ee35e86c3015a0eac03e949d036e022c00486c10d7202ec6ad8e511d1e3c24033839301f209ac04a816f1e060d5404c83790ae2162c1da8747102e1cbc9fb80c886f3121c1ec43559d1e03e404586c30d821ae46c681a50226063c0728a450ae218ac2b9930a84d73a3c1c98f090d7a1b0c1d58e7106b2187462e40bb8d7a1b0c05683ab00fa02ec13580c106f20d521abc60706ae2ffa1bcc095293a06dc04580090d821ae435e839301f20de47318d3f27a60ee42b8858b076a1d1c40b872f271603221dcce63093e4f621bcc0f9072602540db808b0d821ae435e806706f212540648729107a1d141dc83d90ae20ed42c543d980ce0254072849f04ee09f4149863d261a092471643b9836e022c07c8067092a0324396882d0f5e00249c08d5686f3019c07c8393012a06dc04580090d821ae435e8d6d06f215c42c583b50e8e205c39780c909223be21dac57301fe013403581e103161cc405b437980ce0254072927b04ee09f41499309049238da1aad49d0d861b0435c81a5022603942b88573036e022c1c980f906f235ec0c7887d06a90de60db808b00ce0d540c78d99092a) (ReplayFast.packedGroup 6 0x16920bac08b02e908b6033822c814b0224052426d811a09b20bdc08b02f50fde03483f687eb01a41fa40a1811202821f9c06907e50fee03483fa87f301a41fc423180ce08c211ac067046908be033822e8467019c119414780ca051a221c08f0885028e04480a2862f1a0c18b43158d060c5218cc683063113ce34084f289e31a0427844ef8d0213ba189c683062509c604682708d4f19f435346ab8cfa1aaa276c68109d9169e33f85a68b3f19fc2cf45a18cfe168239ac68525291cc603688ea8e5f20d4413472d906a2012395c8350f711ca641a87868e4f20d43fc4545908a151238fc83d28ed1c1e3d287a28dfb1e943ca46fb8f4a1e0237cc7a50ed51bde3d2875c8deb1fcc3f846f38fe61f8a36fc7f30fa91b763f987ba8db71fcc3a146bb9042204235ac821100d1ace41087c48d6320843fd453d90a214f232dc851101518ae42888008c3f205c3f2460b902e1d1a00ac83f0029181e41f87a88b6720fc3a54561909a1aea2afc84b0d75151642186ba8a87212435d45419056196a29fc8290cb514f6412865a802b1bdc00a41cd80ce0732295c06f287913fe341942689fb1a5c97044fb8d324baa27cc685251d13de02d92b088a3025c22840bd812202f205cc091017108fe037823e88a7025c2294457812e115a123c06f048d090e0378242848301bc120424580de091213dc09504f509d604a827484e702541394279812a09e225ec6850d6112a634384f888b31ae429f44558d721502227c6b90a85112635c853c829f01b40a7408380d6020a05bc091016d02d604880b4888f1a1c27f44458d0e13ea21fc68709ed10ee34384fc80ff01ac03f43d98d0a1aca1ddc6850d690ee604992528307024c0c14181812606020c3c093030d0ed635c854480e710e403943ad812a4cd21d2c05125050dfe083937286f300246b6435b8012358a1abc0091abd0d560048d5a864300246ab42d98012354a135c0091a8d09a60048d4284cf002469f4223801234ea10ec0091a6908360048d30840b002469641eb8012353a0eec0091ad1068694c8220833f09f410c418980da4cca0c2c77d02f320843b441139eea058c896410d83421b5c0cf40c58c2a0a92061c2b501f21d22060c76f0ec102fe2b884df0a8501f636486d7074d01ee1d686cb074901ce00886730cce01cc987832080e701cc00882c9097a0e3a039c01100e64bfc03e810500f60254223933480f701f4008866700e64bfc33780bf00f6030430f85d704d2088c36186c1034a041435c88eb27f63b4453540c184461b0c36081a5020a4bfc35c88eb27f6030c53540bf80224bfc062407b8022199c33980730686071c97f82c90d861b0435c866f0d7e069403d861f0bae09a408686091c7635f4737818f0b6e224453485b5087a120452b407b8d861b0400881a500fa041403992ff0d7a1afc03d8e0d021a35d497d84811c12161c2bb845f05b2294a03dc01100fa0b2403992ff00f61b0c36081a5020a1ae405f852905b2222205fc0d90c66044a03dc01100fa199c33980730686071c97f807b002201cc97f807d020a1b0c36081a50d721afc73488eb27f628bc13189f5015a0aaa03dc2c9020a039c243808f0a5210f472d8e771b26019c15c80ed275200dc03d407d822201ce00882c9073630ec1c54011802201cc03e811081770224077828500860282039c011001205e40088009018201cc05d94450d7a1b0c1d5801100fa4c3c0048d471a6a0e4ca0780091a86351c68986c30d721afca0f81171a5a0aa492c828116b22d740e28b510c1602fc6b2417980fa353a060c07d1ab502ee008930f0ce6199c1a286bd0d8601cc1d5834880fb01f4060806b0d861b0403d9339019e02ea03ec117183a4962039c073002201f40048d4f018201bc9594173855605be08082f880fb01cc03e810500220304383411384d639da064c03107d901f60399445002200246ad8d4300fa35b424a82bb00124c3c69a80650362023c08980c902a203b4698941f1a59044e395883f0dee00249878d3500ca023c04986b90dc235940e281892896355c08581171a760edc69881e7008e005203ec1b1011e0b1ca22806f01261ae497d807d040a16a431b824101c600bc0c441118012352a039c01100e600240888d4e80e7004498786730cce0d140398111a56a030602780930d861b0435c896a817706a49a1407382ca06149878093001234fc6ad8d35057e06c418f80731ada18246a182c504f600bc92c81c508a901ce047806700120b2c97d8d5f02e61224064872d105a1d44039823503c607a413d8d4280e70b2c2af4011802251140398e07021a381424883b70176511496b8e01036238140348dfb057637f407c80c90e5a20b43d783930d7a1b0c1d582d500de03040f79327048103066fe82d5288a37ec36186bf1bea0a9413f8a870c5e095c2e28e0e817701cc7038011288a043470283b709220b547008dfb05764b5c97d807d1c12383c2048069036203eca52407d858e171431740738022511496b806f00121b0c35f807d0182353c7608e851cd601cc39a86090176041c088807f009e0144026939d054a4f0c9fd89fa82231cd474280091a9e10b408940bb81823b04008944525ae01f405d807385aa387c08881ad1d0a03e4a22831d1d7e01a4064872f102e1f9476294b3094e01cc76540c18d7a)))) (q (q (ReplayFast.packedGroup 6 0x37f633e8dfc9bff16442d04dfd989237e62fb86a69beb154c0d24327864e0d9c4054df3841624826f8c5ed0b4137b609883151bbe37a62898de5899e13ba6eec0910126049c09881a70aae24ca193cd91064e35de26b895f8d321422489c097012615246ee43278052006409c8d910122024c43d8327125e21cc47f893306020c543bf86df1bd237c404b84cf126a20940eb8938910b209449a487b90f604bc096891290f721c40988884864f0c9c01480190272364444280cb00324a3404880931bd205640ab8f50864f00a400c813901ae00ac11f80cb251a364406a80950126257c43d8871060e0c543bb877f0f061b7c1938f411e760c7c1c78f48864f0c1c0ab81631bca0c9c32884ee92bf00a400c81391b2235dc48082ff062a1dfc36f8ded012e02440498de9104a257c2678df182b213ba6f6c1d712c537a682d818f1ff53796830835920b535de01480190272035c06a838f06ee35da6f1c4ef1bc30c546efc6fb0fad202e04880290032024c405810c9bbb13642274dd985f20a8a6eac5bf0cf53746341892c9b8b1bb46e24dcd8a861c2c3204363812a024c1b18df90f45372e10f82aa903f207c2a14dc586ee25326e1c5431b831ac42cf4851892221426dec0190056087a6ddc9f50c1d36ce04b88ed104a23c26bbc091012635d66ba8d769b5b4b0442a4da98e1e20ea6d3c4c90901367e180929a9b3b025c0498d9989be113a6c9c6d30daa06926c8c02901aa053a386c70d09dd362e34c83ba9b0f064c0c690349b0b1c2c2a14a35946a211a6c0c70909d935ee36b83ae93db19f44f64d77a0e6064c8164d75831a063c8044d73859a07dc1204d6d858e35921aecb0d15f60f4457641ff84c61f4c9e5835c83fb07f40ff867a9ad3023415893da9acb07bc1204d638b6e0fe26afc54b142d356e34886e49aaf472416291e49aa7133c2974d4f80da142a6a5c5910b491eee02f87ba9a8f117c22e900a9a870b8c9364d3f8c8634ee38588369a6f1bac425c69906920eea195c48b0816212c1fc43238646194c195478b85021e2a69ac2b105664102698c05b027d1e2e050878b27e934b6a1f80a09a530b4c11f4d2785920e32692c05f043d348e2cb869f0cf5030615882eb01824fd2690c4990b560fd268fc6f310b21f8435d861d0c1a193c37142fb853a040405c42f385f60344179479fa57e1e7a68ec2630c3a471268dc559016606a268ccd17155e17b45fb4d178bee17a455447c58f8a0eba68ac6230bca190a3e2c7c50b15344e2c785a099ff16f4315c62b0fe933de0ae8fcc99731bb436c4cab8a9e10fa0a1c117030104f60a1801b02793266375873499231aec5a849b989b210fa4d1c9b90cfe268a641c6810a85320630084bc98fb167c638c727101d0fbe341854287cb0f9400f83ee98df150c633c70b0c8d318e08180b898a30bfc37d8312989b1bac61dc5650b09268e4fa89a29873152426c84a8985b195c2cf4c2b8cfa151260ec7d10fee167c32a84ec982f136421d436186de0d82308c7d30cb61842607c6a10a190d063508340980f135c2224c0385fe0dc41934b598a861aec3094b558a9e2d4e26b84a88f1f1e3c95f943a96a318743084b1b8db6157a56ac7eb0af52b4e31c86e294d715742984a538116023c4ad84cf14971f7c51ad2c509dd28ae34592c694530b3c1c54a23826e10ea50bc4df08b10a26171828893f704cc0ca49f58d76150a4f8c7d306024f2c1b149ed98921a924e1c30106c5268e4e18961137125a6047808912d12586047808d12c125ae62492c692d312cc23249618b22184a4adc4cf0a65253e16794228017019c3d9938f25924e5c005822e928702440d2447f8daa1b5c23f48eb8a96113a29fc5bd0d6a14fa465c059016d22464b79471077e4a2a444d3bf0f5921f612d8851876e1044426c3f51097123c03c474580ca1d1439b81469093064c0504845807e03d412d841b00f1210e2a981a89083101420791dc907f013405b483d838204740c048358c2a120a416c5390771162606980d10c65160e2c486c90b0520ae082882980a64a02413c1c1029d209626f85470aca1122410c0f1008a118c0524817807a01e2408c59b0cf505de04682bb06b205da405c13f0aae0692403c4d7087d0a9e14e82a6845b4cac116480582120be2400c48d0e3d1fee03681c701cd1fe601781388fe70e8436c4297852e086a3f8c1c9029d1f9e98f87e580364a323f1c10909891f562aa86d88f8b0b240e585b48f73072c3dc47bf89ae4b623dec579096d1eee1e083ea8f730b5c94947b586020d723d7c10725111eae21580808f53155425447a7820e4a323d2c033043d0a86150829f0db10e761ce86d88f474f2c3e9479780660fa23cac00707e51e1e3ab879907ed1e0616b86348edf009410c41cd80f24cac0e647178e2e01e23b6c331070d1dae1d983f4854f11ec05c42a3854e1b541514769a53a16923b1c10308f202e23b0c02f04410f061e183c10cf51d7e16b838c8ebb4b7c3714755809e4a323a8c55f0deb1bd42bd44d581de010c14284d48e9b1a841a2474b8d420cfa3a4d38d07e91356044935c82e302240b843bd80ce0ef2269c4d309a91c0e03487028e8f0234a1c474589264dfa35bc6850d6d1d0e2ec92ac8e7b016c95547398112532a20ec41f083901e603180788b4719fc2d145a58cfe) (q (ReplayFast.packedGroup 6 0x3bc47918ef5831e3cf2778c193031a3c9a426ceeb1f750016009800510993bbe205841721813a767a683ff1e9524c6036806b1d3922ee49888ba9dd7102c20b91fc911322240514ee7804e005c1f541ff8d360d1c0ff4ee58d320f6276fc13109e53b76037806b1f2e44d412a91809db324ec11489b69dab09241258fb09da3344c767c9bb06253aee06f80db00da3aea765d0e302ae3e1a764c24f02c24202762c6991d793b06037806d00d63e740ab90ea9d7f01bc036806b1d7e3d640b0905e9d7f01bc035815b02aa3d0275ec06d132b135c2844931932a08a44984ebb8a12137c2b84eb9900a47a275ac6330ba93ace6a780df01b601b42b886991d57137c2844ea980da01ac74fcfc102b23d7274ece971e8e01b40358e9982a23d7274bc15702ba4192749c023002e04fa747c06d00d63dac0a88f528deb1bd43734e8da4aa3a2631186e28deb1bd442c4e8586e24b4c73ec3950e0e216a73dc2491f65346e1b48d1a9ceb037406682f89ce7082410788f29cdf153436c4e6d9bbe50ea735d13704a63e12734c24f0496452a733c24b1fdd398e00b8025043d2b564998ad49cbf037c06684c89b971b446e54e5ba51a007411f4e5985660ef2381c703045d395633a86790401048e0918119034539461d9840107e539360f28e49858208ba718c13f027238862ab843e9ba30fd4063822e8e2f12dc38b87ca8f1701346e8472385a6531a29cc3bf08a105d629c8788801f0d64140872302ea000c007878a8e471d0439f87650e461d1c00280a09c1f14a40bd478b85621e2a701c4e1078e19ea6f1c01d027108d615c82348287065c0a14dd181fe01fa6e2c369034a210c08b87889a3f12941e3845298fb150c35d860c985b1aec3f0499f933e04b40988a5e933f28340978bdc921f243c43681311101243e097812d121d24764cf88c3041224724cfc2110416228a4ccc8310fee167a4c9c68d0d49262626b86a10cf525ce37792a2929b013c04049498d36320249cc5910b3d24d632886531bc5161e2a9858691bf17a446f86b10b42193c32b86a725c60c5a46fc77d106e0c5c32986a6901b157446f86550ca2203430648df8aba347c46f49338a1e17ac1e98c1c925f206c32344678a861acc233492d8d42140a48bd2bf0e4e23ee616831491db18742c88c7d0c19237e2ae852c91a30da430a80b30551032600d80c89133016405e43bb8d06383a1b1ce0106c60eec34c836287771bb41dd43638bfe0d8c7008899119a036406b88d10c62186c90f489986c6380406c80d7012e025444c91c3241e18c44e28609243d22661b180d71c02036431880d7005608fc44c88df243d2396393881c91bf186c4a44899845246521b1ce010bb20d8c44c81ff11be27242f288d691330d8c44c88df8bee1784466489986c6226434c88d6913317642f289c9111f1bb439a436386c61a5c442832686c70d8c442c5e90bee231a1b1ce010bb207fc193c8d70bda2702184c69703ff1bb41ec409b81360c9c4b9892f0d1e38c433e8c488137026c1938e0106120c1c44289cd11f6374413189131356150c0ff836302f20dac6e2816d11320d9c1d382db125a27041088286910b026c19388fb061226744e68681060e0ddc0ff4873850a411a438c20b0b4d21ae435902108ba4072435c45f08c2441242fc3b70dfd188625a8dcc8927035c220c02b047d0c2e188867a8613026c700894d02771bb46c5409d8e1237a204dce011b22025c43588df11ca04ec439893910e22214499867d02da133c3e987db0cb6256c297849302da217c0488087012a024c4a48263088240a486c8363013602740de865706160c2430780150c425142438c913126a05b404a8093223e098c4a4413b9b22380443588df11ca04ec438888f1226245c33e85610df63884a1d488f8cfa035c015809302da0c1c86d85610dfa0d7c18f823f223921c6438867d0ac21bec476888e827721ac46f8d911c022394701898904c60c1c0488029003202541b19047032204ec852498993321a3c33e854510621464963491b8976162a47fd2550dc923966fa893911ca37d404b809511fe15642a68989133e26c4131843d237923fe1b388f1812200a400c8093027e069a2a0c6df0a8123963478df506ce02440498557034e049c48d943b0df620ec4c948df83ae237c47248ed842213fa474c55909012396439836711fd237e33e8545106249aa435c8df10d623a2471d071031e401a435c8df1c02364443585570a9e23c2435c91311da025c04880931c9221ac0b6902b224a436c26b88f1195644a4290815b11c63dc496c842911ca117c89348f190d6075c4784e498cfa024404983671bea069c478812724d623746d9c8310ef250ea474c8dd060e19f4474851902620c543bf86fb0dbe20ec277926b099e36ca722c3151c871bec41d92c69c7f024400c80950056372a71dc091012a36f41514e378b4226ee358877c93274b1c35385e90bc226ec28c8e29132538c66fc88aa9c5b0bfc18a4df586ce02440498df49c53135c6eec69d0a1123fe33e88ff1bba367a710c87b122604b448b4e1fa57e13fa70dc18f1ffd385e33e83770b9d3856141827f2099383e3bd84fe9c1b20c4705c77909fd382681f82812299380e43288710d1e082427f86fb107637e2700c327069d37ce6f982090422231a6f9cdf3114d) (ReplayFast.packedGroup 6 0xe8e1d187f28aff188c1b88d5a8afb1bec18c406180c2156c6a745158d4e4b8c18a44758dde16121f3c40b24210e8620f920485ef103c2058411249101861fe85d50a2a1c942bf84750816101420783e700c2162c1fe840b080a103c1f385ef0afe002406e80cd0046005c1d08eb90db23aa47d082f6874317bc06f80dd019a480440283a109890f9e1f392330afa48ba44ec1e9077901862ea85150e4a11d4207806100de01b40128e8d21ea43ac63c824f21c63aa47909023050a2272754c023002e3d8a746c1570e49210610883191376169a030c3fd080a103c2f7857f00c23aa22f7cff11db50186207840500120ff406f80dd019a01bc0368061004a1b6475c9107233621042f780f50566131491681af08b6185423d849104ea414c74691c69d53103c208840508160ff49249047245d11d62ea872508ea40fc1fe8ea89dbb0ae49d544758e4a01b423a815722153ae606f80cd1fd111d6392841908ea3ae21d0c3a1250e0bd275cc06d02ae4402746c0391d1911d606683fd01be131428a85d50e4a11d42be857f001200947f88c7908ee1b6475c8f571dba3ca41b4889d05c622b2794c5d50046005c09c4edd85b6093c76e4eb980121b6401180171f4201b473a815b21e111d62bf83fd247e106420f9227247611d42c2457f81ba1bbc7948eb91e5a15fc40291e29e5b39d48ef841f23c13ae637780dd0816103c75c857f1cea479275cceb9248d3ca61fe80df019a01bc0368061004a03d4794840b080a103c7d9824f206a48cc923911518f213148b9845b08f200f40d78f2d20b140d6036857f1f93055c8884fb3a35615fc8d34f2982ae01b4885910d083e15fc88447258baa0ff403587250e863ca47548fe49e5301ac3a183fd1e523aa47f94f2980d61d0c1fe84071d523fba773d2e927993aa681a8e9287cf009c00b84f50aa20f9a392cea907fa037c06687250989110e23084428e4b14542ea8d4f0e4a3ca47734f2d856607941428f2c9e43033400b8f209e5b05c405283f10e424f7c1174385870a3f22794c06b1ac235542008d509dcf398c22d857f0afa34d41fe80dd019a01b40358061004a3b9c7f08f691f0e3f5c0d7804b1e5a1b642f7861508f63fac17a82751e7212447d88f2901da41340b84f2d80d63e1c0378f9d01ba008c00b8f2d1f6209247ab88ad05c622747b1c36902713d5e01180171f413b9e036806b1dce05647b14f2d87422012773c06d00d6100472cc1591ec126461248e5890bb135c6554725a0b6175428a8d4f08b611a423c847707fa3fc43928ee71d8a0d4a392cd3510ba26443924d3580da49a24c8c57d004a25cc961485d80d6217493b83a11f663ebc2068fb090bb01ac4c8826a8e4b0e4416d872506ca0ab2392cf2d00d603e406e806d004a09d442e8d351e521c94795cf5702b23e1a392c06f00da01ac02180a50e4a1dd417582491f3a05647ac4f2980de01ac15982b11f1d34d603580f900de01b40308f331e523cd47958f251a6a06bc124849126193cb606e806b004a09f413a904d1e5209fc796505b87fa411a826c281050a3dea823cee7206b40b476285fc9fe3009c00b868707d511d6013801708ea13d41f34fe988ee131279bc0451d1b0a040b84e5fa7c609a2721c023002e1a1c09f499181be01bc0358027292e01ce0398354926f3fa42308f368bdf037c066846d0989146e721943a8a2b145428d8eb30bde26ca28ac9370a363acc4d983fd01be033403589910a2a40d472f8fd707fe3a3272fc51b1d6626cc4c8851500d640d41fe83cb1cbe1d0c7f886aaa06b146c75989b31322145449b83fd1dce101420583fd01be0334264922e926f40d428d8eb3136617d40358fe507fa18122f7c9ad0bde146c75989b31d7a246435093cd126e20c4820c7791c5940fe81f841f0842490281fd239084648f281ac51b207d17562ea806b1e9a01b40ab90669fe320c43e884f28bab175428d83fd1fe2397c2059034a07f01dc45f5035a06a398c845503580de427412588be9fe30ff42ea8405081e2d5477390c48bab01ac2ea8eb31ea210047f88f4a8bab146c03585d508023d2c7f8852113653fc61fe8b551dcd17560358f508a3715cc2ea84b507fa037c066806b0a3613247ef4fa186ce04e27bac4031fa93a362648fec8a3717541fe80df019a132428d4e7b8cea19a428449c79cf63e8228dc4b51d66037c06e806f00d63e6c7f6851b206a271c2db86351fe117567ba85d9096a3a342078f5d0ba940862c7859e8bab3a3420785d5096a0ff475980df019a01bc01284c9234e31e48b7824b11a93a36759903f2042146c28789c713363af449486890d42252c7168e8d0eed408625a83fd204140fe25a83fd1d66408481ac51b0a1e266c816c69d1d79408606f80cd20593dd625a83fd01be03347ba9021084640b62649238a0430ff406f80cd099248f27bac40f082212d41fe80df019a132492445d5896a0ff406f80cd1eea175420884c921a140763bc83189e1f3c3c1fd45d5896a0ff406f80cd203917462ea86690ba1407626490c69f0b15545a94f7587fa3acc3024f5d89961aaa793c40523fd3c860cd80b49e3b064c0c690309e371a2c3714f158c2a02cc2424f0fa9aa110a784c36f25c93c0e1db8442937f23e44948211137d3c064188efd8ef20c4a77cc20f09fd36ce6d986aa9de3))) (q (ReplayFast.packedGroup 6 0x15749db4b1b8d062c6a981c211041e2a3a980c69f0b3219ea97fc211041e2a5a86cc67d21b14bee1078a92a5f3084454652f380ba0fa2703c67d1c0d43664b588470ca64362975c209163d4ba694a8d4a9c6f38dc18c480f901e1cb42de52e380be016c21d4c518d06314296cc37124d94b5e3418544a59b4a0498e92b4a58308441078a8681571564055529da53a24e295ac6290d221b8a959c4cf251d4ac61ea8c1ca55b084492b52ab8cba19842e652a784122c326b1c1051ac537866f084f2a4d349a43fe453d85fe1a5429e52a3841e2a2a94ac9bb06314a4e345896a925b137c496528f8d023602945c319062a196432984f10b3a1a9a2eec68d0bb94a2617f83128afb15f42b052878a861aec940c5950c521832628cc510ac149fe25285d6a4f714440998934a4ef26ec18b526b8ffa1ffc37d86df24d60c5a93ac5111269383e24e8580926b24d4707527189be303a935c65909e149a636f84f28bbb1774353496b8d0625aa931c70909e549865fa85f1155910be2178053086d495e2c89253a53a168263ec59118f9490634e867aa47f1274264523ba8760c5417f8c0aa467075c5204a238aaa0f8c511522986ca32e2913c67d0cfe2fda4bac06112e94876017803104f60394a3851c181c2038c8e0520f824e50ea4e1c16513854836018801f027d47a617f8316a3c704c418a51e18d1620e28efc6850dd61b6241cc1311071477634983710dc9471e0938165034d471634e8502a3871a742eb4c2da59a1ed25acc6831b3d22de278864b8dbe1ff2324d43b25c64f32299c8b70c92192c3098c2d0a6522de3e98b590fb622da8e0c27b006651c28dec5e11d1220ce4198854932717844c951ab8cea19a42814e0fa58e20c43bc87d11c1d3c0632c84ee8d573c04355519b8b1e176c6e151818e1213c289bd307226b206c3204e898d223a22894c91f0c86449e12485bca24b1a64281441d89c619ea17bc2f70839447e33a850ca22b0474286510d825e20e2885c01f043d442617782ac99731a1465c510793864b3427f5105a5d24b1a880c0dd006943ae25d8580a1b717a462450bda16242f437090b8a1b34afc18a50d38cfa1a045f150478c46356a7b1c5e91e43151441893cc9e2b0dbc996490980c224226fec68b1bf927d64fa8b509da30b946374e098cfe382275cc4b518dd3856a1d8c5e9c2343342bb90d29c1f13bc32c83149c1316445ac4e078d1625aa624cc490d5538162ed8ed08e2f03dc38b4dc58aa63712007c2b5001d21f6248887c82ef06dc0bb43d78bb60f5a6fdc497208d26662ee89989b971b346e54df79c2a3822195c0f706551d160de874499a312ac66845d5808617526f8c0671e41358e1638e5a8bdf10442f7480d8c3a20320dcc1b91c1d26263438988909312646b14041808221223a3c2bb0e8d262e0a294468b9f19f42e7496996aa3d8a4b0c0411d71249e2ac8f148e47071c391491f8bb6344a486c37125a51d7e0e5875e904f047441342a782060a9a3f3c1050fcd1ce6075873888cb022c0478e071c0a02346fd94451bee52d4708866f0cce11920c3c6b9030e00c49a080e328e2070c0084125838a049247bc6eb1b1520b60e2882c84e70b3413940058b6e001245bc6550a65227e045808d13851ace25382d101cd11962db85d713450fbe30883ef116e023c44f86d30d8e02244b48465135e12ac2c543ef8d660fba145c211051522de047808d16a21a0c4fa489f913e1a0c4de88a593ea023c0468b50913f229444f8615131625842c8880f0e4e1f0c45b48a5811a0224108828b0df21a0c2b0489f91ee25842c8880f0e4e227c3e1c20f1be1184686c8611121a185445246118c22247c047808908ca1f0c32d90da8c23247c86c863d0cfe023c0468611124d229646d82e11149436e4b08926a1b3249c452861d21b120ce41993cca1b3247c49389610bda4c1c40d8642a183177c1058d12a14b0b1c122507383de090a838c6770ba5419e07a8004a0cb19e41a143f787660fda381c4a504dd00160028702a0bf129c0e58570846b07a411a4cd38fa213ba2fac5eb20bd178e2f585e30bea3432668c40b1e512bd6311861d19a11d0e3a185e10bee2bd23a1caf90bca334a17bc2f70e8540fe08282f8883b0bdc7f7841d1fe50bde17b903ea0c3417c66785f715e5417e2fc85f516552bae1ea83d315d505d64728642824b04940ba483f81fe20fa82dc4d908b1416633d83c1209b166401a4e51823a4c7a4fcce51209a27ac10789f8a09b08241058a0c9ca3273c4f1821113a133fe08a832d029d18be34e85cc8c5b18b4072862e8c0f188c37288550e521cb419286570b790f5e2c78d130c4633fa022c41308c60114078848b076639443d6938f0c0e1f2c1eb8513096d411e045806903721c147284f578766122c4108721271e0fca4ccc68d0b1e26643534e498b6e3922030cf5700c20574036806b02be3da281bc559035140d62aa843a9fe3133c2764fe98dc6495c963499183ca26427d9c12716a93e8629d81829ad34fd43b28d689eeb064c0c690369ec701b428580df01b630e42b84f5782a20182796d21d241a18248e04f299e52105c20d923c9e53488c21092288edf005c3b74eb983263ae2790c08d03d2005275cc0ed01453a362ab8b528fe71554223472580de1a742e945ef88123dd22eac2850149) (q (ReplayFast.packedGroup 6 0x1a9638686a493671fdc9838d13135b4de410182610549246648c89ad041e3acc4d985f71df944a62c7885310aa215c3fb872d0e1644a2a44c69f0bad52161a286790a11520e168948183fa09ea875c55121d50f5e34883d6906b02cc41a53b98aa24ee22eac0ef0ba9010607680409d33151c74c49b98a9226e2913c683244d3b261258ec88e9316dc3a48e48a4c71a04931547f8cfe1512a3ec2ef05da039aa3dc04f00fd49b6172926ca8f304cca1d4e45825a3912a3bc2ad05560bb413d510981524422a3ac0530101250e0498942a8e7024404b8482a8df052c73d546b82960d0aa15d429285551a633c8340817303fc05c400f81de003a880c0d72201519e0ae81511eb536762a68d9c8b97172c33d484386ce210aa32c4cf09e145de2ad8584a2e71a7c2e9516ba2d645cc8bb535188ae0042999c1a9034a045c6984d9d9b3a05fc01a52a1a30e092c7db51ad8d424d428bad1751fe6092c8d64cd58a3e3352143c263050d3a662b28a169d2f3a5c74c8f46913709ac44d8204a37f0c04a3151b78dc2457220ec69d083946d61b792a0a28b1b2c0d4514386de4cca439d1b510e6450a824d1bf23a20a048274df79bee46dc82482852289512e04b944aa8c70dbc1af51738dc245caa30c26b0022397c111545f8196035c178545386a60cfa9d8c6d92762069298cd163209e0a148e8489ba632226c1408268a89f01dc7eb41c383861e22a00cd35034a06a40499337022e500402e801128970efc01a54499ed2511e7a8815720d13da60a8815d1ed1510e167827a9cbf4c6472f426d8c1209b299bc033005e1ae43c4933701c65106a4b8010a87b3f048e8824f2321434e34190d2a8733aec6a752a1a6661e7c27f417f8a9a05fa90ad1f5242a1b8490c417f89ce05fc95093eb9a76113a950c54d27d61164229817f254105f60be8458a84f00f419553fb8d3e50a433d4c1fa7f6307aa01c36f18012acea13948f156539a6a018f7f1cd244caa1bc20909fd50d60e5850aa8670344067838aa86347448b1827f237d50be1968508a85b10242108fbaa8571a8420e5429861a50a23b1c0590ec5505626f93eaa8075054a015429861e00d2a13c37106ee2b1aa12c0611165508e16a82409fd31a2c7f4541f8aae136422781971871307e62f8377183d506e8c8916304963f02a0ac25504923e4aa09d1d5049e4652a07c6a109c60c3c33d505f8aae137401a813509511d3682f857103921d32355c3010d55502e05988e893e31a0c4f854098a223012a03c2e5154d500e8bf8e691f554ffe18883c0a7fb017409f4c1598a60ddc60a53fb86e20dbc60853f7829a303a9fac72910a94fce2a991dea7e3046408d867aa7b74f6c8bf82531f554fbe3408750906b156441a53eb8a9a11221e4c4e107914fa618082ff18114f9e70693cca7cb045c0d253e38cf6047c28453e1815206929eec36f15354f6e128825b1f254f661148b8ca523143c9174f1b85ca207a419c8331e3538de30e87ec9123084471b444ba522224422592969ec719fc7b153d78a3214845b353d588da1b629e9c3d325394f4628487f10a0510be21b842f25194f3e1a98342a7931644306534b894a4d2a9e2c55b12194a8e10892a2a26b1fdc89a53c18dde4f029e1c6eb2783154c2c553bd949614ba9ddc8550dcd4b8634b86eb25c14ee6375891a8cb7176c30d865aa767155c25453ab85fe4e929d4c12726894e969c384a8a7431a7433d904d8b2e41329cfc51916e54e761ee843aa20b19642974ecf8d1644126a5cecf1a954dee33f8211108e1c9c95f83190626049c32b937b0875068602f81a08e5f0bfc349872ea737137c47552d58c3a17b432d47cf8aba4b543e752578cee18ba32dc67f0a8a1f4c92b881b0cb6190c13f93789ad30ac46b453999bbe13c29cac2ff27274c9c9c6c12716a523fe47f8818a71717b455e40af815e40da9a5c09726954e26393891ea70f049c99351e385fe478a97cc20f25f14e162ec873495ab143c56a46dd8be601dc36e88708ec3016c3b053838ca214ba780c5130262211c99392c51e014dfe172937e813b04c404e5381826215f29bfc5ed0c854dee1e585a4a6f3164430753778d064edc3299326a6eb0844928cecf1bfd1e861719251072b1e841ca537391ca191a56ac4b515a94dc62ca86950c363fc611485bc8c9713c432589389aa73fc46a9536f8796201a60ec13126891ff660e87b708491b763fe86dd08494ab633f92aca6d719fc92b522d8c96169a829c3cf245e48b422f9052a6d3068c0d2936580aa04fa9b1c2ff1bd91e8638587a0a6c3145c5e243c5878a115a9afc2e305c22b729aec2e305c22b7a9adc4a312dd4d661708642a6a3138433d534f803a00bc09f4ff18fbe4b147f8534985ca2a329a3c059034d2a3e5af82e5151d4c4609893269a77128c2294993a62234ec4c94837906e1ad42de4de9826237a29a2c2ff264d132e26592c6a6871874320533d8a0219ea310c61d0c414cee34e85712673129c2eb53358d26181a999c2df0729369e0488097019603646d35331896612d45e0532d89661902994c67d18914c9e341929aa64b0efc229531d8d16391298dc61d1e354c5e21e880ca627155c40353118c461784320528984124a22985c68f12d53bf63458efca6130efc22b525f89ae449277ed3cd24be20c432b8efca60b) (ReplayFast.packedGroup 6 0x32642b844938bb2254c34b80d901ae124c75a49538bb207fc7978f6f12ca22ac4a985f312ae4b840ef89629edf0064015821f012a024c1b7897d120e22c41078f6e9e5f0064015821f012a02447978fa51f020a0c7bd8f8101ae032c12b82f91f593dee06b80cb05f241aa7b7cf6f06b23dea7d3c09701263dcc22a4f97933a270404b802d003226341f683d5087a3f4a7b9c0d9019600b400c85471226152c26383ed08650e16a7683851ee627327c1c0d701aa4cba7b9c0951f4e025c7ee86091fce3cce06c80d70c650e160498f73012a3e9c04b8fdd0642036406b80d50bb21a5c1c283d90d921bac31980bf1fce3f8c22a94ee870b024406b80cb0032025401585d9070a07fc10f8f831bb2024479980951f4e0a0ca2f88a104ae3eba1c2c5a91c02035c015823f1f2e0064a7580951f4e09341c293af1db90e1604a8fa703d2024c7b980911e66035c06a82830e8e0e12a76d4ed0bb6179446343b589be0ed2a77c609134d53b646680d7003200ac1208f97049a53ae10f8f82a9cf280c3e189d69dfb17c477e4481890a12041e5843911d953961558101820202daa09c5eb2825538e6b38f1129c3102c7794dcb8bd217845f9409b8056025400c80911b96026aa6fc0f701ea3a42118c1e5049608c2981c48f07f14bae5538beb04162cfa48cc2e512311e9602f87a507d52e0e98192eb17050c4e32b8312a9bb1a142ff54db8d0a1812a6cc20b167511be2378103093a1312a6bc1e529ab0acc11754d388e60fb2a15c435086e50aca68c4791195222607881bd08be2222a67c58f1b85532e2f48cc2a98f298c0988a12a857040c07f8436a7cf1a147ad53738d3e0d128c2c20f27cd3fc634a8ff0935b0b6c4d65159841637fa3cbc01d0f2d02f602a80bc879b0f345a94efd841e3bf26d4d42b006924669b985a68bcf0ddc34785e7123236a49e6513d8ab6497a48cc2291231271e89e89c71f1544f689e824f0496456289ed13d04aa4612181c3030629518636186bf054a5182a62c2e5151513561c982b509a94ed62a3855303052d5e36986d7055102e62ab93b4809b013405c4b3596ae2cd41078a8482ef0d6424a860902ee076c62e54c3a8820efc00852af89ae2d4c21f805d255d164e5aa854f079b017421f4007850a004c003874f277e16cc2ea82170b260f346e154c1822e046c22c54bf8aae10ea815c193205552f60c9818d204d001624c8004a70703ac03c5245836203ec399523785a209ea8ead23722ce47541249194a46f48dc12b824d22fd48de8a5825122651b8e2ae92550fb64e0c371523587a2167a8d2c6810a89468e8ce91a3246a16dc922519da46e46742d591a4a46f16bc2d69236a05f06340c9902ea0ef41dc806506fa0de400287dd013031e41ea83ac18f20e941de0c79076a0df063c8374749a0164004806849903ca0ecc2008748a05706348154f5ba1f63d6c59585db165d52ee5958aaf04222a5aa5bc20904162fda87dc5f70bd217845934b3396662e5c1048b4a9667083c1058b329aeb0ddc6ba4f5b8bda179468644418882039a3b9c1e10c161dca74fd0fb1d3d3cae795816302ae43d2795d4b71eb53ace79581631d6552de0ac8fb0a1f7058c0ab90faa96b4a6463c54b38a9e2d5437785850aca04540e4805d01324c5409c94b186ce06927f1cfe30a523f7229cc4a30a7152be0fb85c50481424615f82bb212152b62e0867aa9570fa401881388e3f0afc38f54a9876e12441fa54a7819e038c2625325893a4c92a50c01b2941519e183835ea0b7416ca338f44a94b041c2c540c183ce09fc06054a180620fa29ffc03300624ffaa4fd2ef0b155276028821ea937041c21684c90f16130424e8482a9331bac2c55273839249caa4ac1f7059a08faa49c0d1251952468718245024203840a74701820a1c02006c04f027d002e00583f5001a004c1de4e7da08e0b9473e527d8596532493e47bd880e1ef269dc3bf1a75383e16a82448acf159c70784488443017c110548f825e13caa46c5970ba50f1e33a8459089e0f1c69d4b8596f2144c5c2539f8a3e4e7a70bc6230bc2385aa45c61d226a37faa09c4b107a24f6e32088e50b3d4ed626e843ea70f1ad442b437d837e0df4967537989c61422986d047276a247a790c67d1e414b3e07e848d261926b62c886b10d7626b42d05137a26e183294bd2970a052b4e3f5885315a615ea3e0c6eb0979000e03893db28250006045800100061f02965c5b70b5a4822833c2b320cd36b63498dad25a548c603194a0a1c707e4121506b812a024415188a0837b12441db83f2828f06f40a350638206127423780b7003e114282dc15d02ae418a820c54920b53ace0ab90e29d2703d403c4e05841e3812747c06d1d1e05740ab906a9c8b4104429499ba59e50ea4b4c699130524c609f8930929704cc716493f86020d7a494c51f1c892466183832491fb1014918482f8d32246441789290d321a844a582ff270e25a2417c9190d3a1a8433580df01b620bc47e893f1a9e15c42a493aa9277155421f48fd92321a8434e882f0d42037c06d8d4f0ae226e41e588fd0a9219ac9d548fd933224ea417c70d124623f4965882f24aa353c2ad8e8892331c3448c806d00d6008c00b851f027e512248cc6990e1a01b4035899b1d26144ca2448bf80de01b4334c6770cd20d0a386c919117d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404423484529e5f122c8064f298212404401e85a906564032792d32b00f13c7680881071e1f3c8c772c16320253ad68038b811ffd398600c80970196000c807901700fe10b48088e3b82d2403270dc06b020a039a6fbc40f202537560c08ffc9a3b023415d93968f7318fc80b4169916203ec0348489011e01ac68e9005194605a49cb81b1036606b480490151ffa024c31e90190b121ee268ec82b1a8e03ec24490130f7a05a43e54ca3855e0ac415982b720064004a57901891630ffc805805307fa02020fbc1f703de0a8c808848b00d209f407d8ca306ca0aac36981a911620e6c80348b183ee400c04681e3005e40240d882bb030251444588ffc994707dc0f78701054531f68018fff200a0a8c13f82571521306e2168082970b01ac2dc8e2720021d243f39002967718fc8024a4b81ee01e24f9c335200d27361979006913b023444e437f86fe18ec80b49c984a2092412790171ffe3c8c31e837f2021271e2db8499271e4f7c1fa80131c91271623493248a7714ec3c449c1835a209c7fe47e78fce405c4dac24d015a3ffa3f3d00d1056402c082808d0582019c2db84990766401c3f3900901060ff421683f512ae40424d8c5b7076612641fd49ab8f1e24fa3b9c0c3072606c43b949a78b8637524cec99d1fae102c917499d87fe10147f648e3a056238a4c6c98d18360ddc62c498d86e20dbc6054981983e26041b7852306e250224c0cc150a22259e60c837718ad254e2888bb70a2204cc51f49419946291c0998bbe91d74e7c5c248d791ae27cc09889ea91af04b40978b3a82fb15340be48cd9aa222846ac485f90be3ac2458d3ad0e8d22ae34283531b05050602a81409143016434388a0914f01740a048a1877e534a442c511163d219634283531b5d217e0af8dae8fb31f642d685af1ded1f6673085ab1c951c166b0815f1a5d1bfe34283531a911a7e34f9167232a092c7e2469f8d3e094c1268f7e8d3f44cc12c8f928c6f29840988a0e8a6f071429b93408a7309341298f8c8a5b133c525852c8a470dbc1b88c0888ab11540ef81d713ad115657081d513c111064e384550a4611044e384550a463df229ac10728f5124e1b8940288e32a749608ae288ab271c12b8259049a3e42220c2511ef1103620583ff1fb10e360828082870b11c429a853884430fac0198220864f007401983ea8613135c92042f186de124a0ffc133264d06d67ba90fa8007221400140d585060a0484040878cfe31f2031c61524c900860ab90f6801317642088f2880070e1406b80cb064e07fc00182f91c75000e010800303fe032c06b82f104b2096c03180970122021c00c80950056024c10c80092296454c88c9151207645041208335065e12441db841101d616a486f914d07ea06d415d8704817f386c836402183fe22ac453868306020084093929a804322c4048809303aa0434432400383fe0d24001400981ae032c00c802b05e2086429140038042035406c80cb01ae11040ff85d9071a3b942ec800901b2035c06a80cb012e024404a80930d8e1b2436586eb0c6602fc17c84550552000c06580d705f222c4455840d114107fe2ec81ff1c020c241b1452384a6096c12c91308a03124442f4169a71e06f20b3c16702d21bfa261cf1d20ed124e04880951bed10361b7809505c634748ec89b10aba269a1ecc66d20e10ed67ff859d20150e161c280cb00324a321c2c3d9076a035c06a85d9070a27244b381ff071626041b780d7003200ac12088cd043e3e541268f80870b0f641da83850bb216bc20685df11ae035c06a802b03fe0e2c12088ab1ede3e52206c0d701aa00ac4e0896503fe0e2c4be836f04823e521ecc3b5070a10342d783d91389110e376938487b3035c06a838f07b1103606b80d90c6a035c0158247012e3e6404a84431f4616ac4e243d99b22035c015824701b2025431b83d9081a110c2d7894106ee259a221cf8f0c123e8a206cfa50c123f3a1ecc0d70056091c04b8fcb1eca3e648ce831f12810ed606b80d509260ed434f838e876b0ed42068443028a1764799911f0b990ed604b8093076a124c28085d909861ae41c280d901ae03540658097012602fc364854b0d3a3dcc26386330bde17444c38f8307b1140604b80930bb2151c227866b0cea3ccc2e644c39226025c016801901264e6c1f644438b520e1475a84c3081a244c29280971eca0edc24880911e4a00b400c809309be0fec47587ad07da53342218f60881b130c06c80d50bb215c44a9869d132a27044c6840c8987124c1c280d901ae0354048802d0032176434e8501098615c44a98573138226ac4da898d081a13a421f8b5307d2516c1fe85231e7252cc1c54523812e148c3ec934d037a3ef24c6c5d90bd6261c25d8436881b26744e08385005a00642ec83ed131a10d41ea8987081a3f5a4dac5510a9e3e5c4e644c381b2032c04b8091005a006404989131b323a6447586c907da12f421a899d136a26344c384c30a1e414a75acf0f0bb2124c06a8029029e036406b869f06763ad2787c5a9070a025c04985d91eaa3dac7b28529092e0edc7878f6b012e3d940498f550a520244792802d0032116c22f84611ece3d8479783e91f4e26aa797c0971eca024479280d9019600b400c845b08c23d841f492e1098d124e249832692c74e3c1fa49578f3249124a9c0d901aa) (q (ReplayFast.packedGroup 6 0x405c8529073200a0a8c7ff825704fe2a4a009c169202e1864001806b0026174419e805103de00d42cb862e867b18640b485d11eca09b215dc2b7272d09b60b49017033e404497783b51ffe403424c900b08060ecc1fa87ad275a041c001800b200631f40f385b9058e127480782f504fa09b20cfc169033d0ae60f7949c82d33d840b4901103c310b421441698026002c0f081b3035a40547fe900d02d214ec80741e180160784802882b020a398415d82710572406480a84a32026258c5c283a51ffd0aee71d900e857307848028e61001609c480c81e1200a20ac80581050ac6020a138c4a50596386a0f0d00d03c2402c117c0530f5507861d983ff0916328c07d90130af2401c034801300164c7c80483f307261ec49c7860b272e0784045818b1ba9085e24583ff0ed5067e31c901682f7042440283a30c2a0bd20a3c4c50aa21322063c109092d004e7b0900d002609c480c82d520020b4480181e9003603441659005057604747fe82d720120d6410b810b005e2a14063817b0e821d940cf40c78036004c068827120320b5480082cb200a0aec1689003057207a40a3822f251a3c8c03380f9042e04747fe808b0a4a0cf438a94510922122c1f8900f2022187c93780c6867b004c138901905960b5c08e82d11ffa402480183590036034480282d520020aec54281e9005e4eb40cfc19f0e8d0aee127928d1e450ae6009827120320b548008067023a3ff416b900905a2400c1ac82cb200a03e410b80e50116051c08580310e9e4f7c9aa8723272d09c6138874f00260ae480282c72002019c08e8ffd058a400c0f482170116051c15d9451201a39243f380751e4509c608e8ffd00260ae480282c920120b148018359058e40040f4821701ca051c0858031275a4d54138817b0c12172a15cd00d067a400407c83bd1e4600bc08f812107f6401c08e8ffd023e04840a3802f066a0ae412143fb9ae235bc12d9017200e0cd412185c729590ef600980d10fc90cf64e482bb01f2006c19e8f230c7618f480b87af20210cf610b8067023a3ff40458147272e40346fb89c6842f04740d68ffc83731494a3840138016004c804814b071d004e08e8ffd021600bc00983fb0e7e085c25384a5202a403c0dc83590779085e1fd873f00260cf408e8ffd042e4004090811f005200bc6b88d6f0b6216a44d3900d202e17241de81b7028e042c0188359113a1c8e0bd84910b971494a38900e8b93002c1288253200a386c79145b18c6a004a1fdc013067a04747fe81b7042e4004033808b028e16c47978013023a3ff40db808b028e085c8008067067a16c401480230016121c07383fb202a1d4c01790110b6a041c8028f23049e18d42d48edd07790fee2468f1c867b008c014800b01d203ec07384a12021004e01180290016406400980e901f6039c808849f06790ef613d90028027406408e8ffd036e085c80080670116051c15d9397271e40342db89b110920fec80583fd00260ef4a3a80771e450cf6370901485771264806421793e6085a15ccd6f1ae2172480c84990b52022c34e867b0b82405c20889c126d9085e017823e828f0ae4157802f047e0ae40a39019058627320a3c2b9055e042c01782170942129c2529011201a405480782bb048e0c6c2e5833d1ff6051c39b81bc867b00bc15c82af0576091c6b88d6f02420cf419d9009290634722e5c40b11623c8a15dc2170b52129480784a7202a403415c82af021600bc005827b20060aec804838f0e460c6c3a28ffa842f0ae41578023005200bc00580e704f6400c15d90090482085c75a45c98b92172a15cd0010572400c157802f04f5347615d90028c4f15943c4461f849e3a4a2b1c6230aee06cc2ad900d0766122c1fe80fb00160fd43d8861f2026158c31385251bf63ff498a850a92c7402c80683b3091601a404b83fd01f6002c2518e5b20323b9403581051c3616e471382c92002400c80485b70362258c68e4ee5895610c272dc4a30956002c1658e1b086126d60829458892f0b2ca0c426d857a09b2214c1070105002e005900c818f00fc805400b9cb640047aa8ffb038e402415f81ab03823ff4045800b202203ec03384291e46102c2459397271e038c07080c68853125c005901109163d547fd81c11ffa022c0d58e5b2002019c07d81c720120afc9cb938f01c603841fe80c787f221242d486352031002e72d90011dca3c8c7b99017001640144da9013018e05647fd40c7801640147728f23018e3dcc80b8e5b2002071c05690091ffe0afc0f28f67045d031e3ab87991ef23dcc80b8ee51e46396c80083fd0852403480585af07ed002e7b990171dca3c8c72d90010356094415980f91ef20ff4214900d201616bc1d9800b0f0e031a7bccee5092e3c8a7b9cee51e4610b424bc0cf0105031e0638e5b200216bc24b8233202a07240e58ffb063e402272dcf611dca3c8c4f98e5a939b27348044a85a0063ffc80282a304fe2a1272dc0cf01c2396a7b7c2f520093dae0e394349ecf16bc806428f851e0bd207bc0f724613d96a4a89f31ec33fec7aac15920253cce3ab879907ed3ca60d781b11ff60cec80442178b8a405c06980cf01a2032c10b8f23020e386c59dcb3b2021085e0f38203201a171480b85a901d2034c01e841104b201e44288715201e3ca42d9900504fe085c1da863f077e) (ReplayFast.packedGroup 6 0x2842384c70925ba2ff2352c6a50d262fd433f855b1a8e4eda579c5d90f810b3e556870917fa1bac352855b15e62fe49708bc90bf233fc255849f1a7e2e6c6338bbd1ada0b6c1708c7d168a072c1c780d1059e23442624d6d955a1c245fe8af317f24b845e486a50ab617e467f84ab1a7e2e6c323881924aa4b4c6a3c3771755319e48682e518ce215a69fcaf317f21c245fe8cff09562ab49708bc90bf24b745de82e50c8e208c383937d175533fe38493c317f92bce2a9870917fa2bcc651c4ab29312bce352855b0d22188c55685e50fd927b634887c58c4644a4744453b8dde154c1b387c50a75264e69f86a68e13498479046a58d4a2ab43758dfd17f9182e340860a8d4b1c246518bbd1a22284467f86a517fa16142a7855117c204f4097899315e643349708aad13da2f241f28bf5020e0f4ca2749938a2e2f244c98bf493db2ab457992e11792020c03b8f5093274b745cd92e117f22ab4311858f13621902352c7091a22284467f868b0d4a27b45fc89930a322f845fa936f170927b667f89ed1a3b1a7426b850293db1a2c5f0851913d91a962a7854717c22f9c28c84cf025e1a9267fccff24c22ff2688c5530b0933fe2ec84bd0d2e2ab42f28bf8994707542c28553142131f616d82e107560d945a2470989561c245f0854f0b011d3e30a8b448e1312ac34085810aa615442a38a1117aa2f9c09787090e9d2bce5fc862d0c46435a4ddc58f1fe11d3e26784f107aa2fd22d9c9ed17f913ce27992388b4307d463c42158422344a095c5a113762bca010c61d0c46344200ac0211f6d001e12481e500ce0a1402180890e9e001c9df85b3002a02ec10a830502564c9a0e3c1c7067606222b7c5950c5216f20bec56f02f905d617081749807187489a893891ff23fc3204b858c46100a5bbc08d27f12dc62b28825138a160a5b3c509022a4f4259dc5e526e12bce180831695d74a5448f4a85841e4a543e1424785a6091a51ac12d268927ce2c78744939b1a0451a43c389ae2d4c21f805d07d200c41e183bf0a0614240e4931f029e33fc008898892c7144c4b1851d0bb22d9c2fd8b7515162ddc348862322523a242ad855d0d322dc426f850293931a3c4e3c67d1b4527061bb8b5a936b083c45849b1903a1cb47f849638ae623aa407c84f0aea4a4a388c68b09fe203c3bb85750e2122c634185430ac21ac437d83130b412276a1d89bb1271212618086d7274920d628f92928f0b1a4c17f86830a8a4c9c3c28151180520ae3419380901f383451548018d063c023f3d2f70dd11f960ab81591e711f76096813114751ee609681311459172e2e5859b257a378a3d9c5c51c1d0d7e97288530f1a1f74882835e8c5f128c31747b19faa117c7e9476590d6440a1aec76506ba2c023d7c05d241a0faa140c099050221ca3d5cbc70f0f2f043b5c3d517850d761ae8765079e2bca3b2caeb06b918de31b812f025a2f7a228c4510861127636b86cb0b09030607c839306b20302228c49d08a11d4e0d280550345140604785008e9315a42854183822e060a3a1c055016d178e2f187428b47083c2d183188e8f014404041758bda188c0ba90c08a7314e48d9917b04963fe229cc5391f46096489f424d8e8e09343a485771cd51d2689d82531f11093612c824d1f3e15dc7cd47478e8e45e42bb91708e8f1d1c3a4824b0aee46c23a4c5771fed1d1e73391a88e8b0f542cf474187c640d239fc6c909091cde1b481a28b4726ec2d14395872a190a391c12d264d18be1df94708c1704bc51a45cb8062007c09c45c9825e04c450545c78b8e296c0968bd88b8f04bc0988a088b6316c41408283229e118c8aa45b18b620a148dc8463237516c68a384632291165e0e287888ac74a042ca880e8a771bbc1b383a889e7267420b8fe089ab0d9c0c044978c2a1312201c5db0b1e4f6a1fdc5e117f10fc60849284877b04cc73684f2876b0f2c21c8834816b040c05a43a38c2a502a1bfc623103d0cf64179438857703e415d431f83261352168c36707550af63649144851f03ec400427181a208fa119c03f082e292a118c1ef1a49051e2628147099218544b941f7a92a224c155400b80163c3a0cfc23102d300f4792401383f20902005c19f0b5208cc00582712009002e119819f0b524034009901902d2405c001806b001607dc80884a125de039c80582d505a2100c1d99001200609443c38edc83ef05a43dc419f82d2405c0cf900d02d2405c0fb90010b5e004c80c800300d6002c13890050c7e094480884a125de039c80582d10806400c7998edc84e34034009901902d2405c001806b0016031c16582712022039c80780fb0916102425383b7202a0fd42bb938f0f9612dc6a3826d80a64a320fbd00d002640640b49017000601ac00582d5284608cc07384a1202207dc31f8f6e846705a480b819f820a041c59d401382d2405c00985ab2019004e0b49017033e40449779013002640041198fff049a1d22119c19f2022403424c8169202e4bbc805840307660fd43d992c9002640041608233020e0dfc802826d20063b743f390071ff60c7c80482c9136908ce0838169202e08cc11a8251049a400c8028fff04db0b1414740138026268c806849902d2405c0cf901125de402c20183b307ea1e640348d7320060af419e8f290e6603e48028d6d04d90cf66b9900302d2))) (q (ReplayFast.packedGroup 6 0x250462f483586d2119c0ef90d3108e4afc6768bf1191651e453a482d905a147c416868b0cfa1b5c26f8ae708b2156c2a28ad3265120b61b28835176e315c1808369147e1b5c573882d03fe327a416cc5709be11642ad8c39024e20b45db830118320c541bb92e70eed20d633e86d709be2b9c22c855b06ca20d463592df1a2131ae41a86d709be2b9c22c855b06d231ac427c36f109d20d636b84df15ce11642ad884f1e420dbc41a85f7159d31ae0ec8a0095cf0da441e8eaa95cb3c246f591be93e727cc6454941928250ec5df4a739c0e284a3d1c7a32819297652e8c11183e24fa52ed40d13e7317c0ec8a368a0b1a0c09990db146d119e1b484670d32137c74c85651add119e1b4850506ca119c4f98b9f140207645d249f386ca0da428284670dae29cc4f98a5d06d21b5c539836518a629e60ec8c7494bb1b2c36b8a7308ce27cc34186990a8607fc3588657097a17644008c6b0e8a321a4f9ca31100228b2233c6cb0dae29cc52e8a7903aa2ec45db8bb30d02150c3588467175e13f439a8bb9177617644f944678d020f3c257850f24c6064c2334a5d94ba29ce26f8d6c94bb0c0452e81ff14e529763f38a5c8a0b1a643658505097929e650581df140529ce5ac812d14bb28ec0ef8a5c93cf04b43058659264d1f9e18093108d4f1a043418bb28a0b0d941b485048c4347cc8e5863d23f514164f386d709be1a642828d071b3210e46b8855b0c420b3c6d1861d010d18862ec86830d4e1f9c3108591136a2b645398ae08c4332bc3108c948fcf32dc4da8ae68d4f17643538a7915ca1f9c0ec8d0295cb076458f47e78d0617643f38c6515ca321a3f3c5d90fcd29e64f18a3314f21f9e172861d06de1f9a353cde30d4e16446fb8a311baa0c0410792509bef16444da89d914e7187425a91368d4f1a9c5394de39bc607644da8b229bc716440ec89b51bab2b3c1b7861d26412b961728eb894fb1a043418aa293cf1a6426f86d70d9635c46f1843913ce156c6b78a1693cf1cd42ec84fd0f7e2b946ea8a7d1bee2c8c0ec89e69bef18749668087164d378e26f86d7089e341e41e850894fb1a0c172881f0c46187468381d914f937561678dd505ca27440ec8aa69bab18743f3864306de206c8d28ba295cb1cd42ec84fd15ca2a745dd89ed17712b963df87350bb213f434187d30ac2495437d8ae5136a267ca1d8c5895cb2b9495a8ae699ab146466a4cbf8a2e144c65f43bd87a60ef26d1cbeb141a07645dc4d718aca14126b7c83d0a0d35b634c92af0a1120b661c84df0d42142408a882c8a0b137c50b883d0a09266e4cd8f089a8f080c78a4d3f86de3b3a688cba51e122eda67fca410266328263ec6d706d253044164c67974e31dc6438a3324f6323a2b7c37725a51036348856e8813102420643098d0e0c22624c5f12309159e2a3856682ff00bc0bf4bfd86ce44224dcc5531371003e0db800e97f31244781439f88420e7a5fac6ef1a212fbe2aa939c91374d4c44d4be781223aba01cc03927052f8634e948c97ab1bac875459389ae164a5e4c1c126292eae92c81170d86061c3608d35012600c4a2081a9059253a25cdc10329a12d1626f933a955b0ffc7ab4a4b86ca51da3a6c4a70e991dee340877a82ff006c0bf4a118d8650024dcc6cb18751cbe341872e90fb03d443e491b8aa2246a4cec30d260124ce10d821f03e22d5a426c67d0d062fa2416c139027a01744dc447380b20efc23983e8873f00f412c8a4a87330e641cf86d88cd719ac83244f389e62674207840708023f52279c4f3105a10642098fde905b488c20f8fd089e713cc91247ef909a48123f4c137026a41323a7c42d0856249a384c3cb299d1b7616982448d4f075c0ef8a448c9f19f42a185450d6220c4353864f0ca6167c99383cb024e11122d9c2db0956191a1fdc3c309f50b3e1678bef07f620b2221c2db05a10fee36e8be10b66135c5a28bc9059e2fbc2218bfd0cfa1efc5ea84b30e1247145fc83fb0c0f188c6e644438b662d145e486ed0886181a36ec7ef0b6716cc6248bfc8b671bb422185b30c0f362c27e834717f22ab45cd82290d2a2eac1bb86068b67110c63e8a11179216cc5f086dd18ce2fd236ec2cf17de12d436e87b7084a057493146dd859e2fbc4998bf48b670b3c5f78bc9096a31f450885b30ab20d9c9898b53079601740408bf5155a0d6c36e874f197116ce5ea8e0717fa110c37682cf17de12cc3f4855b0b6615ec32786910fd62fe43fb84fd179248d45fa47e997aa381c5fe86ed059e2fbc2598cff17ce15742bd87e924aa3a245fc84fd0982491a67fce0717fa137c8924c498cfa49846244c7d859e075c5f74c6787960f4c9898be0977b07c491b4b45859e14745f74ad58c4623fa416c1df17790a360bc828c8e13156c34585b28e03186441946e7905a14222d9c5b317e91a9611e941c8b6716cc2f68aac8b671a945fc8aad0b662f843738bc90cfe15141678bef096a1fac28e857a8dcf0b3c5f787bf17aa12cca3f881b1062214c32386e707260dac5de8c7d0dda4f345fe45b38cfe16cc30c875c8b670b3c5f78ad517921c243f785b3095613f42fd924d0dda174421b863d0e0247aa3f7c2cf0a262fba384c2cf17de144c1678bef0af63d743f78bfd0e1613f432386ed05ca2ef2352c67f25be3a22167c6a517361c245de82cf03aa) (q (ReplayFast.packedGroup 6 0x289428c8a1886e7059c1b28d3686bf10642008f4c860b1e4c37e86f310b64b6c29743038ad64fda16bc16302be056479d429f85ca27a20f3c2411ae60b1c151416786d204a40f38167053e0b5c2f3849d0ab6213a16bc1e702520da40008167053e1b5c365917705ae0c0c28c81d5140d0c0e0ea8a1285af0dbc9bb429f8d42164c5aa8139022a26520b3c3690dae074464c812906d204f423386cb0dae00042c2856b2682156c47b81e705ae0a7c0b382e503aa4df452f879d041e382a16bc36f06d20b5c9be81d505ca274216bc79b24aa1ba4157c61d059d059e58489dd02da059a14fc36f0dae1b2c098816302b2162c0f08f4906623cea0f3c36903ce32642ec829f13aa28044da8a32853f0754094429b8c3a373214ac5e920c1079e1b486d10d86079c2c98b55027251bc14f41e7800204a41b481d5145a146451b40c18d420302094c29503ce04a41b286c305360abc17e82ff13122ffa157c12916aa049c99381e6853f503c09c429b82522d540938b5903cd0a56094885d0b1a079c36b836506d207441e58b55024e0a545ac8c58852b1a0c09385430ac21ac437d859f0bd238520f3c36506d21b5c09481d1039f2efc79085e9177105de65089b515b904a624e800108ce0da41b286cb0ab604a464e85190a2e32b46498c9909fa17646538ca913da2b7a094c12918a62ecc3918a3a82cf04b436b86cb1932058c2c581e11e7904a63658129144e280c28b87dd0f0a28e4a1d84fd0efa290452186b10b1e539a094c6cb0252146428b8c5f189e326427e85d918b2316c4f68ac68253133c0b6852f0fbe1bcc95f8859025214644a04129a8f2145c5d784fd1d122eea087c16d06bd0306284946905a619aa032c13318f500061b486d70d9601942c98b5510ba04e408a8117000243742c592ef02ae3dda000c06506d200045aa85930272045442e86d70d96162c9778b9b031e1f9481140658002119c1b486d70d9609f409e849d0ad615a49a0806500da030483d90c9011601a42c581b520c60a5414f829b173606b486590a7211a42bc8628491076e0ac40f3804b01f2059c6b440c186d24d0408c85c702da44ac03483690232171c0b6887b268204f436b86cb0b1606d48318295053e0a6c08180e7055e44b48919121223603e402381e7039e04a4280406588ce0da424e856b268204f400083650dae1b2c032838707160b2418d82af05ae162c0da906301820464182816d0b8d030683d9069215e435c865808b035a043c07c849526cd019624e856b0ad2000436b86cb0b16119c1b49341027a0d940da809120c60a5414f829b02060c0c07380c105aa0dcc83d90bf20d2435c84690cb214e01940f38176818303041b9c18d060b054486e40c1a0f642fc84690a7215e427c12480c0860704f4035890f288d0466096812f174500061b4836500021b2c5008a030dae0c0c5098119027a074626b8d6c8233162c0e8811886071b5c365884883a32804501836f193223dc1a48331217e05744cc41199402280c2c294490ab6041c69f8a1318363262000c36906ca1b5c365849d0ab600041b583872866162c08c8ecf146e074418141198dae1b2c24e836906ca119c00094330b160e1c2ad81191a7e07445aa88350607326447b8331183651220e8c6d70d9612742b5836906ca00042c5838b059228a409e84d719562e6c39e82a282331b5c365849d0ad60da41b284670002162c1c582c91452260426b8cab16aa0f2c5cd81270546291410192e9148100062338369093a15ac36586d706ca162c00084d71956164c5aa92ef024e3aa409c8029022a04640e8943b0df620ec51583031ada291a181c36f03b5074651381d103b73f340ab90fe83a30e4c1b88f2b142a16d435082c7068900062b593410ab604f44f98a2f144e21d451687b903a2076c26784ef217e41ec29687d706e6432437d8491062a0c0c00083050a0127ce09e898106de4a4c85f883502ba32644ccc1e11f99260651e8a3b0fba20b2424d1771a7d20d653685e714c628dc416ce6d1bc91e1651e8a3b148e478450145e7a98e04bc0968be288cf1b2c36b8c3b06ca0da423384df0dae20b434e86a10bce1e1441a89811332076442493ab1429266621f83cb03b2283c4cc8a0c93030d941b48467105a1a842f387850cfa1a244c08b9f171e0ddc9db8c390ab631f24c0c4df0dae2b4c9d58bfe906b20b435085e713020d941b48467105a1a843c2869d1069260636b84df15a64eac604492985fe24a23c2c78514ea203e0ea8cb28f0b203c3c28a4718be1c8e18087228f0b07643c2480f942607645df45e7905a1a84344846706ca0da42f390d313e6287452e8981101d297652387858f0a289250ec6d70fa64f2c0ec8981276e156c50b816514ba24fc703851118a527ce4f981d91439260660f89811c0d28765098a730a22281a4f9cbbf1c0e14445d945e788ce20b434e86a10bce2fc441acbed174a385c5ca45e7905a1a841b493e90bce28c40ff8c748bcf20b435093e908ce0da434e883503fe29d45388a1d0bce278241ac82d0d42119c34e8ced19d630bc2f38b0a905b2b9c2338365105a20d460c86d709be11642ad846706ca0da44f9836f18d61a0c5f881d9142531ae9db865303be2fc43918a749833317c5df8ad38d06211c95f920f187120d6233836506d2434c42392bf106a) (ReplayFast.packedGroup 6 0x174406f863285f3232404ec8c301ba033417c87090e0201b403594251e5610dc34886230bb60e4c04e4709a84a230c2ec88cf0cfe01ac30d8545103619042558709086120de41b86a306a521ae037806b04aa09247ce485b8fee1de418987c286db0bfc1b6485986d202cc30a82ac909f176c2c78dc0906f01b40358e9e8e4b087c734470f8b1e20da191c70f06451c06392806d1a9e39ec2ad8ebb0e0225a2424c2551f391c964ba806d1a9e39ec2ad87011306326437584fd0bb222b44bf89ed12f51c0638091bd12fd1c06037872523861764380483b8b1e176c2cf483580ba4d1a3f2c67f233510262048fef11fa48f2204ccd108123f923efc4b5096631823bdc77b062a19648c047dd8aae111a3ebc5c90c811f5663893c88f9b40dc2ac86d509091e6e5c192ea817f1e6c05f47b9831e063400547ab8f562f741e78bd08f37064c0c69024801f063c00746f98df20a1a14ac2950bea41842f68af88f2709fc81e478580020ab2244c089011e40ca052c48908be12dc3e680a489cf0ecc2734765a35a36a23adcd051a1e203467e44e780d212649c844e58d7219ec27384e48e6f154c39b44e589ca00d2388d2190c7a4742374c86b0eca407c231910e8dc72a5c1718ae88d67201407283728d57151c626466b80ae087a01cc079007200ec005464f8d0604cc2be44a5894a114a306c0950d6517c620590668993033c07184c88b93117430645c78d0e1f522dad4b715ad14b626f85068947487c965919481ab03540054467821a06a42a681c286e70424264433392c62dca18cc3191866097a14fc3d524d21d120e8c6ef075e0ccc168412b838a128c92c8031292d027625588fe80cb17b44da400186d21b5c032852d000204ac51b8301013a4e4c531409d800201941b484e90bce01941b48001025614b451b809d28761de43ce829f26f904ae0ea809c800302740ef800106d20274095852c82ef163c542412b8d321b2c0ea84bd0bb229bc4da89e0813b14b40bb806500020da41b286d7013a315c51f8cb31962074464f8133195e163c0958ae0813b119c1b283690a5a05dc03286d7013a32b451e8ca918aa074464e8133194e2b7c2c7812b841e177c095409d8dae0d941b48065013a075c1b98a46813b14b4341809c8abf377c6f2452d80020da41b2852d1406075c5db452d83aa14b2282c50526c22f6a296c369000214460ef8a0a8a0b14742898bc28a0319fc94e417780ca05dc282850106ca2efc00081d917e114161b2806502ee141462f850108ce32b40b6800119660d9462f868313e2157c3e986f30dc629ac3048cba8a0b1414000806508ce05dc280851103b2322a288d43b0eee4f2c8df816d03b233e2282c12d0a0105de28083650dae1b2c282851103aa1a7425e85d906024c9c093813316a605da288c5050d3a0d9436584bd0bb2144462c89b5158d1446365869d097a176428280010a5a2b3c4da8c868a0b140400083650a0a2e940ec8b9e8a0b140436584fd00020d942828bc503b22eba282c5050a0200041b483650a222ee41b2836900021404282851117d614b60ec85008a231b5c288852d03b219fc553852f86de49b2296cbb70a1e07445d9451182da1b5c2888bb703a22ecc1e9855d1aa5144636b8511255e38a2288c67f03b22f6c26783d31b011416280800108ce0d9428281d7194914160ea850188ce0da42808365147a00040ef8a648a030194000836906ca1b5c36585010a0a28c45058a7509fa29344f0807714de083c2f984ff0efa1d6c172825e8a0b0da41b2800100ca1b5c0ef8501944e280c5238a3f0602280c6f6837383a228ea1b6c68f0a2904a6259864680cb04a41b6806516b10db61b9812900020db426b8c870bd2193a1b9c12900020db40328c750cfa15144238831257e4b149458c8686db04a4032851f21b10c1e0fe82a2825304a40008365060e07545db430783ae04a600083691416147c1b48467141200045058a0106ca04a20b3d2ef293501961b6846706d2059c03285c682cf0da4000816706da0c1c1b281df176501960b3836900020db4183851300ca0d9409781298252280a183c5c917b5059e0b3806500020da41b2830709d2254c0998cff13ae17c410786aa860f0c1c1b6c1270dae2d4a183c36502ce328477e8adc82cf04b40b34305a2c64744124919082cf381c09386d716a60194233836906de059c288871113ba0c142ae8a5a860b0dbc7848ee710b61c1c12b937c82cf0194000836913c2312453741298aba34fa032c1270dae2d4c03281290cfa436c5d3406586d204a400086a300ca1414633406586d20d940328369145a000453c412986d2049c36b8b53000204a43dc8ba28253144451881331749043e2ca8ff080cb289c0968b9e8003043c09480650d961b5c000836d060e16142ad81591b59019608786cb0dae059c1b9812900ca0c142c2855b06e24b9477388530ef217a491d8ba689df15a42c24305975a38b43bb858524aa4f12032c12906e6043c1b4812716aa434c1b8869300ca4bb41b8849d0ab63a1431d8ee680cb2eb40328a36821f04a40b3836908ce00041b9810f182213bc182883089df1a2c6fc8ab0860b4b5c5c6410f86de12742ad810f09de266c5128c3d02da0c148df44ef86de043c0938b5509dd043e5c989ff021e2e72277c4ef026630d40c68ae489df)))) (q (q (ReplayFast.packedGroup 6 0x2232454c43d250d228e1ed83929137135c286417d89be05f244bd2f915492236343867b0d8212a2440c073113521ee1e6803490ef19e419c850c90eb099400082aa8cd70a9433582a89073052c09c46398b260fa442e406f8bd201ba265c2190b1501be3518f5b0d460a5403786a10006176434586390a9e201c2c9899507b6052c01a86f9099518e603788390bee2c5c31c910d161918e63518f5b0d460a5403785f70006176443a85530c722c344038b530b260f6c38484cb072518e6345806f107217dc58b86a30c7120e62b2892c8f3f13fc3cf937c8c7320e468c406f80de21da265c23b22e501be2fb86a315a2346428f83010bee1a2c98e84cb00de049c58b8c391619132e345855d1fd218e426543838706039a43bc5f7163d21d62fb89e290db17dc586469f89c21a7a433c711242121562a78584906f159429647e98aa2162a3b2c34f0a751c961b4834d816615640d2406f8a3201ba06ec0dd105e333c6128c690cfe0d3452887a319921d943e9434d852a03744178ccf184a0d345e58c690e4a33243b287770fd11d961bb925527964b4c2ad885528cd1c96634867f06ee1a4c9828ccd16aa21740938bf50796245c2ad93ba869b20bc64b838718d230941bb834d23f23a8c2fe883701ba135c34e882f1796333c4c3868716aa164c42e8127026a1d9417a83cb10820c440f9872516d521560b29040906f077c666482f852a3c823d1c16d0f45192637782d081bb03745e58c25183a331206ec0dd29963c8206ecf6301ba308c5e38649105e4c2a324cbc70262192206ecc0101ba272229dcdf50a762fd2417c5192995124e2498c1309260ddc627427983fa09e2416c67f1b851fa677c8af88f63135c34f41d183a212a223ec47d2625008e011893708ba118c79a476f8f1252c22d9c5b3124d1d962ab8687095210fc09b872fa7fe0fa2392c1fd01b70da406d417382e60a92306d2991a49037606e8c68802f005c30644e5802e1392386c0170ec91c2600b87e88a77005c29d46f9802e413234fc0172741031e00b80c68b73005c9fd40b9802e02e228dc01728f9137600b8d9c8973005ca254393802e417a19ec01728510bd600b90588533005c71340e7802e039a10cc017097100d600b803483a3005c26e40df8c2a48a2036c06d1bfd03762f48c6481b7185405982aa813b1c2c4d6864280db1be43ff406b87aa100a030c3dd1275009608485b880471ec47984017867a0274012806d11ee326434c83471a9e1424030855b099a005c1c988a3115223244618e890b1e1cbc42a4017867a00940308c990bb2005c48489b51309005e06e80db002e027401280231d8a04fc19e88f7068e398c036806b25c222ec49189b70262083c45640dd81b6009419e8d4f0ab632642ec809d11ee0d1c2d486910f8a3b6206dc017004a008c762813f00da01ac3848ebf1ed1009606d80251ec6230a06dc02511a90336302869e80df04c428d4025819a00944178023002e0d3c75e813f00de037448a870d01be036c0e840dd804a20bc066834f00de005c0118ebd027e1c3406f80db01ba263c0e8c5710aba3a3a06ec513026249d44b8882d135101be0128ebb00dd0336012882f0046005c75e8930816f092469e406f80da49c2013c2290bca4cd2012c76f016e01bc01381d1024e009400b821901ba033417a887a83a3009400b821901ba033417a809d00460a641b381d11d7a04fc41b8e7310e90a6601280170432008c433813910da082443a406f8a9e154c44b886d10ee220448785f70a3236ca013c76f013a0a6469a806f00da009c4b986650cba390c1a2839b00de01b4035905b0e4a374c1278d328e4b055c0a88d2e804f02dc06f80db004e18542298725053a22344128dc4911b225c4468efd10d91c96013861501be114c04e8e6306ca02dc06d806f00d6008c22085ff0e4a40b49b488250f1121ee035806d1e563acca2482491d7d1c96037806b088217fc44b888d10da083c46f902d121d0a663b7809d0dde34d4037806b002e009445988bf06ca21ec36c82990e4921ee2a9887a917f0374066806f00d6005c01282f5043239a2459c06f00da199432e8342853322fc06f80dd00de01ac14c86330d3e52242ff476f80da01ac0c0c34f1d3d02de3b78e63002e008c0c5813900da01ac0c080b7115b41740ab8f3e8303062c5aa890e816f005c04e8023031604e469a80cd00de01ac4598181016e18544b98d2f049636920c0c0230316036c0c080170046062c09c800b00de01ac45648b38316036c066806f00d6008c00b93b50aa202dc00588ada0de092c77a487b80d601b4011801702723a5a3b7c76f031621ec06e80cd05ea01b40358023002e23e44df88ac90f7037406682f510f62474036806b0046005c456c2e121be3df409c815310e921ee46c8efd11e521d6037806b20fa3cfc1279080906f037406682f500da01ac41b905a90d7424c7a2824b210120de17088d88e1301bc75f909e85f3152460b409d9cc61c2404e806b05f23e1c4358e751f610be641b809d049e39d417c48379d821c26036806b004a1c2463c82d68e1339d404e806f00da01ac795816302b23acc1248f5885f3027403782f902b6455c125918285f301bc03690df0496439a04ec2f900c20274464883711aa0e4e2fd88b285f30e4c17c47019cf6174a1c9c0dd00de) (q (ReplayFast.packedGroup 6 0x88a61dc6810d062f72619d4690a1104ce5bc813313f930be107820b1671309610794d89837164430e9412876b300c1da913698334a3c32a882c982f4bec5a14b3d859e083c60b4897912e4be41058b3c8907120c2604c17859e084454a40d58016035414290a2982b04b44fe4a2b861e51aa514ca2b1451247e93b891e9827380c22b4c098d8e1b541d740b9980a02e241ac557026e20d4a5f4c05826e0f84a5f4c0187a62f325ffc5171dbd29c633f8a7087c701841c983e3026e111a5f7c7a907d211125f6c3d3178b12d49484a4383fa290a451d36b059d02e645180b893ab0fac4ea80ae977f11dc23c89730acd02ae055807e972b397c13543a3a90e031ca5c83a2971f253c46840ab820e02aa5c6c03322150a8615093329707516c72881a296e717dc58b4ae795ce0eb25b5c3d509e12d9625483cd295610fa4ddc827142d263e2ef89ba889f152422745f18a92263a26dc24f0be1018626d806096bf034c21745f1891617c22b1c6910ac52ac617f83011561255e4a78d928faf18743eb48c380de3c822f4c5e90bee2a42272c95707e505ce1b384e481e305cc46140a581e20292573c05515cd1dbe6fa821927811a8e2a986a30edd0d06350933d06812d1617194c4964b04cc9cc894a95ff0414156428d851a1df257cc4b126622f120b9cd73046e05ca574c6a10cf61424198801095cf290c3a180d104f5114e377845295cb425c7a4824b210929ce950915c8dc729cc37144bf964a144c589404f809e12fa04ac0950122032c06b8dd8805b00ac016859a95ab099405682a895a70e744024a7385ca29ca563cce519fa10f46874a79a532204253acce10a263362539c2e116c929c61ea94ce94d743940ab8f8a897f12fc94647fd87a61ff2532d389108d25ee258897a8ed319fc3b44a63a05e41d40054a478f2e0f042cd49f781aa41fa4b3c1df12cd16f62c785bc88ff12ac23f496783aa27da291c52312cd203e4078a4703be29d252ec67f299d291e4078a46916f0f5445b874494a3058c0ac8f5e897f12fc2c54a4d884e162a241d23f0905291690b815921f9139635c8e6e812f007c019809709ca25ba521d4e50549290660a836f06e23012100d24f0401203e0eb880e947f1a4456a47d58d821ae435f801129861f5251dc605147527b60e589ed0ae108763168af5243d06be34e86f90bad06b60d681af128a4c3c10e4a3b852a077251cc58b0b0a042424f84c4946f4f4401892969467162c2c1856b27690f9e1f38ef09463092c8d34a0b94162cc2516c69d16cd09de24682768d3f107434f803494573bbc8618405218d28a674e8f4e944f3cfc1248f40944b4f5c28b8b78943b00c41f54a15896a12c457f4915857a119c1d54201998212cc66640178402005c2eb45af9e422be21f3c0bf049624521d0c3a107cd16b602f83e88b5716ac2d685af241516ae8c585ab232d0f9e90383e71f8128467f98157222d27ce2958d29075521264248ed51f0e093c8ab4849a306212489c49d580ba0faa3eac48512dd10263ea8dfe8013002420443ff8a360a8a1abc35705b20ffc190441593aa27cc21084151f7127ce7e284172405235646a8a1091ff187447f47ef8fde27cc7938fbe87430e847df84071f750e8620783a094233f14909840b2411282e583843d163927ce77583ff1f7127b607293c693af19fc9e949d5a4263efc20d91fe93931d6412f49c78d02150c35883d30b3e195494749b193624cb24dfc54f136f135c5a9869916cd13662ed858f053d113e26c898f077e113a2dccd230df216e24d6c85901b60b14a40418da37e0634a1d49a98caa13c24cdc09501220aaa4cccb7110b9263e26c93eb2081261e33e8f20930b075c5af498399ae12cc67449818f1625340d4497fa58211c41058b368b6716cc42c497b896a337a4bac12f02622812288c1d50a2125064a081d5246632ba43bc66d10ed1f161b293e08f7b1a443e240fb81f61ef20bfc03102fd25ce3608a108913022c244497189b62fba314c6c30d7e0eb615683ad05550fee34c83fa8ac718a42b149698bda44a24b1c67516891f162f687c485030b6c140428f83660a3a0cfc24b033d1dce07c877292a71084a7040058582001229ec6830a791ef624587bc928329040ef8a6e926f01741f649318d3a243e26b93d08c5f19f44e3450d802218bc28648df8062237a436c69d09ae2d9c60346a38aa6210c08b94b08cfb19f42fb85e900de2afa33ec67d121e155c0378909272a372a33ec6a310da243c2fb85e90cfa2ca42a288530c3a4c6c8ee855b17ea2b8a351c6a326163462496c6c70d960a92487cd170d463d6c496890f0a9e01bc47e492d80de17dc2f48b0d13c62afc494c1332689243e68b806f0bd217dc4f18abf163e1a3c49448858a3e243a436c5f70bd2221443649278a9e23f2491c48f29512476347868d188d2456a5e906e921f146461749098aae23f634e88f989ae23ce5b38b5291bf13849e847018d3a1c0246cc1331bc120be351882e8b8f18542e347b18ad621522f7c6870f61002600485ef1fa210547ef48d5a85a3efc2089204919f04f400548c39ae6230a464c05700b606a22b3c5530dde4aea229c8250ace114a461c241058e0a921cec0d101ca131a1cbc397073922fe26b83029103220400848bb974a0dbc5db48b382960d12456c6a109ae) (ReplayFast.packedGroup 6 0x2e940328ace86fb20ec3fb881b0fea49543119047170a3a242bf837d0c85148e37685228fbb140462c81df190d1f5664481df18b903ae30e8642807303ac69680388f972d1c0988b788f9303e41dd47c780ca2c72361c6c3169d1e7655893268f2b4f045fa84ab0fd91dee6518c6e8c57263c31590208ecf29fc536843d14b11d2e8fa91f1081e3eda2d5d1b722c9128e2d584a2881b4ad49c3840c8e2f2ccc54c8a8304222afa387c0f91c391b8e07c91668d87325c625468d80c221ea1dac61d0ab218541da466d929e0aa22f3c69d26f224c22e1c5e7119d1396097812d172112de0d2875301d3040c07444a5809a31aa24bc78b18d5015602a8117032e04e2231d08f2142092c7a941a7840615641b480b3034e036a22fc12d0262287c3ee8c30876315448ef43379f8e093c8eb428f97b633a40328b0a84b31d1c63a41bd841e0b94a3f89c8831f261c179821b0dc603e41a9914a830722c44514107820e060c7fc825522f5060e12d82571f19041e8f78fb504b2456a07dc62327d903a623d849718c5025e04b868d1f2603a487481510eaa4252074c0e9212a057c8c840e98d1a3e4c04b8730814750fc4104097812e4624083918f23164644022879d2085025e083918f012e122c8c540978146025c33686790a12025c3368679066e047c9e840a3a30e1a347c9805323221a347c9810522fe0ad43ce90430112025c3b38107231e033c065815f02b24254874818923160cf403483b109c9025e361918b01fe410c8c88097020e463c14791890146116c22f8d3b2319028e083918f0916464404b876701f61f2c3e4938f299a4efc3ca80ff2086258484a80e9019e028c0de818b031e14940c1911c851f03fc8218107008a463a0dec0e9019e25840518bf90e1d025e083918f232615dc8c9918b0f3a410c0448069020e463c246876701d2025c14787c70d1a12dc7c9845b08be118c082918d231245fc029863f232a10ac38b40978b86041c8c7848d0ece1a347c9810522fe0ac48be80970f961f249c793bf094a06f48c644a5820e463c25285d5177a44ca252c45b08c612941df9188812f1d9c083918f01d2034c72084b70c7e116c22f9195012e46322e1d1970e961dea04bcd1f094a1c0c2e180968f3b03fc361477ba2fe04143614767820e463c8c8840723151c3e84a870f23191d2e083863d231d1c5e1df83e88e1f062c0c7911d022e3e82083c1070d873e4c346c1632321182633f87d2890337246e386d8876b1644059848109560ed22eec79d2285169610491b484c30a1c70f876680db0b8410585ed00d9069e0d3826113850e8e2d282cb0745169642c8bbd11a114ae4ba8a49025a2f0a249c9dd025a2a8a237c41f0e2d0d5e19e874a86ab470492c431d9a1a0c745fd434d86de02cc1a6879d0ef21e34a1d91c7127d0d369be82db069a21640b28d4686431a043bd428d85c24a24104828c862f0c5c935877f0b4a1b7c4d4431d80ca2cba16cc6831b76195c99342c1a89a23241508c49043d0a86150821a84d3267c7b185e684cf307c7b1898c840b19fc61d41e98d1a1c3c2ee40d581aa27da0d6c01d0ff104ce0998b4681f352ec07c94b725fe2d1a07ccb2b296e2e2a039c9871415003e249801f0faa1ae4018803300e6505c91b94870b1207ac008826924b24d2c25c894505960d5c135846f001e0812039c31d0926007c3ea8031006603e416c807281f3007c3ea831d04ce0de41608067092600cc135832100220d54a21849504d2518407c81e90c124bc40d6827d16ed0c8600f803100660b6625c832105b210041ad431d8926007c3ea86b9006200cca22852b1a5208fc134826b063a07ac00880e101ca0b5474184b924b225bc1bc832106ae0b644a2845b00d2126423781b71e6e0812249c01f0faa1b0c35e8033104a34a40f589f30925209636186b90d7a2094a0b94870b1207ac008934b09260b2c1d548258cde199c1bc85d715e91f563c5807f01a6041c97e87d48acb30b4a1d446b8aa61ae44128565137211ac2c04a399472192262fc55707f50c96349832527ea4b4a61ac20f193906161708209050e0614a1b4ae398be2b8a5b0c67f0d062f1a571cae305c22d82442c885186a144c62249c193822d3a664c6a12909331e390938f042e16a42ff473f8d8e1cfa662cccb03be3252003c1e5000e0924a6a4cc1957e4d8c58b4c6b98d606a24bfc79b03be11c64bf8471177208245b04cbb8a12142c26f92a499671bb41684cb193f2075c3cd42ab855633dc85f42ab82be058c7a442998d961b1c179946d05320aaa655cb75254e2f7264fc05f00b20eb2294cfbd1f8614a47b84c9d85ca1e7a2bec683041215f264bc20b15892fc6341857c97c72fc42898be288eb15942a3847499271e5c692446b88d64f5216bc2d7289129460ac90f121e6406c02290ee83b729440ed4c8b81ca532263ec1e1293131eea4a90a50545287600d8a1c98eb099457f808298e352940414c6ba7ca0032634c6c91af5319e311863698c34a3415c92f5067d317e17282e315211d6e563875a98b70da430a80b30ab24ec23dcc7b91b0e41e262bca63036a10042614c558aba4b446f2454b8d72152c06f4c538c461a443f6c55b0fd928ae3508a2a989f17943118c4e88ff0f2c23f4c4f9b0a4d62626c1df1771312699b9368987b15746634b95972a))) (q (ReplayFast.packedGroup 6 0x1a6425e84fd0516317c1f283671782149c03b851707a63f5c4a681e1081a0c8c5e2828685171bb427e8699097a0d9c96e86850ab226041458bf5278211ac191856b03121a8c354847b19710a2e37684fd06ce15644c082cf0d0a064429f85050dca018c10d856300ee12d47c3828b1849158e96a8b388a7f4b7434c84d716ce3e12293cc5f1799117e27e845b07a2317c26083e5245d10364c086d304b1043e08785a902371bb4074c6991901029e2b483670aa64f048ef8843098a029c074410f821e223c08d92dd081a176422f8b4b0a4e1df435a8b3b1711149e96e849b081a2d2c8f18b7486530bfc34a87830a7a0ca426681450a11117e2c7820f0f8609743ff86fb09fe2d22206c683189d0e8e1b3839b035204344a78b5682ff0ab44ab82a2823716a496e817f04ca166413e810f0dda1a6439a849b0bb210b43a793c1023626d41178265074630c44c18229213a057c8d343a3874608a46148c3f08be144c25990cc874704c41bcd09d0016426c55690988237003408d8b6682ff4b7409d888f09361ab42ec810f07460974013837718ee009c1b587f505fe1a0c098862304521a542d492dd0d0a18b43ca8379081a05f40bf84df029e438c7d191af02b643b2206c62304521a5440c85950ac6103429f852719ea183c66e48199a06338c67d8513096631521e2c3c5146d1fd637692dd0d0a018c933854b146e00421d1c9b50c464b7449e86ed0d0a1fd4614806307460de23fac69125ba1e5461f932d25ae206a12ec22905fe1a542c7820f0f861fd43ff87830dee1bec194825d02a647a2404c13b07362124a268d31263e0b5a372c6c113020d6a24dc6990935043e08782ce8c370ab4028893286470d9c96e85532782068c0f0882705ad043e2d489450dda1a6425e85d902764b74316861b10320dac1cd89610dca08a4087880902b20c8a372d2dd0d221b944b48b9692c346bc8f6822904924c345cb48198c3616a431689450dda1a6425e85d925ba0b4416d8961235e08a4348879501d6064440d8819260e49549408e890872156c2ae94151725258637682d105b61a6425e85d925ba25845fa93c10ab612ac3488e3692c3186c2ec81910a26190c40e88190e5a49549b88e89227a2e424a2d2dd0dba4294659493fa89a34c248bd087211a104c845491588ee1302486c71715d523fe47f922b081e3f6a47fc40108323f9a47dc3d5245a2daa47cc7e50639233e30e879490d70d3c13490ba8dd321ac5138255049e41f2011c6e902b6008a464c2e105ca2d8a45dc4d716cd054652890f502a242ba454c1631cb121ee7c28c93180d1ff64b3898513dd177e6138c3f0bbe30843fe887a914708bc4a68c0690f70f449c5929e862715843b486fb0625209609883208ffb083c55e45df83223d8c62286ed157a13f41078c410bbe310c6ff87ff0df61f4e27f857e8f9f26d40c847b596963d8c5a7477b80ca0aaa394d22719ca33f44548d0e8927147428b828e86fb124c097813113a10ba6420837c8367151442988470e524b6417481b28e6f245c423461396a61b2427d455f8abe38b2291c6eb0a450d5635c83548b3341cc63d43e38aae0f8a00bc599002d132e37784ca88a7137c229460f8bca26c22d7c367122915be66a8a748a830ff4512422180be088225bc3d50641059626782ab096e145c0b293bc88bb1bbc3d8853b031235dc1a741a7860229f499387d30776049c24993cb034d0aae22e8ad905560dbc564445d88ba4b741ca445d88ba2ad224ac6ed0aa628e2230c4cf0a82519222eca9f05fe11849938c1d024e3a3457642ab88ba0aac578839525ba077c56c445d953e0aac5788461156a15bc22e8aed02621254577854d142e2094564445d85562bc454f8ab505fe0e5434c84610aae135c2838145104e36b450b845c8adf2a7c55a856f15da04c42ad8a9f1c8a4b4a2b7c3950d32118424dc55711f112563e78de8868f0e3416842ab88c20e5447b82ab15b20d1c55a8693278212ac64c85d911fe2bda155c39508c232642a98c7d092a126c155449587220e5447b83490662125424dc127153e11842a983950dd616142ad9376892b0e5464c84610aa631f416b400f8d72003c9a8446188c227640ea8ad888c30e5496e8ab5153e28d44ec445d8aba2bba1cac2950b5d06360c68c95072a308c22e92dd199d11761ca88c318450e560c68c95105e333c37683950ab6117424a845d08c2293c2ab83950ab62f1c8208c6502ca0ddc9c689aa892b30f442a8cca88c328d45e3445d978e3074661439596c2319496f856e831b06341c88cc4831b2f1c5b088470ac24afc37e8c6506020dbc0c694632876350c5278165024e1cdc5b441b385fe47744868c512572126c0d9899085870b943bd428b8be61ff20c8c2cf050e0a2c1b28beb0b22064430e82c30d621aec385809d127218543eb8bce85872fac33f854285172a9c14582cf0c3a2edc16188bb07290b0ea038bb6850f2a9c143828b8bda2faa143c2af167e2a9c17082cf0c86206c3fb915917d506de0438dcd08ba20b205cc4d7017106462f68aa6809308442c8830104c613fc8838d4b0efa1ddc02481790d764f2c14582870c1e184c3da80ef032211841618495036e4e9a412c1651355128e90f84a327d91f8e64587e28b6716cc68d83cb024e23ea3fcc5f30fdb01dc0de457f990e) (q (ReplayFast.packedGroup 6 0x99496e8119104e003c09e80270bb2008c33886b924f202644f69124813300043768099015a0eaa022c045001502661328827027a1bb40008023075613443144075a5ba0464007813d004e1a64342820d292201d410d86e92946053c017803109c6047c40840758d0a04ec96e86990232009c007813d041a524441386ed02361cd42ec8001017e0b6c1cd807505220e2404c8ae5212206ac0e1819d024a0d6483d81631e79070e0e181d306ee019462341d3a8761ddc9e5889f0efe1b6c92a877d0e160c0403382291c0a30c450f86231d120dec4fd86450aee05b40e9827680eb4b7409e86850d320834a488075035606740e1c1c3268a30320e1c22902ee302a0ced3d9175101d609d92dd0dda04f400080bf07361a1434c820d2922209c1028075035606740e18229172d070e0ce822913fe3bc41258a64835707b47a0419d941e35d45cc4075827a4b7437686850d320834a4887352876019403a40bf875605cc98f4075904e04f403a8f411de229dc1148a1e80eb209c09e877f0dbe1df4385800b011217641fe807503da092c127819d0956109c05f8229143e130c2db8644817f209c53b8c47098602fc5318645044e513427381ab029d06760f684310796070c53b819d19dd07b60b1909e838708a450f8c31033b058ca474119801e04f408c82d6824b3d0c125907e8233003c09e80270dda046c39a85d90d324b74132822f085a002c02385090ce2008c022c21b008a0462011c00b04fa00042cc8379024a008c11489ff02ee287a0b9c02f289a090c374402380e2298453b8a21141e083c80e82ff0eb2008c12f8a5705b6185430d80de824b130c5318aad0f7104664fc8118808b130c0da8a63008a1ee2023c827008d0466846908b210e011484440478dce142a013c6ed0e6a176400792dd024e011c60386370246267c12e92dd024604940138118824b2804013c377004d011e37687350bb2003c96e83cb008e18dc091899f18ce18aa023d2dd0d32046c3768735084e10ac0078125024e0ff434284d70f7e2d4c1f0925f0a121b041c2882721c605cc0af8047109204047ba819d04963ce47f08feb11123fb20ced1a7233e4684444904482e7057c0ae8f86824b080ca26890f0c6e048c4cf822907ad048e2728a19026227fa087c4e30062006c5f740e989c64f8a053c8bb0279013e84e909f08264262011c20f07aa0c5a007c10f02764b7402780e9001e008c1cd80a7171e1c92053c13b06ce1a6437684fd0ab226041cd8b8326f24b7410d8b95197205cc9e881250a15008e3768699001e1fd409d821b25ba0d9c70084fd0ab2260434282d1294607b4011814f014e00740ce9313027e40dc1488be71caa048a0cec69911be13f448789d482e715649b4847d1b25048e71882d6814f07b434c88df29461a142ac802307c600d49b480af145a137c3c44023805e006c01884e302465104516869f0346209c73d400f8d32029c9bc80a70dda1a6427e8c5f07ca0d9c09d92dd0d0a003c1cd819d050e0a2c10d861702e60f140e1936900461e2c4a685ae85171bb427e800f014e04ec1b38c5f25ba1034145936505ad0a2e1cd8367074634c40bf42878dda317c1b38286833b003c37684fd18be0f941b3820f031a0674143c55317ea11d42cb9368833b1304279878b129a119a007c6ed09fa1a6425e82d1092a0b6c14586ed09fa4b7424a8347014e1a6462f83e5050e003c2a683c50045003e96e83670dda1a6425e84fd18be029c1a382d1001e12540ce8cb90c2e0a740d4813f003a27cc5b3850b038a258a143c6ed09fa317c05383471a620b5a0cec2db07ca1a649b4854d078a0a2c0118d31052d008e26082d71d96067401140a78dda1a6425e84fd18be0f942ec836702764b743428827014e0c641a3800f05a2125410c82db058a13043f887b3112613cc143820f03190c665c1931f0d820862162c13b25ba209c05386ed0d3213f4342839b001e08640a794870bad0a5e14b810c85171a0c2ec820f031a25ec6374287a2d6057c0b18318814f1bb434c84bd09fa317c1f285d925ba19d42c6866f0b8246ac51693d1014e0434a2684c104ca13cc0c6820f0f861ffc37b86fb09fe0a1c16d825f02ba058c2bf87df21990a1e424815f0dd1008e2498023197e32f210cc11f083903a608780e9009d05ee2ac812984ca31aa074c6ed0d3212f42ec92dd093626d46238c1d19dd013e3768699097a4b74342817b128a03a45f9804f059e2ea40368b4300c6499c2a5874f016628dc440404f82f64b743768699097a03a424d8bdf17e624945e983d50252144c0c8855317ea0c8c526804f0ad60624454412987aa4b743768699097a126c0bd89450bb20d9c958881b050e20241ad81290322154c5fa93c123be19242b5821905da185a094c44302510a1e117842d278248bc259819082f71bb427e8367050e063403b828b0ab22604162817b27823fb425a8190858b4b7428b851d17ba064422e8f8482f704ec1b385591302063403b86ed0d0a1b940318cb904362d0423d8f8705c23ce47d8828302f60b147d4428b8d3212f427e818d18be2f441f28bdd0962145c1e78fd703c248ba143c6ed09fa0d9c96e86850516317c143845f0aa62fd49e08569058215ac2628109020632cc9d8817f0c2d117e27e8c5f07ca13042828af908be1dac91742878dda) (ReplayFast.packedGroup 6 0x8c00786ed0d3212f42ec800b25ba013c02b93131f0a0f2c093845d163e2c8c44e857e80af1bb434c84bd0bb24b74342828f15722c345888bf505fe4dd42b58c5b1515013e2ac83670dda1a6425e85d925ba1a142748131008a2fd49e093b908d60c8c27782c1092e156c2b584ab0556062462d85170d523b2c2b3871702ca1a4c71b889719f5011660e8abc8047003c3768699097a176400592dd008a126c0118ab126222c345888acb255a069c5454023a5ba1bb434c84bd093613f42ec80230a262bec2598b0f0d06181a011d2dd0936008c2598afb183a2ada011c6ed25ba13f4027813100462b045938b0305fe0f546f040238d324b749f7855b004615344dd852c804704c401184d91981008e0118ab6809f1bb434c84bd25ba126c27e86830bb201263038b0e808b002c0228049055614742b986ed18be0f941ae8afb095e13049174049808a0d9c00582ab0a3a1b9400786ed25ba1a142ac80630f3a049c5a988b916222c3445e8acb00922a2a022c00b001e4b74098879c80474d8c57e400f8016008c96e86ed0d3212f40078aa1008a064454c85d90966013c5558a3f06ee2a6a027caa108be2aa2022c00f06ce4b7454c86ed0d3212f42ec86850aa62fd49e0832308ea13bc2ad856b03c2049c22e8aa503121a4c3ca8aa30d52188c2b38aab09fa0592011c00b001e4b7454c86ed0d3212f42ec82cf00461a4c46740238d0a1bb40078a9b03220b3c2ac83670d3212f42ec92dd1552008c55584fd0556260425a851d06b6018c65c8a8104c6275c551931309ae245413c91c880472aa40c882cf0d0a126c551817b0a26196c1ad80631501003e96e86ed0d3212f42ec89d1001e13f45558aa90b1e008c551837d008a2a849dc8066808b0a7c45b8513099e06445528837104e3a62011c00f0dda1a6455484fd15564b740538c0707961f92007c69925ba029c15589d1001e008c551837d0a2e433402286ed096a011e3f48190808b0aac2588aa080472d54033400f801e2e6c15589d10d324b7402380271546145c0da400f8556301c551837d0a2e43141e98aa880171bb496e8685001e008c34b84bd0bf6237c04c804f001651d43c58083129a02044518429019e034c00e801b029e39ec02281910a0a015c97e94410615015e26f83b9016a06d45f68a06808b4b7404180cf0102006c0a784290dda12f44a6878b28ea0e3463e8a330da61b5c12c8151008a0b8459c404598ae054417089ea80171bb434b84bd0bf64b7405680ed16aa002c03b80450cea16fc9e882cf143a187447f8ff4808b013c05680ed16aa04ec02286ed25ba048c005867f0d0a0b5c4138e99014a015c10c814f0fe24c7ca51849d075502961ad85170202281a022c00b00ee02b40768b550dda1a5c25e85fb009e19fc96e8f510a2e2e445038045014a137c080cbd90f462e8a052c697041a4b74342867b27a2047c16b40459ea219d49e8835f143a3d2a005c0ad01da2d5402786ed0d2e12f42fd86850a56083400580a5185e0112052c6850dda1a5c25e85fb009e02b40768b550a560834005890b014a015c16b40a58b8246ac37485690ad6146a02bc6ed0d2e12f42fd92dd0d0a08640a787f1019e038c0a3858280172d545e185730bb2080c10d80010016133492d88fb1781002e10d827d04064a6410f803700ae002c167948b0c3a029420440ed815a4b7434b86ed097a17ec3428191020251349e886710cf2135c3dd80b501da13ca080c191015a4b7434b86ed097a17ec08086750b8246ac9e8810f143a141442483f109e602d2080c191015a4b7434b86ed097a17ec34280b500ee14741ad80e9096a3fb4076c4c9017f053c16b40b583ae2812056d2dd0d2e029a027d2dd0d2e029c027406783ae0642027d2dd0dda1a5c25e85fb009e063403b80ad00ce3d42056c51d0a2e06445aa8bdc809f06341c69475010625340408747114610a4068801d133e2f7448b823f0a2e013c12490ae8133008c3768697097a17ec00792dd00ca06340338099071a51d4041894d01021d1c21480d1003a245c11f804f049242bc85584132159026634b8099132a026409e82d68133019c3768697097a17ec0c692dd0d0a209c04c813d041a02b405f855101be086c3f485850fe2006c10c80b50b820f9c03b89f91e7d02fe96e86ed0d2e12f40338099027a02b42fd8685027a08340c680bf0fe2513450e8219145217041f886e8817f04f4413818d1abe471405f84e3029e132470885750af2433a05fc28f187e33d4249855e815b17ec0c683e5015a13044bd80771e9d02b634b85fb0d0a02b410687f10ad203a4514944d098a170408486e8815b160ca53814f09c6449204cc0670dda1a5c25e85fb25ba237c26b8a2d255e15242a785550dae135c96e88270dda301c5f7887b0f2e528402c87f113e60f9c2318a6f0aba299a033c6ed0d2e12f42fd92dd024e267c013cf85180e135ca5093d08047046c00792dd0d32009c01188bb00cd01d6107820916d9019e3df84d70dda1cd434c813b25ba1a145a98c070d8210ac1f090e3008e142492f93d103920e14014944d02e60e6c08083e715ca002c2448045008627e413e851b090e06c407680a103561c74033871e808b3cfc0b1908c8047009c08d86ed0e6a003c96e813d0232209c03a8265045e10b4022811b0dda1cd403a842d045e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a406f92dd130e1304302812504020a541968fef02ae444a06fc0a902520c3418780cd012200d41ed83dd0d42135c09d80df24be142402a814d06720cb42279411035e180435b413b82520c3418780cd012200d405483db0f160f741a981258982181446a8125021d0406394831c815304a4186830f019a024401a83db0f160f7435084d70a9e140c5b283c30ad202a447b84c50b160e8408792a902490336094830f09ae03341818b551332371409c40cd8d42135c094830d061e040401a8509065a0ce409d83db098203345c680811cd20e8415540cd8d42135c094830d061e040401a8509065a0ce409d83db098200045c6838d075a0e8436382ab09f60332080c30d061e04a4000880b027204045a9413b8002135c2aa86150d1a36f41d64129861a0464058c00109ae1854058874100b60eb2092c3d924ae1a9443b41239a1233846668c1b1a09046e30284148233000426b83cd0da6155c64f8c0709ee2b9a087c5e30bfa0872062c29501890406369821f133503b603d86f081d30c3c2cb93f70f11037e35084d7285e184a06ac78b15fe01fa065c3db180d03161009212817f261c1c6820109823fbc0ae90d0814f00d440581388133064428881d7140501f64c3880e80cf052c3509378801f28440ac800e802f1a7400e80170b1206ba02bc99f11ae082c1be404f80ae02640278d6300920ae4005949504ca0314033807d014e09b411780cb01a2033c6349037099609a443580bf01aa17a2053c04904ca358c03d8c69181234a4242801d0f4d01f6132947508521cfc1d740678fe60f7ca3a4057809e01246b18057014e08fc69480d700fa019a053cd63014a012400e8239251a033c1c7807a80af358c15c949504ca0a8c0058049130e029404c804f00ae00740158239251a02040678c69094a132c05f405780160ae46b18049009e525413282a3130e029c04c823f1a5203441d3826d0dde12fc02b88850ade2f8c1ce85b1051902fe13485c3215242dc841828511d502d66d78db10db102b634e88de814f42dca1887ca80af1f2c02b40a58486091400e949281330d941b393a3009e012415c8099003a00bc94680cf09aa053c47189f922c6420c0aa90e08133358c0248d2900f5019e223805303a1015e47590b6809f261c6b1804900f60dac0e381270016013c5ce932706023042027c225009e4b4c19288530c9a1512027c55b0a150126005834e804f525485282a4804704a409e400f82c63db2005c00b001e008c96e804f13a60bfc01380491f0a0df4993404f804e4b743768699097a01247c2837d0bb2013c02b8067161e2ae45868e2d0efa1ddc3588099042a2a2a04ccf8525ba2ae417f8b0d161e163c45e88b908b61bb434c84bd0a962c2429e8329045618041fe84d30426247a033c057009e009c96e80491f0a0df4033854b01322afc58b855f26c6145c58f93b905550266013854b25ba0f4c15593b9183a2aec2678abd0a26182a033d2dd00ce30744868ac080af013c96e86ed09fa0aac02b83d300cf307455f4057804e4b740248f8500ad013e027802725ba1bb434c84bd00923e141be85d9218a36dc03384fd0556145c2498b0d0aa2210406f8a8a80cf4b7401380491f0a0df41908f85014d013e01392dd0dda1a6425e80491f0a0df42ec8685079608bc106804f00ce026405680a5014f2c3c55c8b0d1c5a213c3be40a5814a029a056c8271abe1fc495e80e8814f2c5c55d884105fe2a3446c80010c2a144c1d88b14814b133c5928abf0c962b0a04cc68313a627744f189e505fe1a542c78841139e152c23089de80cf1bb434c84bd045e4b7402482d6809f1bb434c84bd045e4b7402482d725ba009c376869900923e1427e8a1d029e038407193d10cea237c1f5801d047e18cc8e140498d32029a013d2dd009e02b402780270a3a0aac37684fd0d3212f496e868500ce029496e86990dda12f402780270a3a0aac27e85130d06176402486850d3214741558067180e10ac21381631e9d019e28e82ab06fa04b40b084d716a6301c4f189db13ca1b041e5842b084e12cc87184031f3616dc7ef4027809e15cc3768699097a4b7401384fd0556130425a809911463fb4033815d2199019e260809909ae28b2013c04f25ba019c01340a589664d1455b40678966276c51a8ab6804f1a6496e80a700ce009c1be83e506ba4312033d2dd0d321bb425e804f014a029c2b986830bb2109c1ce8c07048a0df484f90c900ce16dc6e640a58d321a14786809909ae438c8d38067014a02b609381d7268a274a052cc07219a0f2c096923913c616dc2014027814e009a04cc13d06fa4332033c9e5146a2b02027c04f25ba019c4f08a350bbd019e96e89bf00af0df49a28ab8809f015c274813d02621bb434c84bd0bb24b74033804f0555019e09886ed09fa019c25b8abe80cf24a4430886313c627941ea82e880af1bb434c84bd0bb24b744ed8ab71602252c3be87770efe1ac436f805709fa2c0c2c7902113ce13ac29e405789d20aac1ae8bfe809f145c27484b1079e433486281e1294e4adc05f40458e8a19545b54023801e002c011804f25ba1bb424d83670d3212f434280450aa637d45fa93c1064613bc2b581e103121aa42b382a10c2e146c324817f26f24d92022c05725ba011202bd2dd0dda126c34c84bd051e2ae49d48322809f) (q (ReplayFast.packedGroup 6 0x19cc33788bb1119002626b80a90012005c3df802b07b600b435c845700221a84284805f0d42052c0a8833118c100b60048687015200ac35084d70c1900ae4038c0726261b0402d89890b96135c41c8ddc802f1a1c26b86a10152002400b80a70056178c301874703b900ae5c68a78802f135c0548687002e348c004802b0aaa16b4004802b0aae1cf4603402b802e1a1c350800909ae4a64971821e802f002405386a109ae19bc3608017005600b45a6843a802f002426b86c10e8e044400b8b4d065e530c21d40178012135c36080a9014e005c018874700661ae433786bf0d4200042eb9457246e31e41548b55087611cc3a680eb1135005e26b86c125c619bc3438017005a5104a4b8ae9016100b635c866f0d42034c0b5811100560cbc19a850c805718142e940178d82201a004c0a90d42135c3438017001200ac048802d0c5219ea004c017001202fc98983db09ae301405c813500e6029c3508687006a02546b981f906a61afc43a8110812b01cc05380a90d424f3c05f9313002e01cc05380a9029a1a841a99453286650141368e690bfe3d6c0b24017801202fc98983db09ae301405c81350152377468e814d012a00d411d8016812b01cc04a40bf801202e426b80bf079a046205fc00901721efc350800109ae1a1c36986c1019902e63df80a90d42000426b868716a6032c60388ad27661b4c36083e100ce266c2f780de80e700243df80a90d42000426b868700e602fc4c480b916a6032c9d986d301bd02e603980a9017e262401680090f7e1a8426b86870b96155c05c81fd018a05f41e391ab028615b41ff40c589ae1a842848687017e1a8400487bf0152304c0398989005a172c05c81fb0aae029c5e487c50e6217fc3df8154817f02a435084d70d7e19bc360888d087e0f3408c813517fa1424398815080e700243df80a90d42135c3438ddd1a3a052c039866f0d7222349ad8ae9002203ac97a873080e7002426b8ddd02961efc05486a100021a1c691899d00e602fc05c85b9079a1b4c06640bf8012135c6ee814d0296347400c80d701b2244c09c876f0ae101ce0008b53180e1b4c1f0899b0069002605380a909ae1a1c06d8b5501d200243f9843b05f21b4c3608987018a1a8460989870002096406a84c1052a080405f9243088201ca06ac6a1066a1422004c0e901b62d5405386a109ae03540048987052a080428484c1066a484a004c00901aa08ec00080db09ae18543a089711336019c01a40d5801203a406a94750b52029c00080a901b6489c5aa86a109ae1a1c5f0810f0aaa18543a0899b0246044451582f48247000430a899b0d4228ec1cb88b305e9043e4c383e900b2130414a8201017e46a48b891e7000e415a06ac0db16aa029c06a855700f9035626b80db09510026053860301b6135c3d480db16aa029c2f184c101aa002457a862d2496041e4c3820081ab000426b86bf0d82077421d805301a9002605486a10d0e262452380a91312036c350800109ae1a1ca5f843b00121b4c06a801f01bd036e05380a90d42135c34380db0d7e18544c4810f03f2048c2fe859b003e0f0442e84c10c2a25340f3942300120bec57a81070555048e08780a901b61afc4c48615014e135c3438d230b824bcc31c894d052a1304004818d0556261c1008bcb041e45c2087c0db0c2a1afc05380a909ae1a1c0878d2325e618e426080e90ba21624a3d800905561104165941d130e093409141658c5a128a087c0a901b61afc35080a70c2a17f43698165133213044a683c3021d05963438c130bfa25340aac98702a9043e46a810e82ab18b418e8021234614e4039413b89ae24ea06dc0db0d42265206dc001133602a435084d70d0e052c09d805d01aa05441e083e9006a07f406d811882a31ae407583bf252d04ee26b813b0d8210fa09dd3130d42000426b8687127603360668ae6818b130406240eb82224c7c00840e9814e1812058c11125ea01fa053c0e916a6135c1e680b10152046405386bd0cde1ae427d80eb016625ca075c4d70d0e4c2457440a781d22d4c05884d7079a02a408c800b0d421a1c1e094b5012a0e4c0fe80db25e6029c36384bd084e526405484d70d0e1a8405880e9079a2d4c08c83c1001652d404a839303fa036c05386c7097a26248d58d3b0bb2163409380eb0546507c09483cb02762d644168c4c827720b46368c8d262e31fa075c0a909ae1a1c35080b101d20f345a98119001652d404a80a70d8e12f44c491ab0ab6176409a85b90b1a049c1e582db01d61f743ea40eb96b20b3c09d885702a2167c3fb881b01d5054695a8bf282771c2c07540a7800203a434380a709ae1a845a994b501620f3405481190782002c04a839303fa036c97991df0db20a94357894715a610da094c191024b2d642bf40a781521a8434380b1078226245a984d7079a000408c8135001613ec05389430d8e07d40fe81fb06ae0a9433482c9029a0e2a08cc067027103a605880a90d42000426b86870da61b2436085550aae13d44c483c101be267427e8c9f17dd037e2cd8a79019b007452140b18152000426b8807262624ec60386d30d8226240d685a115cd02a605880a9061e0c3426b81191c62301a058c0a9061e0c3433b84d70aaa1854a3980b10fe600d409c83c90e4a113407440a9861e0c3409480cd012200d41ee83db0f16) (ReplayFast.packedGroup 6 0x1945d940d3a64e19644e640cd8d0e4a640d092c30889007e00f81b28197007c27340c5803e0aea05fc01f01ed02e600f92308163007c967407d803e2642017c01f0e6500a6014811f0242045442f89a700fa42ea014c121029200a401782cb0162039c25391c4816300bc2ec8105086d00be0a58115005e02c4138867d017242d431f90a88173176435b84370bb2047408a801b005e0994815810d13d2087c8ea40b18bb210ba054c5930231004633794c324fe0042053d1010481009e8398026813f1e1c1e88c008127077c5bd408f98fa1b5c12c408d89f6002c1a4408ba6ba4d245ae408990e60a04141914a80ff1d84698407d82be485a03dcbd9009b2c240328ce6805b2f5c509809f168d007e00f868b003e3d8c0168df9118900b64188c2b003f01fc00f802d009a04b4482404d803e022c044819500fe00b458d8904805b075400fc01f10de007c03f887f0d0600b40588868805b013403d802d00fe07544bc407b80f61bac03e808b011e023404988130de6029c299807d011e023470489a0812701ec375807d011e02340498b51014f022c04789a512b614c44cb855b10a9024e047808d0fb62d4430489bc805b013400f808f011a222c01687e10d762d4444a402d80f61bac03e801f110e024c045808f12b6220c2a7802c809b007c0268895003e01f4443808f1019024633f856080fb007c047808d0122013444a807d015101360ec807f0099024604880a68153007c03f808b011a21e41b0887e8123023c0468b51102a1bf400f808b01220d840ea8878812301fc04840a780f61aac4d740738d02158200fc07b00fe007c03980a90172029a054c07311c22544045808d015102e6045808d03be15fc1b0878d0bba2302054c905220e082445740a791de077c47040a5851e04c40c8407380e60814452808b011a25b44f882ce8123254444f8904809b022c046895113e2241200fc01f06d202940478089011a1ae4232804d1afa029c6c6404d88ca4cdc35c80b3009a510c13d801101ca25ba026c465261e023c0468dd71ce2262c0958e76803f1bac0478089011a007c23294211afa39c4991812b0b0d007e03f83ef015202449f993c3003e066402682d7085a3262026c9b91791007e97080b9009a1d8c631801f017e26e422840bf8116023c08940b99346022c044808d205212241398703204e40e42db903081531bac48d80918122241430888db27e602e405f89108123029405481310122255428b8a530d562572054c089011a02fc4bb88e70152256205fc9b90aa61bac5a9885d033606642c5926f091102e634080b18112023492e82888153227c3c881790511029e90e8354814b0fbc9f94093830e1192048c78f113d01fe005807a80fb32443c8407b92561a0c047808d13ea272a030c381070500d6004834b006a005c004898701ba0e1c60f91f10e9647d4203853523e500d65aa807d006300d42ab80010062068a01ac001002e155c01884d7106a01fc0398009006a0d444c38387183e47d40b18fb6806b135c7108001002e155c018883500fe01ec09a807300121a1c3e2803500c24ffc34e80dd0bfa0bdca5381470982053c3a4403589ae00040188835026a002404880351c42005c39287968123135c6c88ddd06c501fe03f80ff034901ee00484d70cce2d9a039c557001226da018c00909ae209c4af8e8d026a04dc04980170012135c343803100e61a7437c807b25060444184831103e626b406e872f0122046a03dc00100123a340cb803100e601ec4c38387014a307c75140a581263a3409b81350df21a740cb800909ae1a1c184831103e60c1a03dc07b181219b2048c85d00623a340cb81350aae005c004800109921304048925911a2171c4a780ec812304242608615090501ce0188009002e209c2fe85e3148900c6004834e805b00042e3801707f500ae1a79212802f00ac3df8009002e242468e892709ae28b461c92a5119624c42f381490ae200b447e86c909fa209c1e5834f11c6261c53d8c390f7e0d3c5af88e30bb229fc3b388ec802f00ac1e58031002e3d8c47c401780621efc004801700e630e4052875a80e701cc018802b07c2002404882ef069e17fc7ad928d242e058c7e240918122005c01887bf0152029c3ad40a980e600c401583e107b61efc0048001089e137402a8095069e3022053c009014b24743174095a8ba0ab2048c02b0062005c3df83e107b604e408b85f1130e1d6a00bc7bf005601cc01883e107b6005c004868716aa153c22986ef0b0a1ec42b480910272172c01493f10a360254344862f063902560d693090c5a000404a85ff086e02948d18987158d025634893090dde18b421383ab048e468c3178ac6812301cc01880090ec901ce018802b0f7e01cc048898716e20402048c0311ec60242039c0731ec601cc018809180560f2c47c40738062002426b807317ee312c17f9327024e04b49d98a7a80e700cc039891d187e340417f85e10a2a049c09693b314dd01ce48e851f12d500ce62681908063002426b800b0d32212c36488f2805b179c9398d1c8057301c01593130e7900ae40386c9001200ac425931310ba01f4015c02b001221b4603800b05de17fc3aa84348057000440386d326261efc60386c900120ab441f8743019e062474f802b00160602015c84b06a1005e004866709ae))) (q (ReplayFast.packedGroup 6 0x1fe07780c71aaa001469c80191a8a0ff402186851a5603240c580bb0e424e3c03f94a8819334e400c8d451a560a1436686d1055a1a1c0648685114e261c0998d2e81df031c6aa83b700d2001469c80191a8a012c1fe804308b611e469585d50e424e3c69094a91ad616a416a8630818f040402140c58d0a17347ad40b5a7ce010a025c0430bb2198432e810e8087012c002868500863c5c71780b50bfd010e0b180428187095474940b9930e03e2034c65d0cc6127c281404380861a146b385ff0cc61c146ee945b1a91012e00286850c0a359c71980b91e2d010e02585a9000a010c1fe80691a7238cc7128e2f084e0104711811100323864342861f1c26056c70e834f066a373a034c04307fa012c2d48019018635146b38d4d1aaa109c0348d510766031c12480c51a79031e06180431ace109c6a8804b1aaa00646a283fd0b52031c69e8f3329ad031e6aa84271aa20ecc0348d4d07fa16a4062c5c51ad612641fa938f003235140d880c48187012c0218163016b0ff42d480191e2e358474a8eed084e00f412a80f51db601e41d98713269a4d5c1fa84991e32171472b81e51ba1010e002868501d202d402186051e2d010e074800500321a1c05c8d451a9a355415a8069080235441f2846908f2116c6ac8d2b0922010c0778285036205c205cc0e900321b4434286870d9a10642078ed31d160f9423c82ad1b120a142a040b59a7238942078e2e812b057c240404b8032537474d8d67000a38cc12a80f51d9a025402086d10d8a1a141d5804b0e321dd4061827d031d012e0638078808301046a8804b1a7102563428095084e17f204ac0051c663b347798d67007a006474d8255056a1b3c36886c50d0e1b340d8809509223c1445083bf08d2365449b831f090102566b380191d3603d405a80b8800b025400240b5881e3c5a037c01904a609446a24005800a176405a86610cba046c03780f30ba62d340858d9a81e74f9c002406f816a001408d80f30bb20ff4330865d00de045c697411b8bb20064330865d0d8a1a143438f5b04d2174c5c082d106a501be037811b02a636d208dc5d90cc2197408bcb4d021f174c9f3406f8d0a0d3c0a2815300de00643428db91b562114389934d07ee01fe2d48f5a80df01bc2ec86610cba19943428b4d0ba60d1418e87d909421e02002c0f307fa02d400c86cf0da21b143668117021e3a6c7708ef3007e0ecc03f848102a637bc0858e5d000a1c5430f410b80321b4436681ef066a5254050c66b0435001600c8e9b01ea3bcc36786610cba1b4434286870ba6397412780051e3e028473c81cd1be20c6c085882726d209a2050c4a104dd01fe00c8e9b01ea1a1c5a6807f027a3974698827d0316187c08587151be24efc73c80a105263652087c685016a17fca2680190da21b141a9810f263e0eaa08bcd610d0e057c49f8d2e81e7536c07481011ace031e07980c682031a1414a40b5816a3a9404ac05f00321b4434386cd04362e3410f83ed08f2025205ac20300321a1410d8e811a9200fc0808eb70c0a17fc1fe85a91d4e3ac405a80970c3e0446389934d07ed02d636786d10d8a1b345a681610169040600c8e8104fa1a14343825b108a346438a93bf020201bc5958b1307aa193c583873913d202cc6c141018d0a3464342867d18a22b12079c42308323b82063cedb08363c5a020c03f007a388a014c3a101d10086037834e8033031c00c80290082045c32e81010236053418d80210cc21a1433191c5267218141fe811d02c6395c7638e2f01e60afc088411d9b7a146c10d40c7822e197401086610ba5006608b865d004219842e98041022e197408d814d0042198434286632386471416593390c0a031c082928d0032386a063c1170042010408d814b029a1b3c36886871ac2057c697813d27fa23c406384308203046c014839b023a35240828100823b00a41cd81631d61046e08b80410052008432e866506860e6c9b941178042198c6ee804106761b4401486c5066a0ea2089c021021f198c6ee409b8d0a086c38740418082086c3428687069e387407c8f631956146475840418d9e1b44342868700820d3c011885e808301040718685069e352436786d10d8a1b340ae8157016a06246ed404180520bbc176809b0da21b14342834f1a920ea43fd81571bb500a608b8041021e1b34368946d0d0a0d2c01086610cba197c33182c9100a05bc0fb91c302261d7c2838029029d045e02086850696099c750410fa8da1a141a5821b1c3a11c438b8d2706e23a82020c65d0cca1a1402082c9058e514a020c0210d0a063c402816f207e09f408785a90d0a1a1c1fe83530dfe22ac7568ea709162ab40ab83f91d4a376c3d6814b277e4ff4020886482271a14087c605052a0d4c75b40c78cc2197406385d680431a142ff86851eb6043c342862d00423c7a088c1e5049608b440b410f8cfa18b478f86230cfa18b478f8f63021b1874685410981f23682080c73110bd02c63118691108e4bb4a3f8dcd0eba1cb440d81bf0b7a190c15f80b081d30aac0c680e90cfe04045d7852f174104063bd818c81ff16440db40f78b5645a2074c00b01d103b6998819081d320bc5e580e9031903ae1b4834c81d301941ca40df81de0a1417540dd942a0aaa044c87301121e4c82540db84361b8a06cc79b0fa6064206acca115ba) (q (ReplayFast.packedGroup 6 0x2b7c0328ca6807b0064653403b841e216a00cc00b0042230c00c4039825a04c452d4021990a29b45f4884d025a367a00cc0190016007667e87c717d100667b18c3716e62f94533812d06d9000e08980030cc20074010865d0d0a006436685ff0bae0ae43688265055a063c0278987066a026a010c021003a000c36786d10d8a1a1434386cd00464aac7ad809480431a140108039052a3c5a01cd4db0043007478c80191d2a000c010842d0c7a3c2a010c01d1e32006474a863b1e2d007600186cd0da2007410d8051043e07c456a401d8042057c00e800300321b4434286cd1c5e03e413282ac8043000c36786d10d0e008c36680190da200ec156801d0d0a042200ec0390ab6007430c88330d0a008201dc265000500e632e86630a050076001865d0d0e198c284885f022a0032002c41301d1000e002800300321a1401f85a9007200f400e8d451cca38f4a6f8edd26ae1c4c01d83fd0bea181474d403b80321a1c40b80791c3200dc01d944d027e36aa00ec685007a00e401f85a9000a000c00c86d10d9a010410d944d04fa19ac00e81e30086537c02d8e53056653549ef93570ee21c4c175839100960ff42fa86051e21016e00c94df0d9a1b4410d866b03c6007413e944d0b521a1c02d805f072201a403c803b027e369426d8db880d31c4c38c93570eea535417582b11c71017e02d86850d9a0064368821b0cd6078c00e944d0b52012c389935729aa0d4c04b405b8d0a0ff4302895280971a1c03c803b027e2192021c0390d9a00643688041043619ac0f182a90d0a00f401f85a9000a000c6ae8d3d0c7e53546b387570c0a1e641fe807c807b00e401f80050006006436886850d9a010c10d82a9007a012c6ae8d3d1a9235040378d670c0a0ff42d48685069e0c6c11a87570f3201f2025c687049e24fc0ae8da4807b006400280431a8a3a5400c868702c224fc6d54039803200f40f8821f00b600e46a28dab02c23a5201cc039007a07c410f805f043609f4a2a800500061a14025825b049e394c6bc8e471cba20846638e4a8097000c01e9455007207c410f805f043609f400286851aba34f46958d5100de01a201cc03d28aa000c0f8821f00be016c01b821b04fa00fc0028685009600e46ae8d2b1aa218fc034c8211ace331c6aa40398d9a1b3c242868700d2363c76b8dbf06ba0ff40c9803880d316a40348e4709b63b4a034c5a904661c4c38a934d277e085c4108d88809700647488d451afe3a1c0518232807b00640208e19000a351401e80031d22010c01f85a906563a2a020c685000a010c01f85a90006006436886cd009601a46ae8d3d0c7e535c6b387570c0a01043cc83fd055a01f66aa94a9042e2332034c03f0d0a0014021804b0b52000c00c86d10d9a537c0348e530c7e3974302804107fa0ab472588170e264d3431282171c9e22847234069807e1a140028043009600f42d494d726ae1c4c30f85f500fd012e2d48005000634e4709804b1c55010e02180691a72093c709406984aa02da021c0191a8a38641258e3c808300fc2d486850c0a0ff402085d9000a000c00c80431a8a386471e94df033e205c07c868f0e26264c9ab8e4c808717642d4863d008634e4709804b89b63892021c0fd0d0a03e42e78833056a12340df807d1a7a00f405f4041800a000c00c8d5d1ca63a4471594df049e05a4a6b403f80061a147ad85ff1e22006474d863d0c5a3c7a002c00300321b4434286cd044a00142ff8f5b1ae6359c74d8f11007e010471982a504aa03e45498a910c7a07a2020c0190da21b340f780a0807f09f410d80191d3638cc13f8e78800b010c00280030096001403f803f0086000c034804080ff000c34283fd0c0a538a034c21b0b5201a42e28f111de638cc12a942680d31a140c78391043616a4034863d1c6a095401e832b1ded01a67898ee91c560adc12a803d01861c4c38c934d0eea52a406f8efb1142363a020c685007e086c02180050b52000c03485c50c0a01041fe807f1dd101a6a71843301d1010602085a90cc2197434285cd0c0a0ff431e8ef71dc638d410b848f018500fe0218005000600fc025cd670b8a35ac31e8d5c807f010c0028003007e3ba477985c50c7a3bda01fc043000a16a400180190da21b3401f85c51e22538c074843304620ab471988a1007a030c0258f04807f09f402185a90006198432e86850b9a18141fe806900fe02d4771803f042e1eb43cc93bf0e3620840618d97267e38d205ac63d008501fe00c94df0d0a3c4c76b82b701963ab41a7832f066a3b0c0dd8de680d3006436886cd04620ab445080691c563bec01e8923018501a631e8e351e0e00f4061804b891e1892021c0191a8a058c74a4005803200146a280031d22108407485d90b523a2c2198421003208c470c839f09164c0a002c5d90b52000c002863f1dd2104407484330462096c00c94df0da21a143668e2b007a214477d88a11b1e0ab414285e901f10016001863f1ab9000e06380030086176421a40038006271477f80031ac2006474a80051c5e00f4776804310fa16a405a400382c60014021804b00d21b3c3688687000635641df88a108d224dc0d480c880d31764330865d05aa0312001c0ef008600646a280051a72095c06380690006176436786c500fe040ca158763098e039c0c5827d0ae616143b981cb1a99) (ReplayFast.packedGroup 6 0xeec0164011801201b400580110066248447a897d118e37cc8da896480670044004805f168201b40058bb900661bac55482df100e23dca4f86a10f822d4c08c84d705e609ac04e803e80670044036800b0066017e0048b5300da017c005812712fe2fc202fcb5300da201c08c86a10dd61f0402f809d8e122934300405f801201b4375821b100e23dca4f801116a6002c09384d700be00fc1118471013a2cd41b781eb0eda1aa204ec20915a2098c2b2836f08e22b8c130405f9712323465b85a51651004626b806d0022163404e859100be0b3a04ec6a10bb21adc25e86bd007d017e008865716a6049c00483150efa1ac42c8880707962cf42d3401180220024036800b100e0f2c4bf876880bb19fc39b401180da201c35086eb0f8223dc0088a4d07850046004806d0dd6086c5a980a9026a201c35087c1045e176445f805d0796002c09384d70f7e2524179801101ae0e2c02f88dd120e0bc4480405f8b462244835401187ba027419e805f04762e54008410181720a54302916681f302e410d82950c0a29aa036c00916a602d426b80f926f601b207cc12701de2d6407c40f38796301a073c06d01dd036e08980f30222061408040cb829e00e432340b19eb617fc040c34f01b501860858371039d006e05a8f5b00c2020408d801b02ee021a040c10904fa19fc08d83910161018600d80b50236163c7ad80b900c22bac0ba80ee80c302d407388910195012603280b480373ecc00d800b04d1006e5fa812706ce1bbc02483ab10864f042a983670346071437784ef17560204153801b0c4d012642193c102061bbc2a984ef1bea0184024853a817f050c05f41238cfe0c4a08bc0ef022e048a0c3c5d91eb61f0434d8187158217b462341878bca176c55f418187fa0fca074c42501d105fe25680e882fb101c074417b880a03a20bcc40b01d105ce20780e882e3105c074416f883203a203bc07701d105a62f980e882cb145c074415b896a03a20aac40101d1054e20f80e882a3143c074414f8bf203a20a5c5250ae1051e29287888033116400c41458a9a00620a1c549003104fe2a380188273137c00c40eb8ab203aa08cc05d023100463338010826f19fc532409d8aaa1a32043c2af016a031c91380870222346407f4087855e02d406392270a86346430a80870872140414d847f0139043625d858280db031c08680cb00da02d2099c5eb01d104b63c58784825706442bf879b0775048e07793450f6902d64c380b48243261c2da40db930e036a016c9870059047e4c386c2823b261c4e0411b930e0c7208bc9871829044e4c38b6e8223261c5eb410f930e27f2086c9871759042e4c38b9c8213261c4694101930e31ca07cc98716b503d64c38ad681e7261c58340ef930e2d1a073c987152d037e4c38a128197261c55740c9930e2c4a063c987059e031c03280b4818f261c59840c58c460432061c37506f62e7a05fc449003102ee2468d68816f0f3c07440b5991e2fdc05b80b517ee1f2464740b78e4629ea05acc8f17ee0c049938131006233ca059c7e300161812051c6831e350286279843101d1026e31e9126812b4c1c3fb85910fae24e2001c0030341004e00180128127000c5df409180060d02046c0030d3d022e00183968103000c2b3407f80061c3203ec003073101ee00193fe80f3000ca4840638006018a037c00321c501a600191ac80bf000c17a405b800607e2026c0030781010e001867a80834a8c655403f80061a84a17867a803b1fbc0744019803a002c00c803e807b0da42064019807a00645f2403d80322a9401e937f28fe206a01ec019055d00ee2f6803b05ca24ba00cc1df007a010c020821104fa0e4400c821b01160bcc1a4914a8033007400c85530082084413e83910d361f0410d808b05e6455c0b1949903c23df2021c04104220b8c3cf857e808301040218019006200f4026828f02621a0ca3f8091108e20945f8881b0df61c9c2ce83d5040616cc66d404d808600640188801009901462f681bc809714740744043812601060208b7d0722010c5bf85db112e086c546808b05e62bac1eb81bd22ae049c764404380822df400e92e101d21fe45464041807a01040748019003a326401885d9009a145c4e34041808200f400e869b00324b8402187c10bb200c403d806515fa29c458c4043816618545ea84bb0895010600e83911a6d00f600e803d1932176458b801d0032154c34182c2807b077c67a401d803a3d8c5f28b17003a17dc00e93cd25ae20c201cc4b101d100861e980e88033261c010803d0032010401c80e925c229a43118a670cfe28f42a2881b26fe277a01ec0190086012c0ea803c80970104096803901d24b840ea80191952163c5428ade808707545da40398072010c00c898703aa32b201cc043141229b4290804b007224d452d404b8082010c536868b0a424b1c418877914122d542c98127023238b450d40438032012c51e804314ce17ac3f689de8097010402586eb00a202a4046405180822d54025c04b00862c2458b8517077a2b32025c13d008604b402086eb07fa006403b804b0a2e013e0ea80d480973d443c58081010631c40da801b019e4ed2021c019176a075450440418032010401fc03f176901060218a0903b20102021c1d5145e277c61a8a668083006465281910afe33d461a8b14807f)))) (q (q (ReplayFast.packedGroup 6 0x48040b88fc082d305f40bc8fc082bf1d8c006415982b23eec0b791fc82b305540b98fb880930034024815b0149055e0a9817d1f7504660a181510231001e53e835d01ba41448ed9199000e45b2027c04f14c1053e58082111511037e06a8021016e037a0a3c6c90d96008a005c00b151d030e00580c2802f0b0c00b408f811e005a0a2c00b1191026600580988287148c00b413b80160a6209ac00b191504ce35b8016825f002c5594127801651b2091c00b0d6504860058940823f002ca02411d801640fa08dc00b08e104660058a40822f002c22a4115801649f2089d499002d04463e08016821f4ee400b410b80164d7a084d125002d041e6c58016820713e400b41018016240a07cc4bd002d03d6357801681e71bac00b40f18d5a005a077c699002d035600580d481d3002c56d40e780162ec206fc00b1935036e005838a819b002c65740c980162eea063c00b153902fe0058bb8817b002c65a40b98bf6005a05ac00b05e502c60058ae0814f002c59b409f80162a1a04ec00b18b1016e02d80a680bb002c5714055813e0a3c02a93c3002d015601e8017013e0a3c00c800d007e1a6c025c01715e6011600580d500761a0c6c29343162100fe0058348807b013c52f4035809e277200cc045013e005c0058045001a144c00c90cd1e1a04bc01a81df153a280c5dc85ed24921abc2fd8bbb0c4605d40358b3700c62ec201ac51303be002c54e8a0300ee3fb41328747071a00f482a916f23ca0a1459b4019801600341a48045013a0034022805d06d600d409e812718aa051402a81390032156c2bd803f0de900d6005945b06d6012c28980d506922a8c1978e7d006a2f7a02ec04500ba02a6289809f8016027202ec00b024e011402e8c55013b077c06a405d813a015409e8145008a4884005912f269e04f40ef805d06d2066c59b92c3173e41548b78359050a47246ab827480bb04f49b48023022a3f247f64055801604f40a2800d008a066402a802326663fb48b7815703be444454e8335146101160c880b100ba2a8c0228aa90042300c167405d8162017403b809f029e0b9403b8647103a208c395870726fa2e8c0b2802101d1027e5ee81651fda027c0548a0c8163005c9e18017013a0c6c37584fd030e08140588607155502c600b8093013a0c6c37584fd030e01741728647015b469440d40ab9932005a054c0170aa61bac638409f831604bc09e90cc80bb002c04e831b01aa1a9c02e813d140604bc04f81652199027e00b800b0dd613f45dd81870c0d017604e831b0aa6027c005809d01aa0c6c5dc800b153a053c03b8165004202a407483690f6e2cdc3fb805c8153002c2a98a9d013e059403b89811fd9027e00b800b0dd613f42c08bbb030e314a04ec00b06920032049c04f140d009e00580f1004d014e3e6903700a6287419386d5097223a2045c16500960a3a006c00d1f7e058c908400da42205640af90f9216a0454001800c810f0a3c0c880a502ca3782018c14f0061020603b8f50809f002c027407d91ee005a036ccb1210501860a384e32229017e04f87aa80bb05a443840499e8e05e485940458266053c554400b8016005a01fc7eb0ca2334a01ac0170bf61c02019c01700161ff41708454806300e4768402d9f8248040bd9206802f000c016801701cd00b600b80868057150c42386b1258a011200dc51301a5005e02480c90fce03d2008c0210021005627883150cae1722008c1331831002633581ef1259000e0088003052a00440048087002a080c45880b48013004400180090c0a020200ac011002a00ac05a401587960054001801110ba04ec0834015802a004401a818e802b00b400d8017002a185423b885d0061005600d84d7002a24ea018c011001202d40198182802b005c00d8479002200b40018009002a2d540d6834f1496040200ac017003611e41e58011005a000c004801506e61e1401840158006005c01684c925de006c23c83cb00221554004849f094200c400082ad069e181451d807d002a486c370921e806302d4019929e805b006c2aa80170022000c0048031007e017402f809308f24bbc2648367035225cc0c48e9f1d66022c01681da80bf004402e803109ae288c001800910ba1fcc05584c9031203e202ec47708f611b442e87f3026a000c26486c70012135c6c98147017e0fc494292fd05a100fe0088031031d00567db801502ba0624858401b802e000c26080110012006c01a803f039e01843d080ee807f004442e83cb16aa049c02e80b48037005c00180110012130431c80ad003500ce08b82110322075c06f402d823e04741bb8120805714040634017802e00440018604802f0044004802a8007000c00484d7145a004400b811b016a3d6c2c78011016a19fc05c925280072d4c0a186c109ae301c00b87bf00220024058869d1a3a000c1c2834f0172031c8b0843d01b500460088699001222ea008c00b00120d24309400980120044364854f0aae00b439a85d9006632c40c140338022153c016800b0aae2502016c01100121b0435084d7019a00442ab84d7005a14dc41e8c0e805b00442aa80090aae00b444c80bd180d00b600880090aae02d401680df0066043a016c009017200b2019c211006500b600885550012155c0a1854f005900ce5f88123024e03ca016c02d03ae15fa016c16d204a) (q (ReplayFast.packedGroup 6 0xac57d803900aa009c26040338006005400285d9005600d4586402b826205940694015800629f400d80050bb202e407d8015005600d401986530d2207fc59683b513c900d60018035076a2c42019c005017203ec4008131024a00b6086855b0eb900ae0018b0d1002043c58f4015800629f42ec802d006609f401b8691002a03a458088b5160a081c5ac8dcd103e4bb43ae82d901fa0dd405d40158056320c0398847264e373459486bb0df64b1432c8014806f2c9c0158b02805b000c0164033800604c4016cafb161a03fc588401b800600142ec801b15462aa409b929f155602e4010401b800a176400188b110562c32007c61d103d00160558003000a003c09880d503be0292007c00301560644002800f02ba077c05480c7003600ca009d3dd018d003e055809880172aa45f98e7d017d001e001805e800b004c07781110322077c001801301de04440c8800b01aa031c2898099005a03e486a8007127e45d4002800e8067000c07780f9000e3fca016c0c7003717b405f40138156000c00980d50036004c0588065019900a603b8fb0804f000c57d8b0d0072012a009c0ef03be004c07c4005866a0012012c0f50009007e0788004803b024c022803c802703cc0944011968a0352006c1650021002e01f8004801305944f3400784ca051c15e4005820e1b1c3658005000e0034a4a800b001204d45f381f680170014006949500fa000c05a8013003a007c0a88025004e02240058155239d009e3c5802d02ae057a012c2b90442056200fc005016a0034a4a801f20921ceca18401f8266001400687b3243202d48e8801f013e18740a2401f816a00148e88133001a1ecc90c801d0d020b943118a81003e2a0a00ec00300fa02d409980d5003a0ccca6291d0803b000c03e828f002602d409985d902b6042c09d4013820e1af4006800501de040c037813900fa001c36e8003040a525409987b3108e4afc06c855d09c2091407281b9029602d48fb91d31e5a0514097400d800e001408386cb0d921af403e800301de00cc012800d020618b40098d65048219d433c8139003a04ac04880610aba4d3c07b81a300ae42e2006c025004e086c00640278c0204ca006c025000a041c36586c90d7a1b1c099807d000617142e0823b004e00340b384c102da00b46d3833b06721ebc0468091015e03dc02b90bc804f02d4388817d241618f48e740258066001408386cb0d8e04cc01380b9004a047415c812c804f35940134025820e1b1c3658e3f000e001401b8135004a00a201bc02d0006041c36387a507ca019c03e878510b2050423c80488067001408386cb0d8e0b1c1668037001200ca01bc07d0182001416a82c701a2041c36486c70266059c3988265057a003403d87108067030408386cb000a0ce411b82d305aa039406b80070d921af407780030066010c03f8069012204e490a806103721d4c294813d02c242f2019d1ab0cea041c3658005059a01f40608339058e08f403386c90d7a000c077821b025600cc050804d27fa016c02c80890352235c0364033800608142ad84ab01521d4200ec2d301b5001e003801d01de3dac6194007819e0384002813300fa000c0038244803b033c0708005020e1af4099807d01de000c0a68079000f08fc05c83270992020c00e4005800e038c0708005020618d401b81331ed6041c36386c900fa059c09380330c42219c00685790285001600380cf026600dc41481070d8e1b2403e8167000a03743c5873e806f001c099807d006e02e42648028806f01d401b809680eb001c08386cb0d923a7c03e8003038205249b48116806f001c07180e10c6a049c19b861d059e019406240339ed605346644005800e049c06781070d8e01f4264816f001a055c3c58085000a05ac3c240078266001c03a842d001a10ac01b81070d961b2403e800304ca31ac03d91d12402481c827803304fa2ab203dc07d0242045c2bc807a80eb00dc03a8e69040650f400381030266021c03e8003011603b4415828e81db000c28980d519de0b940ba408b8322144c5ee408780ea001c08181330bb201ec08487bd136a077c064407b8266176403e87ce80eb001c081807d000605cc00182050266176403a800300fa2c7c5868801155101d63038a5d09560f2c050400780f6001c016c1590059001e01b81070d8e1e2c03d80050e8e1e12002c21b000601f408386c702661b240b3800d00721e2c39f80ed0bb218042d48007060a01d4002915e80f751d409985d900fa000c01b87a51cd229f403d81070d8e037400684790f0a0a6c04393191529021e001807d011501ee0b48157240d00de03e817102460034083810502a6000c1e580ef023e00dc19f82fd02b6021a01bc15300060f9422d87a5020e1af4077811900f604bc1f5815b02fe47d401b8fb68233041c0018a730232506a082c135020905c60b88003040a0b6c09985d906fd05d631185d902ea3a24084c55b0aba04e4084417590ae1c2c2bc864482e3040c03e800302e205ce5908aab10022c3a0b8c171020602f403e81df1a0105c6001810300fa01940c88bdf0a260454157921882ab05f40aa8173001a47349778faa827739fc63741038172040a06ec0dd09820032082c105074a1e2c09d416fa87a05ac182416d81de32ec942850a806f00dc237415382da00140a98fb882db) (ReplayFast.packedGroup 5 0xb94018857d003a1a0c0078ce301d6323200ec683001e2e22008c00100321a0c00280110bb2001c172800f0039000e00180a8804f000c02540238006008a012c00304090086001804e803b000c678400b800633ba004c0070006002c000803d133e002452a80b706410026001803d00120002005c003000a002c009801905ca007401080250c2a267c09e8121011e0202012c0b5043627e48ab40218006002c0b2803c803b075400c400b8016000c01280050bb2006400080130fd212ac00e820f000a17640108918804b00142ec80010032004c107802500060a3c0ad803a804b008494f40198002004400c801b80ca000200cc003002a02f406a80010262001405c801302ca01dc00d801901be0f944a68fd68037000c0058015017a02e4009801b129a1e2c21480530fd2048200dc003001601dc06a8165000204c41ad8081027a24fc031811b1f0d0056001801501aa001c00081310d06367c04e40198006037c1f290c4802b000400980ef0c46002c07c85d90145002e0128004800f000403280128003004c00a800b000200345f94001800210a40018019000600545ee8005004a006c0034001800600545ee8005004a006c0008027000f162c3f4813f000e4aca013c003000200660c8815b00310006002801b06b6000400a82e5004a00a405a80b303aa018c506400b800216a400a800a80370014001801500022f740b280b90017002c1b78ba6802b000417280050bb219fc00a400d81720012000c003017e000406380d5000a003401080b9019202b468a400d817e001400080c7001a02e4064883b11ca3452006c0bf000a00942ec8001018e003440d80cb0c8e039c255815b008d003600180050bb203543fb87d10b3e19540b2800309da0352000c003017e000406480d5000a02e40064001817e031c17080a7000a17942d486010d22188c4b48d5b0186000416786230d221ef42c782e502020b8405382e705ba0b6c00d848d005e1e64013802b100616ec04d8409076e0602015c623012a26cc30a80e6804f163c40d881d0fee1cb404d8d128037000c06a806b0c82039c40d86151365004e001800500222a8c2ec8aa9002602e40108c19000600445518005002602e40b240139556004c00186230d2229f49764015855e207a008c003000a006c00a8011004e00b40158b0c805b000c95180211049009e0018a7d0172009c10892a3182e20043488623005a1e6a013c003161a2004087879a8023000c00a8a7d0036001400880b90082006c0a780050bb204c401b862314e2017440f40118006005453e802b000600142ec801115f600e463740158006001400f80150066))) (q (ReplayFast.packedGroup 2 0x9c2558112801300240b180010262034a007c013002a003c00d8d00801f077c00c40098012000e0038003000a004c2ec80190002009400a800d00a234040ea80170aa629da004c019002600040288007002600341728fb1022a03147fa4007800e00440988000800f001c00280130bb2002400080190d06) (q (ReplayFast.packedGroup 1 0x2400280130002003c028800b026207542be8a77170e154c1b480230c5a031486b400980e20016003800d002a003c0048005003e008400585530002) (ReplayFast.packedGroup 0 0x19000e003400a80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40139 : (runProg 6 (evenMask 217) (s40139,get4 s40139 0) p40139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h56 h63 h64 h76 h80 h84 h90 h93 h99 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,Z6888,(R u1 Z3 1)⟩,⟨Z859,(R (R Z4938 u90 90) u93 93),(R (R Z7744 u28 28) u108 108),Z859⟩,⟨Z1820,(R Z5419 u93 93),Z1820,Z1820⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6260,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4082,Z7084,(R (R Z191 u76 76) u84 84)⟩,⟨Z1079,(R (R Z5057 u84 84) u90 90),Z1079,Z1079⟩,⟨Z1974,(R Z5561 u93 93),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6494 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4260 u90 90) u93 93),(R Z7265 u99 99),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R Z5142 u84 84) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2228 107),(R Z5838 u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3325,(R Z6660 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z646 u93 93),Z4452,(R Z7581 u99 99),(R Z646 u93 93)⟩,⟨Z1584,(R Z5288 u117 117),Z1584,Z1584⟩,⟨(R Z2501 u108 108),Z6060,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3570,Z6797,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,Z6912,(R u65 Z24 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4961,(R Z7787 u108 108),(R (R Z915 u90 90) u114 114)⟩,⟨Z1837,Z5447,Z1837,Z1837⟩,⟨(R u56 Z2829 56),Z6368,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z268,(R Z4124 u84 84),Z7104,Z268⟩,⟨Z1121,(R (R Z5077 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z5611 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6534 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4292 u90 90) u114 114),(R Z7339 u108 108),(R u65 Z428 65)⟩,⟨Z1359,(R Z5173 u84 84),Z1359,Z1359⟩,⟨(R u12 Z2262 12),(R Z5926 u99 99),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3375,Z6712,Z3375,Z3375⟩⟩,⟨⟨(R Z700 u80 80),(R Z4627 u114 114),(R Z7619 u108 108),(R Z700 u80 80)⟩,⟨Z1643,(R (R Z5328 u90 90) u93 93),Z1643,Z1643⟩,⟨(R Z2582 u54 54),Z6114,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3617,Z6816,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z6959,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z4985 u114 114),(R (R Z7828 u99 99) u108 108),(R Z966 u84 84)⟩,⟨Z1888,Z5489,Z1888,Z1888⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6410 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4163 u84 84),(R Z7145 u99 99),(R u7 Z311 7)⟩,⟨(R u7 Z1148 7),(R Z5097 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),Z5661,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3198 126),Z6580,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4352,Z7501,(R Z491 u90 90)⟩,⟨Z1390,(R (R Z5202 u90 90) u114 114),Z1390,Z1390⟩,⟨Z2345,Z5982,Z2345,Z2345⟩,⟨Z3447,Z6735,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R Z4688 u114 114),(R Z7649 u28 28),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5352 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,Z6152,Z2643,Z2643⟩,⟨Z3666,(R (R Z6844 u28 28) u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,(R Z4049 u84 84),Z7041,Z88⟩,⟨Z1023,Z5016,Z1023,Z1023⟩,⟨Z1931,(R Z5521 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6446,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4203,(R Z7205 u28 28),(R u71 Z330 71)⟩,⟨(R u56 Z1195 56),(R Z5120 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5736,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u63 Z3231 63),Z6622,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4393 u93 93),(R Z7525 u28 28),(R u12 Z561 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5241 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2417 63),(R Z6014 u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3519,Z6756,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z782 16),(R Z4914 u84 84),(R (R Z7714 u99 99) u108 108),(R u16 Z782 16)⟩,⟨Z1753,(R (R Z5378 u90 90) u117 117),Z1753,Z1753⟩,⟨(R u56 Z2671 56),Z6204,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3738,(R (R Z6865 u99 99) u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3792,Z6892,(R u1 Z11 1)⟩,⟨Z875,(R Z4944 u90 90),(R (R Z7752 u28 28) u99 99),Z875⟩,⟨Z1824,(R Z5424 u93 93),Z1824,Z1824⟩,⟨Z2735,Z6276,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4092,(R Z7088 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5062 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6504,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R Z4266 u90 90),(R Z7273 u99 99),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),(R Z5149 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z5848 u117 117),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3333,Z6672,Z3333,Z3333⟩⟩,⟨⟨(R Z651 u93 93),Z4528,(R Z7589 u28 28),(R Z651 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5299 u114 114) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6074 u99 99),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3579,Z6803,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,Z6920,(R u65 Z28 65)⟩,⟨Z926,(R Z4967 u93 93),(R Z7801 u99 99),Z926⟩,⟨Z1857,(R Z5458 u114 114),Z1857,Z1857⟩,⟨(R u63 Z2836 63),Z6380,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z287,(R Z4130 u84 84),(R Z7118 u28 28),Z287⟩,⟨Z1126,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1126,Z1126⟩,⟨(R Z2024 u99 99),Z5627,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6544 u28 28) u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z441 12),(R Z4306 u90 90),(R (R Z7358 u28 28) u108 108),(R u12 Z441 12)⟩,⟨(R Z1365 u28 28),(R (R (R Z5179 u84 84) u114 114) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z5950,Z2310,Z2310⟩,⟨Z3382,Z6717,Z3382,Z3382⟩⟩,⟨⟨(R Z704 u80 80),Z4642,Z7625,(R Z704 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5335 u90 90) u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2613,Z6124,Z2613,Z2613⟩,⟨Z3633,(R Z6825 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,Z6973,(R u1 Z44 1)⟩,⟨Z971,Z4992,(R Z7844 u108 108),Z971⟩,⟨Z1897,(R (R Z5495 u114 114) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2935 57),Z6420,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4170 u84 84),(R (R Z7154 u99 99) u108 108),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5103 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u120 120),Z5685,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3202 126),(R Z6588 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4356 u117 117),Z7507,(R u107 Z532 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5208 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z5990 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,Z6739,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z749 71),Z4704,(R Z7678 u108 108),(R u71 Z749 71)⟩,⟨(R Z1706 u99 99),(R (R Z5359 u90 90) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2652,Z6164,Z2652,Z2652⟩,⟨Z3690,(R Z6849 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R Z7049 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z5031,Z1041,Z1041⟩,⟨Z1951,(R Z5530 u93 93),Z1951,Z1951⟩,⟨(R u121 Z2955 121),(R Z6456 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,Z4216,(R Z7217 u28 28),Z334⟩,⟨(R u56 Z1202 56),(R Z5125 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2136,(R Z5768 u114 114),Z2136,Z2136⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6634 u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4405 u93 93) u117 117),(R Z7530 u28 28),Z605⟩,⟨(R u126 Z1546 126),(R Z5252 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2432 107),Z6024,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,(R Z6760 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R Z4919 u84 84),(R Z7727 u108 108),(R u1 Z823 1)⟩,⟨(R Z1761 u114 114),(R Z5395 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2677 56),Z6216,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3758,Z6869,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z6896,(R u1 Z16 1)⟩,⟨Z882,(R (R Z4948 u90 90) u117 117),(R (R Z7759 u28 28) u108 108),Z882⟩,⟨Z1828,(R Z5429 u93 93),Z1828,Z1828⟩,⟨(R (R Z2743 u54 54) u61 61),Z6292,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4104,Z7095,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R Z5067 u84 84) u114 114),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6514,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4275 u90 90),(R Z7283 u108 108),(R u1 Z404 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5153 u84 84) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2254,(R Z5864 u117 117),Z2254,Z2254⟩,⟨Z3341,Z6682,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4562,(R (R Z7593 u28 28) u108 108),Z657⟩,⟨Z1606,(R Z5317 u90 90),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6084,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z6807,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z6925 u99 99),(R u65 Z32 65)⟩,⟨Z941,(R Z4972 u93 93),Z7810,Z941⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5467 u114 114),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6392,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z292,(R Z4140 u84 84),(R Z7128 u28 28),Z292⟩,⟨(R u7 Z1132 7),(R (R Z5088 u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2042 56),Z5633,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3118 u108 108),(R (R Z6554 u28 28) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u12 Z456 12),Z4330,Z7490,(R u12 Z456 12)⟩,⟨Z1373,(R (R Z5188 u84 84) u117 117),Z1373,Z1373⟩,⟨(R (R Z2319 u46 46) u61 61),Z5960,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,Z6723,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4660 u117 117),Z7630,(R u16 (R u7 Z713 7) 16)⟩,⟨Z1659,(R Z5341 u90 90),Z1659,Z1659⟩,⟨Z2626,(R Z6132 u28 28),Z2626,Z2626⟩,⟨Z3647,(R Z6835 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7011,(R u65 Z64 65)⟩,⟨Z977,Z5000,Z977,Z977⟩,⟨Z1919,(R Z5510 u93 93),Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z6428,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4176 u84 84) u117 117),Z7165,(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5109 u84 84) u93 93) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),(R Z5698 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3206 126),Z6600,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4371 u93 93),(R Z7515 u99 99),(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5222 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),Z5998,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z6744 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R (R Z4905 u84 84) u90 90),(R (R Z7693 u28 28) u108 108),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1724,(R (R Z5367 u90 90) u114 114),Z1724,Z1724⟩,⟨(R Z2662 u99 99),Z6180,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3708,(R Z6856 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4060 u90 90),(R Z7058 u28 28),Z141⟩,⟨Z1049,Z5037,Z1049,Z1049⟩,⟨Z1955,(R (R Z5538 u93 93) u117 117),Z1955,Z1955⟩,⟨(R u121 Z2959 121),Z6472,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4228,(R Z7241 u99 99),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R Z5131 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2161 u46 46),(R (R Z5775 u114 114) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6644 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z615,(R Z4414 u93 93),Z7559,Z615⟩,⟨(R u63 Z1560 63),Z5269,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2451 u127 127),Z6032,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3547,(R Z6769 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),Z4925,(R (R Z7734 u28 28) u99 99),(R u65 Z843 65)⟩,⟨Z1771,(R Z5401 u90 90),Z1771,Z1771⟩,⟨Z2681,Z6228,Z2681,Z2681⟩,⟨Z3762,Z6877,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z6900,(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4956,(R (R Z7765 u28 28) u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,Z5436,Z1833,Z1833⟩,⟨Z2825,Z6358,Z2825,Z2825⟩⟩,⟨⟨Z247,Z4116,Z7099,Z247⟩,⟨Z1115,(R (R Z5073 u84 84) u90 90),Z1115,Z1115⟩,⟨(R u7 Z1996 7),Z5601,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6524,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4286 u90 90),Z7309,(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5167 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u12 Z2258 12),Z5898,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3357,(R Z6698 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z684,(R Z4576 u117 117),Z7607,Z684⟩,⟨Z1634,(R Z5322 u90 90),Z1634,Z1634⟩,⟨(R u121 Z2548 121),Z6100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z6812,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z6931,(R u1 Z36 1)⟩,⟨Z956,Z4979,(R (R Z7823 u99 99) u108 108),Z956⟩,⟨Z1871,Z5483,Z1871,Z1871⟩,⟨(R u56 Z2884 56),Z6402,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z296,(R Z4149 u84 84),(R Z7134 u28 28),Z296⟩,⟨(R u7 Z1141 7),(R Z5092 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R Z5643 u117 117),Z2061,Z2061⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6564 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4344,(R Z7497 u108 108),(R (R Z487 u76 76) u90 90)⟩,⟨Z1381,(R Z5196 u90 90),Z1381,Z1381⟩,⟨Z2334,Z5974,Z2334,Z2334⟩,⟨Z3428,(R Z6727 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R Z4675 u114 114),Z7635,(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R (R Z5346 u90 90) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2633,(R Z6142 u99 99),Z2633,Z2633⟩,⟨Z3654,(R Z6840 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7031 u108 108),(R u65 Z68 65)⟩,⟨Z986,Z5010,Z986,Z986⟩,⟨(R Z1923 u117 117),(R (R Z5515 u93 93) u114 114),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6436 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4190 u90 90),Z7176,(R u71 Z326 71)⟩,⟨Z1177,(R Z5115 u84 84),Z1177,Z1177⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3210 126),Z6612,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R Z4383 u93 93),Z7520,(R u16 (R u12 Z553 12) 16)⟩,⟨Z1461,(R (R Z5231 u93 93) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6006,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3509,Z6751,Z3509,Z3509⟩⟩,⟨⟨(R u16 Z774 16),(R Z4909 u84 84),Z7702,(R u16 Z774 16)⟩,⟨Z1735,(R Z5374 u90 90),Z1735,Z1735⟩,⟨Z2666,Z6192,Z2666,Z2666⟩,⟨Z3725,Z6861,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z164,(R Z4067 u93 93),Z7063,Z164⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5043 u114 114) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1963,(R (R Z5547 u93 93) u117 117),Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z6486,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4246,(R Z7252 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5136 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2185 u108 108),Z5821,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3320,(R Z6652 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z623,Z4443,Z7564,Z623⟩,⟨(R u63 Z1568 63),Z5275,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u16 Z2472 16),Z6050,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3564,Z6793,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),(R Z4931 u114 114),(R Z7739 u28 28),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),(R (R Z5408 u90 90) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2685 56),Z6245,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3778,Z6883,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,Z6889,(R u1 Z5 1)⟩,⟨Z864,(R Z4939 u90 90),(R Z7746 u28 28),Z864⟩,⟨Z1821,(R Z5420 u93 93),Z1821,Z1821⟩,⟨(R (R Z2716 u84 84) u114 114),Z6264,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4083,(R Z7085 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1082,(R Z5058 u84 84),Z1082,Z1082⟩,⟨Z1975,(R (R Z5562 u93 93) u117 117),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4261 u90 90),Z7266,(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R Z5143 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R Z5839 u114 114) u117 117),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3326,Z6664,Z3326,Z3326⟩⟩,⟨⟨Z647,Z4462,(R Z7584 u108 108),Z647⟩,⟨Z1585,(R Z5292 u114 114),Z1585,Z1585⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6062 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3572,(R Z6799 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3832,(R Z6913 u108 108),(R u65 Z25 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4962 u117 117),(R Z7798 u99 99),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1838,(R Z5448 u114 114),Z1838,Z1838⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6370,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z269,(R (R Z4126 u84 84) u90 90),Z7107,Z269⟩,⟨Z1123,(R (R Z5078 u84 84) u90 90),Z1123,Z1123⟩,⟨(R u71 Z2018 71),Z5615,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z6536 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),(R Z4294 u90 90),(R Z7349 u108 108),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),(R (R Z5174 u84 84) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2263 u43 43),Z5930,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3376,Z6713,Z3376,Z3376⟩⟩,⟨⟨(R Z701 u80 80),(R Z4633 u117 117),Z7621,(R Z701 u80 80)⟩,⟨Z1650,(R (R Z5330 u90 90) u93 93),Z1650,Z1650⟩,⟨Z2584,Z6116,Z2584,Z2584⟩,⟨Z3619,Z6817,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R Z6961 u28 28),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z4986,Z7835,(R Z967 u84 84)⟩,⟨Z1893,(R Z5490 u117 117),Z1893,Z1893⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6412 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4166 u84 84) u114 114),Z7147,(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2078,(R Z5666 u114 114),Z2078,Z2078⟩,⟨(R u126 Z3199 126),Z6582,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4353 u117 117),(R Z7502 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1391,(R Z5203 u90 90),Z1391,Z1391⟩,⟨Z2346,Z5984,Z2346,Z2346⟩,⟨Z3456,Z6736,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R Z4695 u117 117),(R Z7650 u28 28),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5353 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,(R Z6156 u108 108),Z2644,Z2644⟩,⟨Z3671,(R Z6845 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4051 u84 84),Z7042,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z5019,Z1032,Z1032⟩,⟨Z1937,(R Z5524 u93 93),Z1937,Z1937⟩,⟨(R u121 Z2952 121),Z6448,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4208,(R Z7211 u108 108),(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),(R (R Z5121 u84 84) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5739 u114 114) u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6626,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z4396 u93 93),(R (R Z7527 u28 28) u108 108),(R u16 (R u12 Z564 12) 16)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5243 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2423 u43 43),(R Z6016 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,(R Z6757 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z811,(R (R Z4915 u84 84) u114 114),(R Z7715 u99 99),Z811⟩,⟨Z1756,(R Z5380 u90 90),Z1756,Z1756⟩,⟨(R u56 Z2672 56),(R Z6208 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3739,(R Z6866 u99 99),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,Z6893,(R u1 Z13 1)⟩,⟨Z877,(R Z4945 u90 90),(R (R Z7753 u28 28) u99 99),Z877⟩,⟨Z1825,(R (R Z5425 u93 93) u114 114),Z1825,Z1825⟩,⟨Z2738,(R Z6280 u108 108),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,Z7090,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5063 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5570 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6506 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z387,(R Z4268 u90 90),(R (R Z7274 u99 99) u108 108),Z387⟩,⟨(R u57 Z1254 57),(R Z5150 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R Z5853 u114 114) u117 117),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3335,(R Z6674 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z652,(R Z4539 u117 117),(R (R Z7590 u28 28) u99 99),Z652⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5301 u114 114),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6076 u99 99),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3589,Z6804,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R Z6922 u28 28),(R u65 Z29 65)⟩,⟨Z932,(R Z4968 u93 93),(R Z7802 u99 99),Z932⟩,⟨Z1860,Z5459,Z1860,Z1860⟩,⟨(R u63 Z2839 63),Z6382,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z288,(R (R Z4136 u84 84) u93 93),Z7120,Z288⟩,⟨Z1127,(R (R Z5083 u84 84) u90 90),Z1127,Z1127⟩,⟨Z2030,(R Z5628 u117 117),Z2030,Z2030⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6548 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z446,(R Z4307 u90 90),(R (R Z7379 u99 99) u108 108),Z446⟩,⟨(R Z1366 u28 28),(R (R Z5181 u84 84) u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2313,Z5954,Z2313,Z2313⟩,⟨Z3384,Z6718,Z3384,Z3384⟩⟩,⟨⟨Z705,Z4644,(R Z7627 u108 108),Z705⟩,⟨(R Z1656 u80 80),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2619,Z6126,Z2619,Z2619⟩,⟨Z3642,(R Z6829 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R Z6982 u28 28),(R u1 Z45 1)⟩,⟨Z973,Z4994,Z7848,Z973⟩,⟨Z1898,(R Z5497 u114 114),Z1898,Z1898⟩,⟨(R u57 Z2936 57),(R Z6422 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4171 u84 84),(R Z7159 u108 108),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5105 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u120 120),(R Z5687 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3203 126),Z6592,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4362,(R Z7512 u28 28),(R u107 Z535 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5216 u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z5992 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z6740,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z751 71),(R Z4715 u117 117),(R Z7688 u28 28),(R u71 Z751 71)⟩,⟨Z1712,(R Z5361 u90 90),Z1712,Z1712⟩,⟨Z2657,Z6168,Z2657,Z2657⟩,⟨Z3691,Z6850,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,Z7050,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5032 u117 117),Z1044,Z1044⟩,⟨Z1952,(R Z5535 u93 93),Z1952,Z1952⟩,⟨(R u121 Z2956 121),Z6460,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4221,(R Z7223 u108 108),(R u7 Z335 7)⟩,⟨Z1203,(R Z5127 u84 84),Z1203,Z1203⟩,⟨Z2138,Z5769,Z2138,Z2138⟩,⟨(R u126 Z3302 126),(R Z6636 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z606,(R (R Z4406 u93 93) u117 117),(R Z7535 u108 108),Z606⟩,⟨Z1553,Z5256,Z1553,Z1553⟩,⟨(R u107 Z2434 107),Z6026,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3534,Z6761,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z828 1),(R Z4921 u90 90),(R Z7728 u108 108),(R u1 Z828 1)⟩,⟨(R Z1762 u114 114),(R (R Z5397 u90 90) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2678 56),(R Z6220 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3759,(R Z6870 u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R Z6897 u108 108),(R u1 Z17 1)⟩,⟨Z884,(R Z4950 u90 90),(R Z7761 u28 28),Z884⟩,⟨Z1829,Z5431,Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),Z6350,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4105 u117 117),Z7096,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5068 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5590,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6516,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4276 u90 90),Z7285,(R u1 Z405 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5155 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u12 Z2255 12),Z5874,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3351,Z6686,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z663 16),(R Z4568 u114 114),(R Z7594 u28 28),(R u16 Z663 16)⟩,⟨(R u16 Z1614 16),(R Z5319 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2515 57),Z6092,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3595,(R Z6808 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z6926,(R u65 Z33 65)⟩,⟨Z942,(R (R Z4973 u93 93) u114 114),(R Z7812 u108 108),Z942⟩,⟨(R Z1867 u99 99),(R Z5469 u117 117),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6394,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z293,(R Z4142 u84 84),(R (R Z7130 u28 28) u99 99),Z293⟩,⟨(R u7 Z1135 7),(R Z5089 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2044 56),Z5636,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3119,(R (R Z6556 u28 28) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z459,Z4332,(R Z7491 u28 28),Z459⟩,⟨Z1374,(R Z5193 u90 90),Z1374,Z1374⟩,⟨(R (R Z2320 u46 46) u61 61),Z5962,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,(R Z6724 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4666,Z7632,(R u16 (R u7 Z714 7) 16)⟩,⟨(R u1 Z1663 1),(R Z5342 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z6136,Z2629,Z2629⟩,⟨Z3649,Z6837,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R Z7012 u108 108),(R u65 Z65 65)⟩,⟨Z980,Z5005,Z980,Z980⟩,⟨(R Z1920 u117 117),(R Z5511 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),Z6430,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4181 u84 84),(R Z7167 u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5110 u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z5700,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3207 126),(R Z6602 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4372 u93 93),Z7516,(R u12 Z548 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5223 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6000,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z6745,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z4906 u84 84),(R Z7694 u28 28),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1726,(R Z5368 u90 90),Z1726,Z1726⟩,⟨(R Z2663 u99 99),Z6182,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3710,Z6857,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z157,Z4064,Z7059,Z157⟩,⟨(R Z1070 u93 93),(R Z5038 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1957,(R Z5540 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z6476,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4230 u114 114),Z7243,(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5132 u84 84) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2162 u46 46),(R Z5777 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3317,(R Z6646 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4416 u93 93),(R Z7561 u108 108),Z618⟩,⟨(R u63 Z1562 63),Z5270,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2454,Z6036,Z2454,Z2454⟩,⟨Z3548,(R Z6772 u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),Z4927,(R Z7736 u28 28),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),(R (R Z5403 u90 90) u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2682,Z6232,Z2682,Z2682⟩,⟨Z3763,(R Z6879 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z6906,(R u65 Z21 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4958,(R Z7766 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1834,(R Z5437 u114 114),Z1834,Z1834⟩,⟨(R u56 Z2826 56),Z6360,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z261,(R Z4121 u84 84),(R Z7100 u99 99),Z261⟩,⟨Z1116,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R Z5602 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6526,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4288 u90 90),(R Z7316 u108 108),(R u65 Z422 65)⟩,⟨Z1341,(R (R Z5168 u84 84) u117 117),Z1341,Z1341⟩,⟨Z2259,Z5906,Z2259,Z2259⟩,⟨Z3359,(R Z6700 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z695,Z4582,(R Z7608 u108 108),Z695⟩,⟨Z1637,(R (R Z5323 u90 90) u117 117),Z1637,Z1637⟩,⟨(R (R Z2556 u114 114) u117 117),Z6102,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3614,Z6813,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,Z6948,(R u1 Z37 1)⟩,⟨Z958,Z4981,(R Z7824 u99 99),Z958⟩,⟨Z1876,(R Z5484 u117 117),Z1876,Z1876⟩,⟨(R u56 Z2885 56),Z6404,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z297,(R Z4150 u84 84),(R Z7135 u28 28),Z297⟩,⟨(R u7 Z1143 7),(R Z5094 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R Z5648 u117 117),Z2067,Z2067⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6568 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4346 u114 114),Z7498,(R Z488 u76 76)⟩,⟨Z1384,(R Z5198 u90 90),Z1384,Z1384⟩,⟨Z2336,Z5976,Z2336,Z2336⟩,⟨Z3441,Z6731,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R Z4676 u114 114),Z7638,(R u7 Z722 7)⟩,⟨(R u1 Z1677 1),(R Z5347 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2634,(R Z6144 u99 99),Z2634,Z2634⟩,⟨Z3658,(R (R Z6841 u28 28) u99 99),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z7037,(R u65 Z69 65)⟩,⟨Z989,Z5013,Z989,Z989⟩,⟨Z1924,(R Z5516 u93 93),Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),Z6440,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4191 u90 90),(R Z7178 u28 28),(R u71 Z327 71)⟩,⟨Z1182,(R Z5116 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z5725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3228 63),(R Z6614 u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4390 u93 93),Z7521,(R u12 Z555 12)⟩,⟨Z1464,(R Z5233 u93 93),Z1464,Z1464⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨Z3512,Z6753,Z3512,Z3512⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z4910 u84 84),Z7707,(R u16 (R u12 Z775 12) 16)⟩,⟨Z1740,(R Z5375 u90 90),Z1740,Z1740⟩,⟨(R u56 Z2667 56),(R Z6194 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3733,Z6862,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4068 u93 93),(R Z7064 u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5045 u114 114),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1966,(R Z5549 u93 93),Z1966,Z1966⟩,⟨(R u121 Z2964 121),Z6488,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4248,(R (R Z7253 u28 28) u108 108),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5138 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2186 u108 108),(R (R Z5824 u114 114) u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,Z6654,Z3321,Z3321⟩⟩,⟨⟨Z625,(R Z4446 u114 114),Z7566,Z625⟩,⟨(R u63 Z1569 63),Z5285,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6052,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3566,Z6794,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z853 65),(R Z4933 u117 117),(R Z7740 u28 28),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),(R Z5410 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2700,Z6248,Z2700,Z2700⟩,⟨Z3780,Z6884,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,Z6890,(R u1 Z6 1)⟩,⟨Z866,(R Z4940 u90 90),(R (R Z7749 u28 28) u99 99),Z866⟩,⟨Z1822,(R Z5421 u93 93),Z1822,Z1822⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6268 u99 99),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4084,Z7086,(R (R Z193 u76 76) u84 84)⟩,⟨Z1088,(R (R Z5059 u84 84) u93 93),Z1088,Z1088⟩,⟨Z1976,(R Z5564 u93 93),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6500,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4263 u90 90),Z7267,(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z5841 u114 114),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3328,Z6666,Z3328,Z3328⟩⟩,⟨⟨(R Z649 u93 93),(R Z4490 u114 114),Z7586,(R Z649 u93 93)⟩,⟨(R Z1600 u93 93),Z5296,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6068,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3574,Z6801,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,Z6918,(R u65 Z26 65)⟩,⟨Z917,Z4964,(R (R Z7799 u99 99) u108 108),Z917⟩,⟨Z1844,Z5452,Z1844,Z1844⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6374 u99 99),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z270,(R (R Z4127 u84 84) u90 90),(R Z7108 u28 28),Z270⟩,⟨Z1124,(R (R Z5080 u84 84) u90 90),Z1124,Z1124⟩,⟨(R u71 Z2019 71),Z5625,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3092 u64 64),(R Z6538 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4296 u90 90),(R Z7356 u28 28),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5176 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5934,Z2295,Z2295⟩,⟨Z3378,Z6714,Z3378,Z3378⟩⟩,⟨⟨(R Z702 u80 80),(R Z4635 u117 117),Z7622,(R Z702 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z5333 u90 90) u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2585 u54 54),Z6118,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3620,Z6820,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z6967 u108 108),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R Z4987 u117 117),Z7842,(R Z968 u84 84)⟩,⟨Z1894,Z5492,Z1894,Z1894⟩,⟨(R (R u56 Z2903 56) u64 64),Z6416,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4167 u84 84) u114 114),(R Z7148 u108 108),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5100 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u120 120),Z5670,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3200 126),Z6584,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z493,(R Z4354 u117 117),Z7503,Z493⟩,⟨Z1393,(R (R Z5204 u90 90) u117 117),Z1393,Z1393⟩,⟨Z2347,Z5986,Z2347,Z2347⟩,⟨Z3469,Z6737,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4696 u117 117),Z7659,(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5356 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6160,Z2646,Z2646⟩,⟨Z3675,(R Z6846 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4052 u84 84),(R Z7043 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,Z5029,Z1034,Z1034⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5526 u93 93) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6450,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4212,Z7213,(R u71 Z332 71)⟩,⟨(R u56 Z1200 56),(R Z5122 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2126 121),(R Z5741 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6628,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4400 u93 93) u114 114),(R Z7528 u28 28),Z599⟩,⟨(R u126 Z1541 126),Z5245,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),Z6020,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3524,Z6758,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R Z4916 u84 84),(R Z7723 u108 108),(R u1 Z814 1)⟩,⟨(R Z1759 u114 114),(R (R Z5391 u90 90) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2673 56),Z6212,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3754,(R Z6867 u99 99),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R Z6894 u99 99),(R u1 Z14 1)⟩,⟨Z878,(R (R Z4946 u90 90) u114 114),(R Z7756 u28 28),Z878⟩,⟨Z1826,(R Z5426 u93 93),Z1826,Z1826⟩,⟨(R (R Z2740 u54 54) u61 61),Z6284,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4098 u114 114),(R Z7091 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5065 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z6508 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4271 u90 90),(R Z7275 u99 99),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5151 u84 84) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5855 u114 114),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3337,(R Z6676 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z653 16),Z4548,(R Z7591 u28 28),(R u16 Z653 16)⟩,⟨(R Z1604 u127 127),(R (R Z5313 u90 90) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,Z6080,Z2507,Z2507⟩,⟨Z3591,Z6805,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z6923,(R u65 Z30 65)⟩,⟨Z938,(R Z4969 u93 93),(R Z7804 u108 108),Z938⟩,⟨Z1863,(R Z5460 u117 117),Z1863,Z1863⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6384,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R Z4138 u84 84),Z7123,Z289⟩,⟨Z1128,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1128,Z1128⟩,⟨(R u56 Z2036 56),Z5630,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3106,(R Z6550 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z452 12),(R Z4308 u90 90),(R Z7384 u108 108),(R u12 Z452 12)⟩,⟨Z1370,(R (R Z5183 u84 84) u117 117),Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),Z5956,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,Z6719,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4650 u114 114),(R Z7628 u108 108),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1657 u80 80),(R (R Z5338 u90 90) u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2620,Z6128,Z2620,Z2620⟩,⟨Z3644,Z6830,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,Z6983,(R u65 Z62 65)⟩,⟨Z974,Z4995,(R Z7851 u108 108),Z974⟩,⟨Z1902,(R Z5499 u117 117),Z1902,Z1902⟩,⟨(R u57 Z2937 57),(R Z6424 u99 99),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4172 u84 84),(R Z7163 u108 108),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z5107 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z5691,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z6594,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4364,Z7513,(R u107 Z538 107)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5218 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2384 126),Z5994,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,(R Z6741 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z754 u80 80),(R Z4716 u117 117),(R Z7689 u28 28),(R Z754 u80 80)⟩,⟨Z1718,(R Z5363 u90 90),Z1718,Z1718⟩,⟨(R Z2660 u99 99),Z6172,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3696,(R Z6852 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4058 u90 90),Z7054,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5034,Z1046,Z1046⟩,⟨Z1953,(R (R Z5536 u93 93) u114 114),Z1953,Z1953⟩,⟨(R u121 Z2957 121),Z6464,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4224,Z7226,(R u16 (R u7 Z336 7) 16)⟩,⟨Z1210,(R Z5128 u84 84),Z1210,Z1210⟩,⟨(R Z2157 u46 46),Z5772,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3303 126),(R (R Z6638 u99 99) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z609,(R (R Z4407 u93 93) u117 117),Z7541,Z609⟩,⟨Z1554,(R Z5262 u114 114),Z1554,Z1554⟩,⟨(R u107 Z2438 107),Z6028,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,Z6762,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z830 1),(R Z4923 u93 93),(R Z7729 u108 108),(R u1 Z830 1)⟩,⟨(R Z1763 u114 114),(R Z5398 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2679 56),Z6224,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3760,(R Z6874 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,Z6898,(R u1 Z18 1)⟩,⟨Z885,(R Z4952 u93 93),(R (R Z7763 u28 28) u108 108),Z885⟩,⟨Z1830,Z5433,Z1830,Z1830⟩,⟨(R u126 Z2818 126),Z6352,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4107 u117 117),(R Z7097 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R (R Z5069 u84 84) u117 117),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5592 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z6518 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4282 u90 90),(R Z7287 u108 108),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5165 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2256,Z5878,Z2256,Z2256⟩,⟨Z3352,Z6688,Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4570,(R Z7595 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5320 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6094,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z6809,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z6927,(R u65 Z34 65)⟩,⟨Z943,(R (R Z4975 u93 93) u117 117),(R Z7821 u99 99),Z943⟩,⟨(R (R Z1868 u99 99) u108 108),Z5471,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6398,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z294,(R Z4145 u84 84),(R Z7132 u28 28),Z294⟩,⟨(R u7 Z1137 7),(R Z5090 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2047 56),(R Z5638 u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3120 u108 108),(R Z6560 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z473,Z4340,(R Z7494 u99 99),Z473⟩,⟨Z1375,(R (R Z5194 u90 90) u93 93),Z1375,Z1375⟩,⟨Z2323,Z5964,Z2323,Z2323⟩,⟨Z3425,Z6725,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z4668,(R Z7633 u28 28),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R Z5344 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2631,Z6138,Z2631,Z2631⟩,⟨Z3651,Z6838,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7027 u108 108),(R u65 Z66 65)⟩,⟨Z982,(R Z5006 u114 114),Z982,Z982⟩,⟨(R Z1921 u117 117),(R Z5513 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2945 57),Z6432,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4182 u84 84),(R Z7168 u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),Z5710,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3208 126),(R Z6604 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4375 u93 93),Z7517,(R u12 Z550 12)⟩,⟨Z1458,(R Z5227 u93 93),Z1458,Z1458⟩,⟨(R u126 Z2391 126),(R Z6002 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6748,Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R Z4907 u84 84) u93 93),(R Z7695 u28 28),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1729,(R (R Z5369 u90 90) u117 117),Z1729,Z1729⟩,⟨(R Z2664 u99 99),Z6184,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3713,Z6858,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4065 u93 93),Z7060,(R u12 Z158 12)⟩,⟨(R Z1072 u117 117),Z5040,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1961,(R Z5544 u93 93),Z1961,Z1961⟩,⟨(R u121 Z2961 121),(R Z6480 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4232 u114 114),(R Z7244 u108 108),(R u7 Z340 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5133 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2180,(R Z5817 u114 114),Z2180,Z2180⟩,⟨Z3318,(R Z6648 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z620,Z4422,(R Z7562 u108 108),Z620⟩,⟨(R u63 Z1563 63),(R Z5271 u114 114),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u16 Z2461 16),Z6040,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3550,Z6773,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),Z4929,(R (R Z7737 u28 28) u108 108),(R u65 Z847 65)⟩,⟨Z1788,(R (R (R Z5404 u90 90) u114 114) u117 117),Z1788,Z1788⟩,⟨(R u56 Z2683 56),Z6240,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3775,(R Z6880 u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,Z6909,(R u65 Z22 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4959,(R Z7767 u28 28),(R (R Z913 u84 84) u114 114)⟩,⟨Z1835,(R Z5439 u117 117),Z1835,Z1835⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6362 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z264,(R Z4122 u84 84),Z7102,Z264⟩,⟨Z1118,(R (R Z5075 u84 84) u90 90),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z5609,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6528,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4290 u90 90) u114 114),(R Z7322 u28 28),(R u65 Z424 65)⟩,⟨Z1352,(R Z5170 u84 84),Z1352,Z1352⟩,⟨(R u12 Z2260 12),Z5910,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3372,Z6708,Z3372,Z3372⟩⟩,⟨⟨Z696,Z4584,(R Z7612 u99 99),Z696⟩,⟨Z1639,(R Z5325 u90 90),Z1639,Z1639⟩,⟨Z2576,Z6104,Z2576,Z2576⟩,⟨Z3615,(R Z6814 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z6949 u28 28),(R u1 Z38 1)⟩,⟨Z961,Z4983,(R Z7825 u99 99),Z961⟩,⟨Z1879,Z5486,Z1879,Z1879⟩,⟨(R u56 Z2888 56),Z6406,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z298,(R Z4151 u84 84),(R Z7136 u28 28),Z298⟩,⟨(R u7 Z1145 7),(R Z5095 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z5653,Z2071,Z2071⟩,⟨(R u126 Z3195 126),Z6572,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4348 u114 114),Z7499,(R (R Z489 u76 76) u90 90)⟩,⟨Z1387,(R Z5200 u90 90),Z1387,Z1387⟩,⟨Z2342,Z5978,Z2342,Z2342⟩,⟨Z3443,Z6732,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4679 u114 114) u117 117),(R Z7646 u28 28),(R u7 Z723 7)⟩,⟨(R u1 Z1678 1),(R (R Z5348 u90 90) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2635,Z6148,Z2635,Z2635⟩,⟨Z3663,(R Z6842 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3907,Z7039,(R u65 Z70 65)⟩,⟨(R Z994 u28 28),Z5014,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1925,(R (R Z5517 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z6442,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4192 u90 90),(R Z7184 u108 108),(R u71 Z328 71)⟩,⟨(R u56 Z1189 56),(R Z5117 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 Z2119 121),(R Z5726 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3229 63),(R Z6616 u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4391 u93 93),(R Z7522 u28 28),(R u16 (R u12 Z557 12) 16)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5239,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),Z6010,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3515,(R Z6754 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z4911 u84 84),(R Z7708 u108 108),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1743,(R (R Z5376 u90 90) u114 114),Z1743,Z1743⟩,⟨Z2668,(R Z6196 u28 28),Z2668,Z2668⟩,⟨Z3735,(R Z6863 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4069,Z7082,(R Z189 u76 76)⟩,⟨Z1076,(R Z5047 u117 117),Z1076,Z1076⟩,⟨Z1969,(R Z5559 u93 93),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6492,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4254 u90 90),(R Z7255 u28 28),(R u7 Z344 7)⟩,⟨Z1235,(R Z5140 u84 84),Z1235,Z1235⟩,⟨Z2187,(R Z5826 u114 114),Z2187,Z2187⟩,⟨Z3322,Z6656,Z3322,Z3322⟩⟩,⟨⟨Z629,(R Z4448 u114 114),(R Z7568 u28 28),Z629⟩,⟨(R u63 Z1571 63),(R Z5286 u114 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2482,Z6056,Z2482,Z2482⟩,⟨Z3568,Z6795,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z854 65),Z4935,(R (R Z7741 u28 28) u99 99),(R u65 Z854 65)⟩,⟨Z1818,(R (R Z5413 u90 90) u117 117),Z1818,Z1818⟩,⟨(R (R Z2713 u114 114) u120 120),Z6252,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3782,Z6885,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R Z6891 u28 28),(R u1 Z7 1)⟩,⟨Z873,(R Z4942 u90 90),(R (R (R Z7750 u28 28) u99 99) u108 108),Z873⟩,⟨Z1823,(R Z5423 u93 93),Z1823,Z1823⟩,⟨Z2731,Z6272,Z2731,Z2731⟩⟩,⟨⟨Z194,Z4091,Z7087,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5060 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,(R (R Z5566 u93 93) u114 114),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6502,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4264 u90 90),(R Z7268 u108 108),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5146 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5843 u117 117),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3331,Z6670,Z3331,Z3331⟩⟩,⟨⟨(R Z650 u93 93),Z4508,(R Z7588 u28 28),(R Z650 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5298 u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2504 u80 80),Z6072,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3575,(R Z6802 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,Z6919,(R u65 Z27 65)⟩,⟨Z922,(R Z4966 u93 93),(R Z7800 u99 99),Z922⟩,⟨Z1856,Z5457,Z1856,Z1856⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6376 u99 99),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z284,(R (R Z4128 u84 84) u90 90),(R Z7114 u108 108),Z284⟩,⟨Z1125,(R (R Z5081 u84 84) u90 90),Z1125,Z1125⟩,⟨(R u71 Z2023 71),(R Z5626 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6542 u28 28) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4299 u90 90) u117 117),(R Z7357 u28 28),Z440⟩,⟨(R Z1364 u28 28),(R (R Z5178 u84 84) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,Z5942,Z2306,Z2306⟩,⟨Z3380,Z6715,Z3380,Z3380⟩⟩,⟨⟨Z703,(R Z4636 u117 117),(R Z7623 u108 108),Z703⟩,⟨Z1654,(R (R (R Z5334 u90 90) u93 93) u114 114),Z1654,Z1654⟩,⟨(R Z2586 u54 54),Z6120,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3632,(R Z6822 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R Z6972 u28 28),(R u1 Z43 1)⟩,⟨Z969,Z4989,(R Z7843 u108 108),Z969⟩,⟨Z1895,(R Z5494 u114 114),Z1895,Z1895⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6418,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4168 u84 84) u114 114),(R Z7153 u99 99),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5102 u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),(R Z5681 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3201 126),(R Z6586 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4355 u117 117),Z7504,(R Z519 u43 43)⟩,⟨Z1427,(R Z5206 u90 90),Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z5988,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R Z6738 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),Z4702,(R Z7663 u108 108),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z5357 u90 90) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2648,Z6162,Z2648,Z2648⟩,⟨Z3689,(R Z6847 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4054,(R Z7046 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5030 u114 114),Z1038,Z1038⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5527 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6452,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4215,Z7216,(R u71 Z333 71)⟩,⟨(R u56 Z1201 56),(R (R Z5123 u84 84) u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 Z2128 121),(R Z5762 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6632 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z602,(R Z4404 u93 93),(R Z7529 u28 28),Z602⟩,⟨(R u126 Z1542 126),Z5248,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z6022,Z2429,Z2429⟩,⟨Z3530,Z6759,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4917 u84 84) u117 117),Z7725,(R u1 Z817 1)⟩,⟨Z1760,(R (R Z5393 u90 90) u117 117),Z1760,Z1760⟩,⟨Z2675,Z6214,Z2675,Z2675⟩,⟨Z3756,(R Z6868 u99 99),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z6895,(R u1 Z15 1)⟩,⟨Z879,(R Z4947 u90 90),(R Z7757 u28 28),Z879⟩,⟨Z1827,(R (R Z5427 u93 93) u117 117),Z1827,Z1827⟩,⟨(R (R Z2741 u54 54) u61 61),Z6288,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4100 u114 114),Z7092,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5066 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R Z5575 u93 93) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6512,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u90 90),Z7278,(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5152 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,(R (R Z5858 u114 114) u117 117),Z2253,Z2253⟩,⟨Z3339,Z6680,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z654 16),Z4558,(R Z7592 u28 28),(R u16 Z654 16)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5314 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6082,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z6806,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,Z6924,(R u65 Z31 65)⟩,⟨Z940,(R Z4971 u93 93),(R Z7808 u108 108),Z940⟩,⟨(R (R Z1865 u99 99) u108 108),Z5466,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6386 u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z291,(R Z4139 u84 84),(R Z7124 u108 108),Z291⟩,⟨Z1129,(R (R Z5086 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2041,(R Z5632 u114 114),Z2041,Z2041⟩,⟨Z3115,(R Z6552 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z453 12),(R Z4316 u93 93),(R Z7388 u108 108),(R u12 Z453 12)⟩,⟨Z1372,(R Z5185 u84 84),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),Z5958,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,Z6722,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4659 u117 117),(R Z7629 u108 108),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1658 u80 80),(R Z5340 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2623,(R Z6130 u28 28),Z2623,Z2623⟩,⟨Z3645,(R Z6832 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R (R Z6997 u28 28) u108 108),(R u65 Z63 65)⟩,⟨Z976,(R Z4996 u114 114),Z976,Z976⟩,⟨(R Z1918 u117 117),(R Z5509 u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z2939 57),Z6426,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4174 u84 84) u117 117),Z7164,(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R Z5108 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z5696 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z6596,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4369 u93 93),Z7514,(R Z540 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5220,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z5996,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6743,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z4904 u84 84),(R (R Z7690 u28 28) u99 99),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1723,(R Z5366 u90 90),Z1723,Z1723⟩,⟨Z2661,Z6178,Z2661,Z2661⟩,⟨Z3707,Z6855,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4059 u90 90),Z7055,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z5036 u114 114),Z1047,Z1047⟩,⟨Z1954,(R Z5537 u93 93),Z1954,Z1954⟩,⟨(R u121 Z2958 121),(R Z6468 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4227,Z7240,(R u7 Z337 7)⟩,⟨Z1222,(R Z5130 u84 84),Z1222,Z1222⟩,⟨(R Z2159 u46 46),(R Z5774 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3306 126),(R (R Z6640 u99 99) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z612,(R (R Z4408 u93 93) u117 117),(R Z7557 u108 108),Z612⟩,⟨(R u63 Z1557 63),Z5266,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 Z2440 107),Z6030,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3546,Z6765,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),Z4924,Z7732,(R u65 Z840 65)⟩,⟨(R Z1764 u114 114),(R (R Z5399 u90 90) u117 117),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2680,Z6226,Z2680,Z2680⟩,⟨Z3761,Z6876,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z6899,(R u65 Z19 65)⟩,⟨Z887,Z4955,(R (R Z7764 u28 28) u108 108),Z887⟩,⟨Z1831,Z5435,Z1831,Z1831⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6356,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,Z7098,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5071 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z5596,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R Z6520 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4284 u90 90),(R Z7288 u108 108),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R (R Z5166 u84 84) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u12 Z2257 12),Z5890,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3353,(R Z6694 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4575 u117 117),(R Z7596 u28 28),Z683⟩,⟨Z1633,(R (R Z5321 u90 90) u114 114),Z1633,Z1633⟩,⟨(R u121 Z2547 121),Z6098,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z6811 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z3862,(R Z6928 u108 108),Z35⟩,⟨Z954,(R Z4977 u93 93),(R Z7822 u99 99),Z954⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5482 u114 114),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6400,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z295,(R Z4147 u84 84),(R (R Z7133 u28 28) u108 108),Z295⟩,⟨(R u7 Z1139 7),(R Z5091 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R (R Z5639 u114 114) u117 117),Z2052,Z2052⟩,⟨(R Z3121 u108 108),(R Z6562 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z484,Z4342,Z7496,Z484⟩,⟨Z1379,(R Z5195 u90 90),Z1379,Z1379⟩,⟨Z2325,Z5968,Z2325,Z2325⟩,⟨Z3427,Z6726,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R Z4674 u114 114),Z7634,(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5345 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6140,Z2632,Z2632⟩,⟨Z3653,(R Z6839 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,Z7029,(R u65 Z67 65)⟩,⟨Z983,Z5007,Z983,Z983⟩,⟨(R Z1922 u117 117),(R Z5514 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6434 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4184 u84 84),(R Z7169 u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5711 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3209 126),Z6610,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4376 u93 93),(R Z7518 u108 108),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1459,(R (R Z5229 u93 93) u114 114),Z1459,Z1459⟩,⟨(R u126 Z2393 126),(R Z6004 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z6750,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z4908 u84 84),(R Z7696 u28 28),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1734,(R Z5371 u90 90),Z1734,Z1734⟩,⟨(R Z2665 u99 99),Z6188,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3715,(R Z6859 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4066 u93 93),(R Z7061 u99 99),(R u12 Z161 12)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5042 u114 114),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1962,(R (R Z5545 u93 93) u114 114),Z1962,Z1962⟩,⟨(R u121 Z2962 121),Z6484,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4239 u117 117),(R Z7248 u28 28),(R u7 Z341 7)⟩,⟨(R Z1232 u120 120),(R (R Z5134 u84 84) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2183 u108 108),(R Z5819 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,(R Z6650 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z621,Z4431,(R Z7563 u108 108),Z621⟩,⟨(R u63 Z1566 63),Z5272,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u16 Z2463 16),Z6048,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3563,(R Z6775 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),Z4930,(R Z7738 u28 28),(R u65 Z849 65)⟩,⟨(R Z1789 u43 43),(R (R Z5406 u90 90) u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2684 56),Z6244,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3776,Z6881,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z6911,(R u65 Z23 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4960 u114 114),(R Z7768 u28 28),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1836,Z5441,Z1836,Z1836⟩,⟨(R u56 Z2828 56),(R Z6364 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z267,(R Z4123 u84 84),(R Z7103 u108 108),Z267⟩,⟨Z1119,(R (R Z5076 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2012 71),Z5610,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z6532,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4291 u90 90) u114 114),(R Z7333 u28 28),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5172 u84 84) u114 114),Z1358,Z1358⟩,⟨(R u12 Z2261 12),Z5918,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3373,Z6710,Z3373,Z3373⟩⟩,⟨⟨(R Z699 u80 80),Z4624,(R (R Z7614 u99 99) u108 108),(R Z699 u80 80)⟩,⟨Z1641,(R (R Z5327 u90 90) u93 93),Z1641,Z1641⟩,⟨(R Z2581 u54 54),Z6108,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3616,Z6815,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,Z6950,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z4984,(R (R Z7827 u99 99) u108 108),(R Z964 u84 84)⟩,⟨Z1885,(R Z5488 u114 114),Z1885,Z1885⟩,⟨(R u56 Z2897 56),Z6408,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4162 u84 84),(R Z7141 u108 108),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z5096 u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,Z5656,Z2074,Z2074⟩,⟨(R u126 Z3197 126),(R Z6576 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4350,Z7500,(R (R Z490 u76 76) u90 90)⟩,⟨Z1389,(R Z5201 u90 90),Z1389,Z1389⟩,⟨Z2344,Z5980,Z2344,Z2344⟩,⟨Z3446,Z6734,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4686 u114 114),(R (R Z7648 u28 28) u108 108),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5350 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,Z6150,Z2640,Z2640⟩,⟨Z3665,(R Z6843 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,Z7040,(R u65 Z71 65)⟩,⟨(R Z996 u28 28),(R Z5015 u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1928,(R Z5519 u93 93),Z1928,Z1928⟩,⟨(R u121 Z2950 121),Z6444,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4196,Z7204,(R u71 Z329 71)⟩,⟨Z1193,(R Z5119 u84 84),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5732 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 Z3230 63),Z6620,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R Z4392 u93 93),(R Z7523 u28 28),(R u16 (R u12 Z559 12) 16)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5240,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2415 63),Z6012,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,Z6755,Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4913 u84 84),(R Z7713 u99 99),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1749,(R Z5377 u90 90),Z1749,Z1749⟩,⟨Z2670,Z6200,Z2670,Z2670⟩,⟨Z3737,(R Z6864 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4071,Z7083,(R Z190 u84 84)⟩,⟨Z1077,(R Z5052 u117 117),Z1077,Z1077⟩,⟨Z1971,(R (R Z5560 u93 93) u114 114),Z1971,Z1971⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6493 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4256 u90 90),(R Z7261 u108 108),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5141 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u108 108),(R Z5828 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3324,(R Z6658 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z632,Z4450,(R Z7578 u28 28),Z632⟩,⟨Z1574,Z5287,Z1574,Z1574⟩,⟨Z2488,Z6058,Z2488,Z2488⟩,⟨Z3569,(R Z6796 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z856 65),(R Z4937 u90 90),(R Z7743 u28 28),(R u65 Z856 65)⟩,⟨Z1819,(R Z5418 u93 93),Z1819,Z1819⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6256 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3783,Z6887,Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40139 ok40139)
