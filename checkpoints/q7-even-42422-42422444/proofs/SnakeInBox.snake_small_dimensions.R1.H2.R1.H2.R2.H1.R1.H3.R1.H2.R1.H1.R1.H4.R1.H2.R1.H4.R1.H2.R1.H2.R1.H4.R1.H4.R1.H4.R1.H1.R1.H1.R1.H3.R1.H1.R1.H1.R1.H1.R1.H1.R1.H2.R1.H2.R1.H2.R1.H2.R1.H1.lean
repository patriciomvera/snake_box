import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s30273 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008922871206674439) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 7822320312737077985344) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 7231844327605877866504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 1071964470836527172) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1663115) (lf 837755300651417628) (lf 1663115) (lf 1663115)) (node (lf 837765199746654346) (lf 1035940072535146572) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112713566560397) (lf 828747003226963980) (lf 112713566560397) (lf 112713566560397)) (lf 2007251)) (node (node (lf 14161191059) (lf 1008900881645305900) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 134702523580428) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734747664404) (lf 6125057705276382412822) (lf 46734747664404) (lf 46734747664404)) (lf 3277089)) (node (node (lf 18143888236557) (lf 918839882200645686) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 1103490771766001706) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087583) (lf 891800694129475616) (lf 6376087583) (lf 6376087583)) (lf 981879286095626284))) (node (node (node (lf 1335435) (lf 1026943869403299936) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 1035933475465379904) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 765686710423339016) (lf 40136939708425) (lf 40136939708425)) (lf 13282196226605860044872)) (node (node (lf 6346382602072256233604) (lf 8412670146501176623132) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 8855473099850629562452) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 5903633724897170210836) (lf 1827023) (lf 1827023)) (lf 7986798647)) (node (node (lf 46732801122309) (lf 1026922976333217844) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959840787) (lf 1103492969312894996) (lf 3959840787) (lf 3959840787)) (node (lf 531476438982475846) (lf 7969759134248457289750) (lf 531476438982475846) (lf 531476438982475846)) (lf 3260721)) (node (node (lf 1302559) (lf 1026932871938015286) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 134706147819630) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 828755801064947750) (lf 15101321433) (lf 15101321433)) (lf 102263909990454))) (node (node (node (lf 9463472261) (lf 126450951569419) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 8855392028460266979400) (lf 11745419427) (lf 11745419427)) (node (lf 119310502109321) (lf 8781541966586139164680) (lf 119310502109321) (lf 119310502109321)) (lf 62129856929839)) (node (node (lf 1302663) (lf 1080949680529866780) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 123153356243040) (lf 4228243495) (lf 4228243495)) (node (lf 13758963857) (lf 720657311219318804) (lf 13758963857) (lf 13758963857)) (lf 15973728446)) (node (node (lf 5972877333) (lf 1026932871938015284) (lf 5972877333) (lf 5972877333)) (node (lf 1531963) (lf 134700510019610) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 882787997316579350) (lf 66526426865737) (lf 66526426865737)) (lf 3318163)) (node (node (lf 12819095707) (lf 1080987063388209206) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1103512764146368586) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 7969786166841337839658) (lf 15504007363) (lf 15504007363)) (lf 900822189384204346))) (node (node (node (lf 1237127) (lf 8486276978811053899804) (lf 1237127) (lf 1237127)) (node (lf 96768164659336) (lf 1035937872572366920) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416439491) (lf 7305577262904345001996) (lf 120410416439491) (lf 120410416439491)) (lf 7584202800)) (node (node (lf 11879456909) (lf 864785693569187884) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 1103475376321282056) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107603027) (lf 7305793440084505690132) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 87421711769747) (lf 1080987063388209204) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244527) (lf 1103492970386636836) (lf 35738356244527) (lf 35738356244527)) (node (lf 51683154083914) (lf 828755800259641370) (lf 51683154083914) (lf 51683154083914)) (lf 837755301926486044)) (node (node (lf 123705863954589) (lf 8855337977568157040698) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 7305577260705321746440) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820014244) (lf 1071965575314260038) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1008916276754251848)))) (node (node (node (node (lf 548875) (lf 1026937272333533268) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 7822338327135587500096) (lf 11476983971) (lf 11476983971)) (node (lf 6912860231) (lf 8781370829800298774536) (lf 6912860231) (lf 6912860231)) (node (lf 62129454243941) (lf 972886378143219782) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 24740957888517) (lf 7527172387765978988572) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055131685) (lf 981901274113589332) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480269) (lf 738667311682322444) (lf 15906480269) (lf 15906480269)) (lf 2023603)) (node (node (lf 12013756563) (lf 1026915281094344748) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 134699570495500) (lf 16174817457) (lf 16174817457)) (node (lf 119311307415701) (lf 7231862349700968775702) (lf 119311307415701) (lf 119311307415701)) (lf 3162407)) (node (node (lf 17594132414476) (lf 918844280247222326) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362584096) (lf 134702523875376) (lf 4362584096) (lf 4362584096)) (node (lf 123710025195679) (lf 828753601907441700) (lf 123710025195679) (lf 123710025195679)) (lf 94567329103916))) (node (node (node (lf 1597603) (lf 123154631311456) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 8043699260418551283784) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 882806691161735176) (lf 57730333745221) (lf 57730333745221)) (lf 60480320978986)) (node (node (lf 7527046286980775231620) (lf 981870487788011548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 1008926171352268890) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 7010438369321756573716) (lf 16040714443) (lf 16040714443)) (lf 66528373178456)) (node (node (lf 954848892909928580) (lf 1026926274868150324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557179428) (lf 1103469879702585366) (lf 3557179428) (lf 3557179428)) (node (lf 5973385289) (lf 792716004769005590) (lf 5973385289) (lf 5973385289)) (lf 3309887)) (node (node (lf 6375612447) (lf 981901273039798326) (lf 6375612447) (lf 6375612447)) (node (lf 5570650179) (lf 1103490773510832196) (lf 5570650179) (lf 5570650179)) (node (lf 123709958062240) (lf 891813892429758502) (lf 123709958062240) (lf 123709958062240)) (lf 112159514787894))) (node (node (node (lf 10000375941) (lf 126453166309478) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 981894677043822664) (lf 11879637157) (lf 11879637157)) (node (lf 50033081294923) (lf 999873891047030792) (lf 50033081294923) (lf 50033081294923)) (lf 13503521126143398363182)) (node (node (lf 1695903) (lf 94566053478444) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1080989262411546724) (lf 11879702695) (lf 11879702695)) (node (lf 16175079625) (lf 828753600833699860) (lf 16175079625) (lf 16175079625)) (lf 3195139)) (node (node (lf 2214764553) (lf 981901273039798324) (lf 2214764553) (lf 2214764553)) (node (lf 34088820293658) (lf 1103486373048336416) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510288969) (lf 8781541974282720559126) (lf 6510288969) (lf 6510288969)) (lf 3309935)) (node (node (lf 14966841503) (lf 1080989262411497526) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 134706147213416) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139264581) (lf 101166479114282) (lf 57731139264581) (lf 57731139264581)) (lf 1026922978950807610))) (node (node (node (lf 9740205138888510980100) (lf 918820090991247388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 109959216709704) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 666609717644263436) (lf 981896882577490058) (lf 981896882577490058)) (lf 16175194289)) (node (node (lf 1187977) (lf 8043681230626878980140) (lf 1187977) (lf 1187977)) (node (lf 11216124826914795126800) (lf 1103489669972656136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586627) (lf 972858890352525332) (lf 6107586627) (lf 6107586627)) (lf 3293453)) (node (node (lf 120407060603027) (lf 1080989262411497524) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148511) (lf 1103512761596231716) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245001371) (lf 101165405372442) (lf 122610245001371) (lf 122610245001371)) (lf 981870490002604060)) (node (node (lf 123708011454621) (lf 954865383637680186) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840344261) (lf 5903633718300100444168) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616135) (lf 1071967774337515594) (lf 61029942616135) (lf 61029942616135)) (lf 1035937874518523976)))) (node (node (node (node (lf 1138821) (lf 116556286296071) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 954868681233039424) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 7305649318299359805448) (lf 927851487757353094) (lf 927851487757353094)) (lf 62129454243913)) (node (node (lf 81000834017446539126980612) (lf 900805694495195164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26391299309604) (lf 1008922871877861460) (lf 26391299309604) (lf 26391299309604)) (node (lf 5302214727) (lf 7969759128750899150860) (lf 5302214727) (lf 5302214727)) (lf 1108019663920054450)) (node (node (lf 3556941843) (lf 109955995058228) (lf 3556941843) (lf 3556941843)) (node (lf 1466419) (lf 1103469879568367636) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 738672809240461334) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326247)) (node (node (lf 88521223397517) (lf 1026930672914726966) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 1103500667773452336) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070879) (lf 828759099465662500) (lf 14967070879) (lf 14967070879)) (lf 105562176487476))) (node (node (node (lf 1409359877) (lf 123154631426144) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 918844282260521032) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 7305793433487435923464) (lf 13490512069) (lf 13490512069)) (lf 16175177933)) (node (node (lf 1187979) (lf 1008892086491807772) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 1035947769116541018) (lf 1433647) (lf 1433647)) (node (lf 13893214409) (lf 6272586620770541846548) (lf 13893214409) (lf 13893214409)) (lf 2007277)) (node (node (lf 116558702747780) (lf 954873077803057204) (lf 116558702747780) (lf 116558702747780)) (node (lf 30239992635415) (lf 134702523662358) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 972878684648833046) (lf 8120967257) (lf 8120967257)) (lf 3342661)) (node (node (lf 4228112407) (lf 116555346772022) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1103512763743715396) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 101166210678822) (lf 6778806339) (lf 6778806339)) (lf 123154362794038))) (node (node (node (lf 13221666949) (lf 9329115242) (lf 13221666949) (lf 13221666949)) (node (lf 11879637129) (lf 8486511190180933402696) (lf 11879637129) (lf 11879637129)) (node (lf 58829979623499) (lf 5903624713299868942348) (lf 58829979623499) (lf 58829979623499)) (lf 16175194287)) (node (node (lf 1140957193) (lf 954857684640120876) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 1080990362460094566) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069697327304) (lf 828759098391920660) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3293443)) (node (node (lf 48380659286036) (lf 116555346772020) (lf 48380659286036) (lf 48380659286036)) (node (lf 105015911211163) (lf 1103500666699710496) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159866671304) (lf 999881587628425238) (lf 123159866671304) (lf 123159866671304)) (lf 3219847)) (node (node (lf 4362346525) (lf 8053932086) (lf 4362346525) (lf 4362346525)) (node (lf 46734412128261) (lf 6051162634893771505672) (lf 46734412128261) (lf 46734412128261)) (node (lf 57181383442468) (lf 891809490222497840) (lf 57181383442468) (lf 57181383442468)) (lf 102263910498362))) (node (node (node (lf 1138699) (lf 85769020932124) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 8486457149184428113996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167988804) (lf 6124994649384040972300) (lf 5167988804) (lf 5167988804)) (lf 974931)) (node (node (lf 1204243) (lf 900814491527741484) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 1103503963624030216) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 6051252714582900473878) (lf 14295916691) (lf 14295916691)) (lf 3293455)) (node (node (lf 120409073868947) (lf 126451891093556) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 1103489671985922086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489179290) (lf 882806692772347936) (lf 122060489179290) (lf 122060489179290)) (lf 85770967531548)) (node (node (lf 1008911880453079196) (lf 8486529196882861523002) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377247941) (lf 7231799291609604079624) (lf 125908377247941) (lf 125908377247941)) (node (lf 4353927054535982596166) (lf 122058139566174) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 109960491892808)))) (node (node (node (node (lf 1204359) (lf 1026940570868416602) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 8412724209487914467392) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 747672311913824264) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 66527500738633)) (node (node (lf 112711552868493) (lf 8486421093999130017820) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 1026937270387376212) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 972878683977744396) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 5704491029) (lf 123151745204276) (lf 5704491029) (lf 5704491029)) (node (lf 3959873587) (lf 134702523645972) (lf 3959873587) (lf 3959873587)) (node (lf 7986733145) (lf 747680008495218710) (lf 7986733145) (lf 7986733145)) (lf 3309867)) (node (node (lf 87971467575444) (lf 109959216431158) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115624272032) (lf 134703463465030) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332622901280) (lf 972878685588357156) (lf 53332622901280) (lf 53332622901280)) (lf 126452897726516))) (node (node (node (lf 2483134469) (lf 125352379449351) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 8265096218100487585864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512009) (lf 7453376393276635529224) (lf 13490512009) (lf 13490512009)) (lf 15906480301)) (node (node (lf 1695889) (lf 1026906485001322524) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 1026943868396666976) (lf 7449485359) (lf 7449485359)) (node (lf 16174932169) (lf 828750302298767380) (lf 16174932169) (lf 16174932169)) (lf 16040845503)) (node (node (lf 10134634630) (lf 1035937872303685684) (lf 10134634630) (lf 10134634630)) (node (lf 531458844581576726) (lf 1103500666028621846) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 991321) (lf 7305766419586253045782) (lf 991321) (lf 991321)) (lf 3162443)) (node (node (lf 10805829783) (lf 119854821228598) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 134703462809670) (lf 15235342531) (lf 15235342531)) (node (lf 7181459491) (lf 909818391173873702) (lf 7181459491) (lf 7181459491)) (lf 131950455947318))) (node (node (node (lf 188423) (lf 7527046286976412385308) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 8486529204579442917448) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385855918090) (lf 6493920523659648335884) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1974385)) (node (node (lf 3288473609) (lf 94566053494828) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 1103464381204840456) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069697294480) (lf 972878684514615316) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3211529)) (node (node (lf 50031738740763) (lf 119854821228596) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816283967642) (lf 134702523777060) (lf 102816283967642) (lf 102816283967642)) (node (lf 15034163400) (lf 6493992588950267789338) (lf 15034163400) (lf 15034163400)) (lf 9060679691)) (node (node (lf 6510092321) (lf 7822320309438543102010) (lf 6510092321) (lf 6510092321)) (node (lf 97926681115941660810297348) (lf 630578721601978376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820260036) (lf 107764488405060) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 105562445381696))) (node (node (node (lf 614411) (lf 1026906483658768412) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 981896877006602316) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980293) (lf 7305586270103599759372) (lf 13758980293) (lf 13758980293)) (lf 679987)) (node (node (lf 5570224147) (lf 8486457131592242069548) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607919) (lf 1103464381473275916) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972369429) (lf 7305631311597431685142) (lf 48933972369429) (lf 48933972369429)) (lf 3244315)) (node (node (lf 8043618171440365453450) (lf 900822184887795766) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575599) (lf 1103512761730449446) (lf 12953575599) (lf 12953575599)) (node (lf 6510338139) (lf 7305793446681575456800) (lf 6510338139) (lf 6510338139)) (lf 85771236081692)) (node (node (lf 2617548835) (lf 1035930176930496570) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 8781325793804024987656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941351) (lf 7969885260326791331908) (lf 135805726941351) (lf 135805726941351)) (lf 112158239719431))))) (node (node (node (node (node (lf 286725) (lf 1008922873824018516) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 8412616123096857378880) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 7305631303900850290696) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108012517094375590) (lf 909835983359918150) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 8412580074508629049372) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 112158239965260) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871693) (lf 828750301761896460) (lf 130305886871693) (lf 130305886871693)) (lf 2007219)) (node (node (lf 10403111059) (lf 8855446056262632734764) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 1103490769752735756) (lf 132504104607917) (lf 132504104607917)) (node (lf 48384216432660) (lf 6272631657866327261206) (lf 48384216432660) (lf 48384216432660)) (lf 3293473)) (node (node (lf 15944730714125) (lf 954868679756480566) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1103500667370799146) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 972865487422292000) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 1008900883591462956))) (node (node (node (lf 1597579) (lf 1026943869671735392) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 105561170198592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745223) (lf 7305703361494888349704) (lf 57730333745223) (lf 57730333745223)) (lf 61030076604459)) (node (node (lf 7526974222789667537028) (lf 8486457122796149047324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1035944470581657684) (lf 130304007577741) (lf 130304007577741)) (node (lf 1958095) (lf 6051207677487115059220) (lf 1958095) (lf 1958095)) (lf 974903)) (node (node (lf 117108525670547) (lf 102261695397940) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 1103500665894404116) (lf 12550824099) (lf 12550824099)) (node (lf 531476438982475798) (lf 765694407004733462) (lf 531476438982475798) (lf 531476438982475798)) (lf 3309873)) (node (node (lf 2214846491) (lf 1035940071326974006) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1103490773108179006) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 828759099599880230) (lf 123710025179297) (lf 123710025179297)) (lf 109955995058183))) (node (node (node (lf 10000343173) (lf 1080990363466727526) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 954873080219074632) (lf 15503515811) (lf 15503515811)) (node (lf 14564270217) (lf 8191327221019652587528) (lf 14564270217) (lf 14564270217)) (lf 62129856897103)) (node (node (lf 1433735) (lf 1026915279751774252) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 1080987063925211232) (lf 7449468967) (lf 7449468967)) (node (lf 16175079629) (lf 6272631656766815633428) (lf 16175079629) (lf 16175079629)) (lf 135255903944894)) (node (node (lf 2214780937) (lf 1035940071326974004) (lf 2214780937) (lf 2214780937)) (node (lf 34638576050203) (lf 1103473178908606496) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 7453376400973216923670) (lf 5973385289) (lf 5973385289)) (lf 3309929)) (node (node (lf 14966579355) (lf 123153356161078) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128323) (lf 134704670769240) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 792726999885283370) (lf 15504007331) (lf 15504007331)) (lf 918836587893719098))) (node (node (node (lf 1368199) (lf 774704904928591900) (lf 1368199) (lf 1368199)) (node (lf 101166211170440) (lf 8855473093253559795784) (lf 101166211170440) (lf 101166211170440)) (node (lf 8043708269824413548682) (lf 7453151215494289850380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584153648)) (node (node (lf 1187981) (lf 864785694508711980) (lf 1187981) (lf 1187981)) (node (lf 62126769446957) (lf 1103478674856214536) (lf 62126769446957) (lf 62126769446957)) (node (lf 745555) (lf 7969885233938512265236) (lf 745555) (lf 745555)) (lf 3178765)) (node (node (lf 102815008792731) (lf 123153356161076) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211759) (lf 1103500666968145956) (lf 35738356211759) (lf 35738356211759)) (node (lf 51683154083866) (lf 765696606027989018) (lf 51683154083866) (lf 51683154083866)) (lf 918820095219302428)) (node (node (lf 123708011454623) (lf 900822188109135930) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311491) (lf 7969660047360073564168) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 972888582535184458) (lf 1892455) (lf 1892455)) (lf 1008916274136809483)))) (node (node (node (node (lf 548899) (lf 1035944471588290644) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 918839884214009920) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 6272631650169745866760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 999907975907491910) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 7822320292945868685340) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 981901275053113428) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 828753600296828940) (lf 130305886822541) (lf 130305886822541)) (lf 1859795)) (node (node (lf 14161240211) (lf 1035922480349102124) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 1103512759985618956) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070630109380) (lf 7305649325995941199894) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3211559)) (node (node (lf 15944663597068) (lf 954873077803057206) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738289045536) (lf 1103489672657010736) (lf 35738289045536) (lf 35738289045536)) (node (lf 15101321423) (lf 828755800930730020) (lf 15101321423) (lf 15101321423)) (lf 9060139060))) (node (node (node (lf 7158066364012550996100) (lf 123153356161031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 8265060189303468556360) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 891813890416492552) (lf 48933166948361) (lf 48933166948361)) (lf 60480320782378)) (node (node (lf 647199) (lf 981870488727535644) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 8486529214475047567450) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 7969669061156398088212) (lf 14966972615) (lf 14966972615)) (lf 8121139304)) (node (node (lf 116558702747794) (lf 1035933474257109044) (lf 116558702747794) (lf 116558702747794)) (node (lf 3557179412) (lf 1103472078725873686) (lf 3557179412) (lf 3557179412)) (node (lf 8120901717) (lf 882806692101259286) (lf 8120901717) (lf 8120901717)) (lf 3350935)) (node (node (lf 2080595991) (lf 1008922871206674486) (lf 2080595991) (lf 2080595991)) (node (lf 6644392003) (lf 1103492972534120516) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 909828290939273254) (lf 1859683) (lf 1859683)) (lf 116557292929078))) (node (node (node (lf 11074117765) (lf 8053932039) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 8855419050058031251528) (lf 12416508069) (lf 12416508069)) (node (lf 58829174317131) (lf 1071931485487693832) (lf 58829174317131) (lf 58829174317131)) (lf 16175194343)) (node (node (lf 1695919) (lf 864785690750533676) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 125352379498596) (lf 12819243183) (lf 12819243183)) (node (lf 15101141137) (lf 6494019607249497178132) (lf 15101141137) (lf 15101141137)) (lf 3227907)) (node (node (lf 5972959253) (lf 1008922871206674484) (lf 5972959253) (lf 5972959253)) (node (lf 32438948806682) (lf 1103489671583268896) (lf 32438948806682) (lf 32438948806682)) (node (lf 8120967257) (lf 8191327228716233981974) (lf 8120967257) (lf 8120967257)) (lf 3342703)) (node (node (lf 1318945) (lf 125352379449398) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 5460866824533992112136) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531981545509) (lf 1071950177185366058) (lf 55531981545509) (lf 55531981545509)) (lf 1035930178205564986))) (node (node (node (lf 13490004101) (lf 954848888547082268) (lf 13490004101) (lf 13490004101)) (node (lf 58827831877675) (lf 1080973869785677896) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 8781316788803793485836) (lf 981897982089117834) (lf 981897982089117834)) (lf 16175177905)) (node (node (lf 11879587985) (lf 8265042159511796252716) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 1103490769484300296) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107586579) (lf 999880488116797460) (lf 6107586579) (lf 6107586579)) (lf 3162383)) (node (node (lf 120409073885339) (lf 125352379449396) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 1103478676869480486) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120410684874907) (lf 828752502127362080) (lf 120410684874907) (lf 120410684874907)) (lf 1008892087766876188)) (node (node (lf 123708011454609) (lf 981886980462428218) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 6051207670890045292552) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 999917876880851032) (lf 61029942616103) (lf 61029942616103)) (lf 109959216431111)))) (node (node (node (node (lf 1204357) (lf 116557293224020) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 954868682172563520) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 828753600028393480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500755017)) (node (node (lf 86321394720901) (lf 8855337961075482624028) (lf 86321394720901) (lf 86321394720901)) (node (lf 26391299309580) (lf 8855446078252865290324) (lf 26391299309580) (lf 26391299309580)) (node (lf 6375989323) (lf 765688909446594572) (lf 6375989323) (lf 6375989323)) (lf 2007269)) (node (node (lf 29139004465171) (lf 112155286749236) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 1103472078591655956) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070629994644) (lf 828753600967917590) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162411)) (node (node (lf 86322065875085) (lf 1035937872303685686) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1103503966308384816) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 7969786163542802956324) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 116557292929076))) (node (node (node (lf 2483101701) (lf 1035953267681312868) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 8855355999663247949896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 7969876220142187741192) (lf 119310502125765) (lf 119310502125765)) (lf 16175177901)) (node (node (lf 1187975) (lf 8486529180390187106332) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 119854821359706) (lf 3288719403) (lf 3288719403)) (node (lf 15101190349) (lf 6493947549655459119124) (lf 15101190349) (lf 15101190349)) (lf 1999084)) (node (node (lf 450583) (lf 981894675969933364) (lf 450583) (lf 450583)) (node (lf 34638307581975) (lf 1103489670912180246) (lf 34638307581975) (lf 34638307581975)) (node (lf 794713) (lf 999900282413105174) (lf 794713) (lf 794713)) (lf 3162439)) (node (node (lf 6375596055) (lf 1080980466318344246) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1103492972668338246) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1071957877524906022) (lf 7181492323) (lf 7181492323)) (lf 123154631229494))) (node (node (node (lf 13221798021) (lf 131950456012912) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 1008916274808094792) (lf 12416508041) (lf 12416508041)) (node (lf 58829979639883) (lf 6051198665889813790732) (lf 58829979639883) (lf 58829979639883)) (lf 16040911055)) (node (node (lf 2214731789) (lf 1008900880973873196) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 131949449314410) (lf 16040452267) (lf 16040452267)) (node (lf 1008919579920498832) (lf 7969786154746709934100) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3318163)) (node (node (lf 1269787) (lf 116556286296116) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 134700912672800) (lf 104466155454634) (lf 104466155454634)) (node (lf 123159866671304) (lf 1071939182069088278) (lf 123159866671304) (lf 123159866671304)) (lf 9328574471)) (node (node (lf 6509830173) (lf 131949449314358) (lf 6509830173) (lf 6509830173)) (node (lf 55531042021381) (lf 6272523563778688778248) (lf 55531042021381) (lf 55531042021381)) (node (lf 55531914428452) (lf 972881985465417790) (lf 55531914428452) (lf 55531914428452)) (lf 1026926277217255488))) (node (node (node (lf 106507) (lf 85769960456220) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 954875278302806092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167988748) (lf 6272568601973985820684) (lf 5167988748) (lf 5167988748)) (lf 974899)) (node (node (lf 1812111379) (lf 918828890037256236) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 134699302060040) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 6493974572352735019030) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 131948912394292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 1103490771497566246) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410617757850) (lf 972878685319921696) (lf 120410617757850) (lf 120410617757850)) (lf 85771235967004)) (node (node (lf 8265006124671624773776) (lf 8855464078357723643962) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289221) (lf 7305586267904576503816) (lf 117111747289221) (lf 117111747289221)) (node (lf 4353927054535982596134) (lf 1071978769453793374) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1008918476045942860)))) (node (node (node (node (lf 1335431) (lf 119854821228551) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 8486511185782886891584) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 8781397851398063046664) (lf 1646665) (lf 1646665)) (lf 66528037642313)) (node (node (lf 95118293049477) (lf 918820093004709916) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 8855464092651374805076) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 101164465848332) (lf 7449862223) (lf 7449862223)) (lf 991351)) (node (node (lf 3556941829) (lf 126450682740788) (lf 3556941829) (lf 3556941829)) (node (lf 3691405347) (lf 1103486372243030036) (lf 3691405347) (lf 3691405347)) (node (lf 6376071191) (lf 8781397859094644441110) (lf 6376071191) (lf 6376071191)) (lf 3178801)) (node (node (lf 87971467575436) (lf 954875276826345526) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115624206496) (lf 134703731900490) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510329888) (lf 101166076461092) (lf 6510329888) (lf 6510329888)) (lf 8053489671))) (node (node (node (lf 4630618117) (lf 125353386246244) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 8412670170690432434248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 7969885227341442498568) (lf 119310502125705) (lf 119310502125705)) (lf 1080994217999302828)) (node (node (lf 1302667) (lf 1035913683316555804) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 1035951066711900256) (lf 3154468903) (lf 3154468903)) (node (lf 16175079631) (lf 7231844334202947633172) (lf 16175079631) (lf 16175079631)) (lf 16510730462)) (node (node (lf 10604437638) (lf 1080973869248479284) (lf 10604437638) (lf 10604437638)) (node (lf 531454995955236886) (lf 134700241584150) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332287332425) (lf 7969849206241004863510) (lf 53332287332425) (lf 53332287332425)) (lf 3195211)) (node (node (lf 12819112095) (lf 1026943867054456886) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 1103512763877933126) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 8781559997477323096102) (lf 15504023779) (lf 15504023779)) (lf 131950724382774))) (node (node (node (lf 319495) (lf 7822194192156302082076) (lf 319495) (lf 319495)) (node (lf 12416589961) (lf 1026930673317609544) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 828743704692031500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856913457)) (node (node (lf 3288604689) (lf 837764096744439852) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1103469878763061256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069563076752) (lf 999900282278887444) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3227913)) (node (node (lf 85231410240267290920763402) (lf 1026943867054456884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 1103486373316771876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123159866671304) (lf 828752501724708890) (lf 123159866671304) (lf 123159866671304)) (lf 774704907143184412)) (node (node (lf 53330676293649) (lf 8043681238323460374586) (lf 53330676293649) (lf 53330676293649)) (node (lf 112713432342723) (lf 5534689829625983565832) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820260004) (lf 909835988728627270) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 954873081225707592))) (node (node (node (lf 1155211) (lf 85769020948508) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 1008918474770874444) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906480331) (lf 675616916899020812) (lf 15906480331) (lf 15906480331)) (lf 64877763379250)) (node (node (lf 10134659219) (lf 954857686116761644) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 1103472078054785036) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 7969714098252183502870) (lf 48933972254741) (lf 48933972254741)) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 1008908577555300406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 1103478677137915946) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034719) (lf 8191237162221244547104) (lf 53332690034719) (lf 53332690034719)) (lf 94567328563244)) (node (node (lf 2885984291) (lf 102262635315258) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 6051252706886319079432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 891820485338775620) (lf 131407143297191) (lf 131407143297191)) (lf 112159246712908))))) (node (node (node (node (node (lf 548869) (lf 1008922871206674443) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 8855337980866691924032) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 7969714090555602108424) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 8781560015069509140550) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 24740957921293) (lf 8486367050803601473564) (lf 24740957921293) (lf 24740957921293)) (node (lf 837765199679471754) (lf 1080976068808933452) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906480325) (lf 828752500785184780) (lf 15906480325) (lf 15906480325)) (lf 2023651)) (node (node (lf 12013723795) (lf 1008900882584829996) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 1103492968776024076) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 6493992586751244533782) (lf 119311307530389) (lf 119311307530389)) (lf 3195173)) (node (node (lf 18143888187405) (lf 1008911876090232886) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 134701583761450) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 8781623044573571514400) (lf 123710025195727) (lf 123710025195727)) (lf 1008900883859898412))) (node (node (node (lf 1335443) (lf 1035951068658057312) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 1080969471739166784) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 7969786148149640167432) (lf 48933166964745) (lf 48933166964745)) (lf 58830516477995)) (node (node (lf 7527046280383705464964) (lf 954848890023739420) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 116556286476372) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 6124994653782087483412) (lf 13893198023) (lf 13893198023)) (lf 2023655)) (node (node (lf 117108525670533) (lf 102262634922036) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 134700107366420) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 828759098526138390) (lf 1777753) (lf 1777753)) (lf 3326257)) (node (node (lf 2214846487) (lf 1080976068271767606) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1103500668712976446) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 855785095410728998) (lf 15101321377) (lf 15101321377)) (lf 109960223064118))) (node (node (node (lf 11074084997) (lf 126451891093511) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 8265123239698251857992) (lf 15503581351) (lf 15503581351)) (node (lf 972888033719779464) (lf 972852293282758664) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129856897071)) (node (node (lf 1695879) (lf 1035922479140732972) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 8855473108646722584676) (lf 7449600047) (lf 7449600047)) (node (lf 15101173905) (lf 6493992585651732906004) (lf 15101173905) (lf 15101173905)) (lf 3162371)) (node (node (lf 5972959255) (lf 112157300195380) (lf 5972959255) (lf 5972959255)) (node (lf 32439015923739) (lf 1103478676466827296) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 7969885235038023893014) (lf 8120901717) (lf 8120901717)) (lf 3342697)) (node (node (lf 12819095703) (lf 1035953265466703926) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 1103512765085892696) (lf 55530505150531) (lf 55530505150531)) (node (lf 1035953273856082082) (lf 909828291207708714) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 981886982677020730))) (node (node (node (lf 1630343) (lf 774704905868115996) (lf 1630343) (lf 1630343)) (node (lf 101166882275464) (lf 1035937873511891016) (lf 101166882275464) (lf 101166882275464)) (node (lf 927853687049044106) (lf 7969660049559096819724) (lf 927853687049044106) (lf 927853687049044106)) (lf 16175194349)) (node (node (lf 10805715081) (lf 7527172396562072010796) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672337) (lf 134702523547656) (lf 62125695672337) (lf 62125695672337)) (node (lf 680003) (lf 8191246162823429537812) (lf 680003) (lf 680003)) (lf 3195149)) (node (node (lf 120407194837147) (lf 1035953265466703924) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356211743) (lf 1103503965503078436) (lf 35738356211743) (lf 35738356211743)) (node (lf 50033282596890) (lf 828759098794573850) (lf 50033282596890) (lf 50033282596890)) (lf 954848891969896476)) (node (node (lf 106113677893777) (lf 918836586618650682) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 8191020976244990836744) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273482311) (lf 999910180299456586) (lf 57731273482311) (lf 57731273482311)) (lf 1008916277022687304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557293109332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 918839885153534016) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520195) (lf 6493992579054663139336) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498697) (lf 1071967769371410506) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 80999653353768227677749252) (lf 8043681221830785957916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 8412724220483030745172) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 828755799320117260) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 94566053920812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 1103464382010146836) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098997070630109332) (lf 7453223278585886048278) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227943)) (node (node (lf 17594132365324) (lf 981894675969933366) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362469408) (lf 1103490772168654896) (lf 4362469408) (lf 4362469408)) (node (lf 15101321375) (lf 7969759141945038684196) (lf 15101321375) (lf 15101321375)) (lf 9328574516))) (node (node (node (lf 1089541) (lf 123154362990688) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 8412634141893413404744) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 972878683709308936) (lf 57729259970569) (lf 57729259970569)) (lf 58830449360938)) (node (node (lf 647215) (lf 8412724189696705167388) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 8855464095949909688410) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 675621314945531924) (lf 16040714439) (lf 16040714439)) (lf 8121139288)) (node (node (lf 116558232961156) (lf 105561169854516) (lf 116558232961156) (lf 116558232961156)) (node (lf 29140413874196) (lf 1103473178237517846) (lf 29140413874196) (lf 29140413874196)) (node (lf 729173) (lf 891813891356016662) (lf 729173) (lf 729173)) (lf 3178821)) (node (node (lf 4228112411) (lf 1026937269984591926) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1103500669115629636) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 972878685722574886) (lf 6913040483) (lf 6913040483)) (lf 116557561364534))) (node (node (node (lf 13221601413) (lf 9060679786) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 981894677983346760) (lf 11208532105) (lf 11208532105)) (node (lf 50032947060803) (lf 5534689831825006821388) (lf 50032947060803) (lf 50032947060803)) (lf 132507192058031)) (node (node (lf 7600842271574581133446) (lf 900814488306368556) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 1080989262948466788) (lf 16040468655) (lf 16040468655)) (node (lf 16174882961) (lf 828755799856988180) (lf 16174882961) (lf 16174882961)) (lf 3252619)) (node (node (lf 5972860937) (lf 1026937269984591924) (lf 5972860937) (lf 5972860937)) (node (lf 105015911276715) (lf 1103490771094913056) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 972859989864153110) (lf 8120901705) (lf 8120901705)) (lf 3252619)) (node (node (lf 6509830175) (lf 1080990361923141686) (lf 6509830175) (lf 6509830175)) (node (lf 55531042054213) (lf 5534653800828964536328) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 972878686393663536) (lf 57731139018789) (lf 57731139018789)) (lf 102263910383674))) (node (node (node (lf 13490069641) (lf 1026906483658752028) (lf 13490069641) (lf 13490069641)) (node (lf 58827831894059) (lf 8265096220299510841420) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 5682272791614206427148) (lf 1679437) (lf 1679437)) (lf 132507124990128)) (node (node (lf 1319057) (lf 8486403088396713525292) (lf 1319057) (lf 1319057)) (node (lf 11216124835161333661712) (lf 1103492968507588616) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698586323) (lf 6272586621870053474326) (lf 14698586323) (lf 14698586323)) (lf 3211535)) (node (node (lf 102815008776339) (lf 126450951569460) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732417495893935505438) (lf 134702523793446) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122060489244874) (lf 828753601639006240) (lf 122060489244874) (lf 122060489244874)) (lf 1026906486007955484)) (node (node (lf 864779649745649808) (lf 981886981401952314) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111478853765) (lf 6493929528659879837704) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 118759604682840) (lf 57731273252903) (lf 57731273252903)) (lf 109960223457352)))) (node (node (node (node (lf 1335429) (lf 116557561659476) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 981890278997311552) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 7231871349203642138632) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 66528037642341)) (node (node (lf 95118293082253) (lf 900805695434719260) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741830492172) (lf 1008922872817385556) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449731147) (lf 7969786150348663422988) (lf 7449731147) (lf 7449731147)) (lf 2007253)) (node (node (lf 46732801122323) (lf 116553870131252) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 1103473178103300116) (lf 3959857203) (lf 3959857203)) (node (lf 5973368855) (lf 7305658333195195957270) (lf 5973368855) (lf 5973368855)) (lf 3195179)) (node (node (lf 88521223348365) (lf 109958276907062) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 134701986414640) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 792723701350400036) (lf 1843297) (lf 1843297)) (lf 123154362794036))) (node (node (node (lf 4630585349) (lf 1035953265466703883) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 918844283200045128) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 8191237149027105013768) (lf 110514274869385) (lf 110514274869385)) (lf 15906676941)) (node (node (lf 1302673) (lf 1026906484061798428) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1080983765390327898) (lf 3288719399) (lf 3288719399)) (node (lf 16174932173) (lf 828747003763834900) (lf 16174932173) (lf 16174932173)) (lf 16577847487)) (node (node (lf 86871553228934) (lf 1008916274136809524) (lf 86871553228934) (lf 86871553228934)) (node (lf 279253416822489110) (lf 1103490770423824406) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 8120901705) (lf 101165136936982) (lf 8120901705) (lf 8120901705)) (lf 3227975)) (node (node (lf 6375858207) (lf 116556286296118) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1103500669249847366) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 882796793409601574) (lf 6913024035) (lf 6913024035)) (lf 125353386082358))) (node (node (node (lf 1105927) (lf 131950724448368) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 8855446071655795523656) (lf 12416589989) (lf 12416589989)) (node (lf 58829979607107) (lf 6124985642184786214924) (lf 58829979607107) (lf 58829979607107)) (lf 16040911023)) (node (node (lf 3288473613) (lf 1026915279751790636) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 1103458883646619656) (lf 12819226791) (lf 12819226791)) (node (lf 1080977173958426768) (lf 882806691967041556) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3326211)) (node (node (lf 32437673631771) (lf 1026940568519524404) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454618) (lf 1103475378200330276) (lf 104466155454618) (lf 104466155454618)) (node (lf 15034163412) (lf 828750302701420570) (lf 15034163412) (lf 15034163412)) (lf 123154362793995)) (node (node (lf 53330676293661) (lf 864793391090106426) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 6493884492663606050824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57181383196708) (lf 104465953521726) (lf 57181383196708) (lf 57181383196708)) (lf 105562176831552))) (node (node (node (lf 221195) (lf 918820090991263772) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 8855392030659290234956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336164282380) (lf 6493929530858903093260) (lf 42336164282380) (lf 42336164282380)) (lf 811091)) (node (node (lf 5570207763) (lf 8265096202707324796972) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 1103512759717183496) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 828750302432985110) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 8043492070650799079562) (lf 8053932084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 1103500667102363686) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 101165808025632) (lf 999919527894007962) (lf 999919527894007962)) (lf 1080949681804935196)) (node (node (lf 1008911880453079184) (lf 1026922977675739194) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 7969669054559328321544) (lf 125907840311429) (lf 125907840311429)) (node (lf 4353927053985891008550) (lf 130854232637544) (lf 4353927053985891008550) (lf 4353927053985891008550)) (lf 1026932874287022156)))) (node (node (node (node (lf 1597575) (lf 119855828107354) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1008911877701107776) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 6494019600652427411464) (lf 48933166964805) (lf 48933166964805)) (lf 13282160193960349040712)) (node (node (lf 112711552835717) (lf 918820093944234012) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 1026937271326900308) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 882782499758440460) (lf 1695947) (lf 1695947)) (lf 8121147447)) (node (node (lf 5704687637) (lf 7113982004) (lf 5704687637) (lf 5704687637)) (node (lf 3691405331) (lf 1103489670777962516) (lf 3691405331) (lf 3691405331)) (node (lf 5973270551) (lf 6494019608349008805910) (lf 5973270551) (lf 5973270551)) (lf 3211569)) (node (node (lf 86321998758028) (lf 981896874993221686) (lf 86321998758028) (lf 86321998758028)) (node (lf 869299194036617376) (lf 134704671424600) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332622901280) (lf 7969903257133114802212) (lf 53332622901280) (lf 53332622901280)) (lf 9060679732))) (node (node (node (lf 2483200005) (lf 125352379449355) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 8486457146985404858440) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564270277) (lf 8191246156226359771144) (lf 14564270277) (lf 14564270277)) (lf 1957999)) (node (node (lf 1433739) (lf 1035913684256079900) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 1035951067651424352) (lf 4228243499) (lf 4228243499)) (node (lf 15101173961) (lf 7305631310497920057364) (lf 15101173961) (lf 15101173961)) (lf 16510730430)) (node (node (lf 2214780949) (lf 109959216431156) (lf 2214780949) (lf 2214780949)) (node (lf 531458844581478422) (lf 134702523695130) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 66526963769429) (lf 7305793441184017317910) (lf 66526963769429) (lf 66526963769429)) (lf 3342667)) (node (node (lf 14966595743) (lf 1035951066443415606) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 1103500669518282826) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 828759099868315690) (lf 15369789635) (lf 15369789635)) (lf 9060679734))) (node (node (node (lf 581639) (lf 8264916049926136627228) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 8855464086054305038408) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 7010429357724455305228) (lf 120410416455883) (lf 120410416455883)) (lf 7584202856)) (node (node (lf 9731940489) (lf 7822284272944942678060) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1103472077786349576) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 101165002719252) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 85232590831888008332066826) (lf 1035951066443415604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1103489671851704356) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 828753601236353050) (lf 1794139) (lf 1794139)) (lf 85770967089180)) (node (node (lf 87046201075363972919820304) (lf 8412616119798322495546) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853827) (lf 5903624711100845686792) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 972886383511928902) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 954873081494143048))) (node (node (node (lf 1269899) (lf 85769960472604) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8486529206778466173004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980237) (lf 6051225687487578062860) (lf 13758980237) (lf 13758980237)) (lf 2023669)) (node (node (lf 10403094675) (lf 954857687056285740) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 1103475376589717516) (lf 11879686289) (lf 11879686289)) (node (lf 48384216547396) (lf 720658410730946582) (lf 48384216547396) (lf 48384216547396)) (lf 3178785)) (node (node (lf 1286173) (lf 102262634922038) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 134702523826218) (lf 12819325103) (lf 12819325103)) (node (lf 6510338127) (lf 882793494874718240) (lf 6510338127) (lf 6510338127)) (lf 837764098019508268)) (node (node (lf 6644080675) (lf 1080966173204283450) (lf 6644080675) (lf 6644080675)) (node (lf 8412634141899923931268) (lf 6493974564656153624584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 972885278631592004) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 112158239719435))))) (node (node (node (node (node (lf 286731) (lf 1008922874092453972) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 900825486644019264) (lf 15235063971) (lf 15235063971)) (node (lf 6912811079) (lf 720650714149552136) (lf 6912811079) (lf 6912811079)) (node (lf 9076870067985174806694) (lf 8191327255104513048646) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42333143965709) (lf 864776898415689756) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 8265123246295321624660) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 7969732107153134878732) (lf 13758931085) (lf 13758931085)) (lf 2023635)) (node (node (lf 14161207443) (lf 8486529189186280128556) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 1103500665357533196) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 828752501456273430) (lf 117112149942421) (lf 117112149942421)) (lf 3309861)) (node (node (lf 17594132414484) (lf 105561169854518) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362584112) (lf 1103512761998884906) (lf 4362584112) (lf 4362584112)) (node (lf 15101321435) (lf 999887085186564128) (lf 15101321435) (lf 15101321435)) (lf 94567060668460))) (node (node (node (lf 1597587) (lf 123154362876000) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 7822338331533634011208) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 792708308187611144) (lf 57729259986953) (lf 57729259986953)) (lf 60480320979018)) (node (node (lf 7527046286980976582794) (lf 954848890963263516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 1080980466855444564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 828744804740546580) (lf 14966972619) (lf 14966972619)) (lf 66528440295513)) (node (node (lf 85771907383428) (lf 1008911876090232884) (lf 85771907383428) (lf 85771907383428)) (node (lf 102266595197074) (lf 1103466581167652886) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510288981) (lf 7969786155846221561878) (lf 6510288981) (lf 6510288981)) (lf 3244351)) (node (node (lf 4228128799) (lf 112158239719478) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 134702925938750) (lf 5033746499) (lf 5033746499)) (node (lf 15101272225) (lf 882806693175001126) (lf 15101272225) (lf 15101272225)) (lf 109955995058187))) (node (node (node (lf 13221568645) (lf 126452897874022) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8412697192288196706376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 8781623031379431981064) (lf 1663051) (lf 1663051)) (lf 110620845065368920025317422)) (node (node (lf 1433759) (lf 94565113954348) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1035953266674679908) (lf 11879702699) (lf 11879702699)) (node (lf 16174915729) (lf 828752501322055700) (lf 16174915729) (lf 16174915729)) (lf 3187075)) (node (node (lf 5972877321) (lf 112158239719476) (lf 5972877321) (lf 5972877321)) (node (lf 34088820293674) (lf 134702523744288) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526963769417) (lf 891795196571336726) (lf 66526963769417) (lf 66526963769417)) (lf 3285391)) (node (node (lf 14966579351) (lf 125351439925302) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 134705073422430) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 972878685991010346) (lf 1876069) (lf 1876069)) (lf 1008908580441292858))) (node (node (node (lf 1122313) (lf 900805692213329948) (lf 1122313) (lf 1122313)) (node (lf 101166882259080) (lf 1080973869248757832) (lf 101166882259080) (lf 101166882259080)) (node (lf 981897982156300426) (lf 8191020978444014092300) (lf 981897982156300426) (lf 981897982156300426)) (lf 132507192107185)) (node (node (lf 11879456905) (lf 7822320301741961707564) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 1103486371437723656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 679955) (lf 891794097059708948) (lf 679955) (lf 679955)) (lf 3244301)) (node (node (lf 102814874558611) (lf 125351439925300) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148527) (lf 134701181108260) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 972878684917268506) (lf 122610245066907) (lf 122610245066907)) (lf 954848892238331932)) (node (node (lf 123705863938193) (lf 954865382698156090) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747322053) (lf 666607518621007880) (lf 117111747322053) (lf 117111747322053)) (node (lf 65428391796839) (lf 111063023288394) (lf 65428391796839) (lf 65428391796839)) (lf 1026930675532202056)))) (node (node (node (node (lf 1106053) (lf 116557561544788) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 8412670166292385923136) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 828752500516749320) (lf 127007486189767) (lf 127007486189767)) (lf 66528037642343)) (node (node (lf 81000833945388945089052676) (lf 8412616103305648078876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 8486511196778003169364) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 7231889365801174908940) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 1220629) (lf 1080958476622889004) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 1103466581033435156) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9002984002601856041108) (lf 7969732112650693017622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309863)) (node (node (lf 88521223397525) (lf 1008916274136809526) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 1103492971191943216) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 765702103586127908) (lf 14967070927) (lf 14967070927)) (lf 102263909990452))) (node (node (node (lf 872488965) (lf 123153356161035) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 8486421118188385828936) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 101164197412872) (lf 57730333745161) (lf 57730333745161)) (lf 16175177957)) (node (node (lf 81605370723245044590002182) (lf 8486511165991677591580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 1026940569861783642) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 6051225691885624573972) (lf 16040845519) (lf 16040845519)) (lf 8121024600)) (node (node (lf 954848892909928580) (lf 918844280247222324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557064724) (lf 1103478675795738646) (lf 3557064724) (lf 3557064724)) (node (lf 6510288969) (lf 909828289865531414) (lf 6510288969) (lf 6510288969)) (lf 3195205)) (node (node (lf 6375596059) (lf 1035944469373550646) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 134703328591940) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 999900283486847014) (lf 7181475939) (lf 7181475939)) (lf 119856096297014))) (node (node (node (lf 11074183301) (lf 8053932043) (lf 11074183301) (lf 11074183301)) (node (lf 12416589991) (lf 8412724213885960978504) (lf 12416589991) (lf 12416589991)) (node (lf 58829040083011) (lf 5682263784414951669772) (lf 58829040083011) (lf 58829040083011)) (lf 16175194319)) (node (node (lf 1187857) (lf 918828887084285996) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 126451891126374) (lf 11745452199) (lf 11745452199)) (node (lf 16175079569) (lf 7969759133148945661972) (lf 16175079569) (lf 16175079569)) (lf 3260675)) (node (node (lf 5972959241) (lf 1035944469373550644) (lf 5972959241) (lf 5972959241)) (node (lf 105015911276699) (lf 1103492970118201376) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622493385) (lf 8781623039076013375510) (lf 123709622493385) (lf 123709622493385)) (lf 3187075)) (node (node (lf 53330676293663) (lf 126451891093558) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 5903588682303826657288) (lf 55531042086981) (lf 55531042086981)) (node (lf 57181383442500) (lf 101166881767472) (lf 57181383442500) (lf 57181383442500)) (lf 1080966174479351866))) (node (node (node (lf 900799099506311300) (lf 1035913683047710748) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831861283) (lf 8412670172889455689804) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 6051207673089068548108) (lf 42336231399437) (lf 42336231399437)) (lf 974947)) (node (node (lf 1450129) (lf 900814490588217388) (lf 1450129) (lf 1450129)) (node (lf 11879702701) (lf 1103500665089097736) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 828747003898052630) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 120409073901723) (lf 1080990361923141684) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893667069982) (lf 1103486373450989606) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244826) (lf 7969786161343779700768) (lf 122060489244826) (lf 122060489244826)) (lf 1026906486276390940)) (node (node (lf 1008894837821505680) (lf 1008908579166224442) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571875973) (lf 828744803935240200) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 1071975470918910040) (lf 61029808136231) (lf 61029808136231)) (lf 109959216431115)))) (node (node (node (node (lf 1597573) (lf 1008926172627337306) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 981890279936835648) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035941177416278150) (lf 7305658325498614562824) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129454227529)) (node (node (lf 112710479126669) (lf 8412634117704157593628) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299260428) (lf 8486529211176512684116) (lf 26391299260428) (lf 26391299260428)) (node (lf 6375989319) (lf 792710507210866700) (lf 6375989319) (lf 6375989319)) (lf 2023543)) (node (node (lf 3557007381) (lf 119852807667764) (lf 3557007381) (lf 3557007381)) (node (lf 3557187603) (lf 1103478675661520916) (lf 3557187603) (lf 3557187603)) (node (lf 6376071239) (lf 7969741119849947774998) (lf 6376071239) (lf 6376071239)) (lf 3244331)) (node (node (lf 720662262378037388) (lf 1080973869248479286) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272048) (lf 134703329247300) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510329944) (lf 882806693040783396) (lf 6510329944) (lf 6510329944)) (lf 123154631229492))) (node (node (node (lf 1409392645) (lf 125353386131556) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 8043735289215570313288) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270279) (lf 882780300735184904) (lf 14564270279) (lf 14564270279)) (lf 15906676909)) (node (node (lf 1433745) (lf 8855464061865049227292) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 1026943867457142880) (lf 4228259887) (lf 4228259887)) (node (lf 15101190345) (lf 7453178241490100633620) (lf 15101190345) (lf 15101190345)) (lf 16577716415)) (node (node (lf 86871553228934) (lf 1026930672914726964) (lf 86871553228934) (lf 86871553228934)) (node (lf 531458844581576742) (lf 1103492969447112726) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 729161) (lf 1071957876451164182) (lf 729161) (lf 729161)) (lf 3293511)) (node (node (lf 10805829787) (lf 1008926169741606966) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1103503967784779846) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 7453376409769309945894) (lf 7181459523) (lf 7181459523)) (lf 9329000502))) (node (node (node (lf 73735) (lf 7084324429206577840156) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 1008916275747618888) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 6272559594774731063308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1080995317645164718)) (node (node (lf 2214731785) (lf 94565113970732) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1103463281693196296) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069697327248) (lf 891813891221798932) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3178761)) (node (node (lf 50031738724379) (lf 119853881704500) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155389082) (lf 1103478676735262756) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564360392) (lf 6272631660065350516762) (lf 14564360392) (lf 14564360392)) (lf 9329115143)) (node (node (lf 6509830161) (lf 7527172404258653405242) (lf 6509830161) (lf 6509830161)) (node (lf 97926681079912863791333380) (lf 7305541231908302716936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 909834889216999492) (lf 130307497435301) (lf 130307497435301)) (lf 105562176946240))) (node (node (node (lf 352267) (lf 954848888547098652) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 954875279242330188) (lf 102816082665643) (lf 102816082665643)) (node (lf 5167939596) (lf 7010438364923710062604) (lf 5167939596) (lf 5167939596)) (lf 811059)) (node (node (lf 1812127763) (lf 8412670155297269645356) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 1103463281961631756) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 7231844335302459260950) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 8043618172539944263818) (lf 131949449314356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 134701315325990) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 7305766425083811184672) (lf 1826911) (lf 1826911)) (lf 85770967646236)) (node (node (lf 1008911880453062800) (lf 8855473085556978401338) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182341) (lf 675614717875765256) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 891817186803892286) (lf 131407143526567) (lf 131407143526567)) (lf 1035940071326973963)))) (node (node (node (node (lf 1204363) (lf 119856096542810) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 1026926276210622528) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259987013) (lf 7305676339897124077576) (lf 57729259987013) (lf 57729259987013)) (lf 13282196222757368004680)) (node (node (lf 112711552966797) (lf 8265096193911231774748) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 1035944469642133588) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695943) (lf 7453376395475658784780) (lf 1695943) (lf 1695943)) (lf 974951)) (node (node (lf 46732801187861) (lf 8053506100) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840803) (lf 1103490770289606676) (lf 3959840803) (lf 3959840803)) (node (lf 6375923735) (lf 7453250300183650320406) (lf 6375923735) (lf 6375923735)) (lf 3244337)) (node (node (lf 87971467526284) (lf 1008918473160097846) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115221553312) (lf 16443179112) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510280736) (lf 8781623046772594769956) (lf 6510280736) (lf 6510280736)) (lf 9329115188))) (node (node (node (lf 4630814725) (lf 125353654681700) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 954873079279550536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 891787499989942280) (lf 13490495625) (lf 13490495625)) (lf 62129856929895)) (node (node (lf 1695883) (lf 85769960898588) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1080987063388291168) (lf 7449468971) (lf 7449468971)) (node (lf 16174915785) (lf 7969714097152671875092) (lf 16174915785) (lf 16174915785)) (lf 16510599358)) (node (node (lf 1543675913) (lf 954875276826345524) (lf 1543675913) (lf 1543675913)) (node (lf 1573049) (lf 1103489671180615706) (lf 1573049) (lf 1573049)) (node (lf 6510288981) (lf 8191237156723686408214) (lf 6510288981) (lf 6510288981)) (lf 3162463)) (node (node (lf 10671579287) (lf 123152416636982) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 134703731245130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 7231916403891613597738) (lf 15369789603) (lf 15369789603)) (lf 9329115190))) (node (node (node (lf 1122439) (lf 8412490002516081475612) (lf 1122439) (lf 1122439)) (node (lf 101166882275492) (lf 1026930674257133640) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410282221763) (lf 7231790286609372577804) (lf 120410282221763) (lf 120410282221763)) (lf 62129789796400)) (node (node (lf 10805715085) (lf 8265006130714777223212) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446959) (lf 1103473177297993736) (lf 62126769446959) (lf 62126769446959)) (node (lf 696403) (lf 1071957876316946452) (lf 696403) (lf 696403)) (lf 3293449)) (node (node (lf 85232590957989897410068490) (lf 123152416636980) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 1103490771363348516) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 6494019610548032061466) (lf 52232909840411) (lf 52232909840411)) (lf 85771235541020)) (node (node (lf 106113677910173) (lf 900822187169611834) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 828743704423596040) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 108864000032838) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1008916274136809479))) (node (node (node (lf 1400971) (lf 837755299711893532) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 1026932873280389196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871749) (lf 6272586616372495335436) (lf 130305886871749) (lf 130305886871749)) (lf 2007267)) (node (node (lf 12013707411) (lf 981879284820557868) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 1103478675124649996) (lf 16174686381) (lf 16174686381)) (node (lf 48384216547348) (lf 8781370837496880168982) (lf 48384216547348) (lf 48384216547348)) (lf 3244321)) (node (node (lf 18143888236565) (lf 900825483422728246) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 1103489672254357546) (lf 12819325087) (lf 12819325087)) (node (lf 6510338079) (lf 7969885240535582031904) (lf 6510338079) (lf 6510338079)) (lf 954857688331354156)) (node (node (lf 2886000675) (lf 7527172407557188288576) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 828750301493461000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 999906876395864132) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 112159515148364))))))
set_option maxRecDepth 524288 in
private def p30273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a3a8c0791dbd1d3e15a8edc8d8f0174363437180b60dc23a6c2b71da5116e03c845a8e97017475c474980ca3bda3a3c2bb1d4101a602b806882b701d40ad423980b608e2048c073012109ce03b827282bb01d40ae415f80ea057a205c05d08150236039808c847f016c11f423d80b608f222bc07908ad116603c8458811f01cc047427580ee09d2365c74d0d951d163a78ed68d8b1d3c36247398e9e1ce2395c72b0e951d0e39587448e631cac39847418e821d22397c7410e851c1e3a087068e031d1c38046c98ea21b22382c7510e5d1b563a88704801b1b5400646d18da20032367c6cf00191b2e365800c8d931b2400646c58d8a003278bc343035a0af41b54eeb80b63baa738c07f1ce1136e03f84da9cd301fc7344e5f809e397a720c0ed1c81118e0408462815301ec05440a580f602922edc6930bb51196040846488d30204234424780c6091a142c07f050909f603f827c84ff01fc13f428180fe0a02716c07f1c590a0e03f82828a1b1a54286441380ca104a037c05f00dd028e03d80a2814301ec05040a780f6029a09bc061026d176634985d88bc31a4c2f045dd8d2617722efc6930bbd144e34a85128a1f1a54287450b8d2a142a288c6950a21387e03e8e1e82eb01f40ba417380fa05ca0bcc07d02f110560328414882f019420b4e4f876a393a721c0471c85384e0318e129e2b0b6476047138e2609ca789c6350d653c460dc8e9780c23a5a787c0fb0273018409c4f0d89121aca09ac06102693c2e31c82a89d4f0adc06d838505cd04ee03081b902751c5675387149c9316947244f0985820db2783c5a709b13c160de85a303dd3a2e2d181f08833019420c4729886e1362386c7410e510dc616081ad06863a2c1b8870d0e9a1c9a39ec72b0e791bd63a786f49caf3a2c1358e569e0701cc06a828f00720232780c02708013bfe18a867a826b06e409a4efd8372033277dc029080138be03f8e2e9c73011c71c4ef9851e0354744423b80b608ea77bc0ef093e033277ac4e31c613bce0778ef189420332384c70901213bbe17a80cc9ddb038c0cf46ed8e661b5a057c0af0e761bb2312c6250cf5116e1d3845a90df21bc0574eeb85763a2a774c0ef1dcd1cee3a8873a9dcf01fc16380cc88cf020423346eb80ae02bc375874f0dae01a40018e8e860b0c14066446b810211aa772c06305920332771c6a30cf53b8636d87169dbf036424886cc9dbb036424b85ed0d991bce37980ae9db702bc375874f0dae01a222dc62308b51b3621380570d993b661a2867a9daf1bac0574e8f9d1e08ea76ac6db0e3d3b4e1c282ea90df21bc11e4e99801a02bc74c86c89da301840e381369d9f03ec75f47098e1202ba766c6ed015d3a6e1a180af1d36056a765c6db0dcd1c6627185790ac509c603b82708dd31c643a086e89d9309cc2268719001a1d0436846f18de202ba72ac31506551c4e3898e5505cd3b1e0f4839a9d8b152c70c4ec38c161aaa743c0df1d0d3b0625180cc9d7f01840e281349d7b0c541944ebb8e9e1c4a75cc1ff0bde08fa75bc74d0e191b6e3a686da9d6b03b42d381f49d671c5475382e89d5f010c72846e58ea21b92750c07700b607fc75782730e163a7e3a8871490df3a84386473580b63aba387c1a3030202bc04787098dd61d3c37146d390c221bc10e88b28d8f1c2438786c70da61b5c39b8e9e8ddf1bbc05746cd815e1bac37786c70d9a1b5c39a8e9f9d3e01a2758c74d0e693abe0ff823a9d5b0714755c06102753aa604682e70dca3a9e3a8871c9d4b0204751c49d01993a863a686ee8e471b4c3914e9f800a102a743c07b032a3a1a37dc7470df5395e72b82e69d2b3a543844e9d8e9e1c2237bc7510ded1cce3a787329d371bdc74cc7510dd905de03e81769d2f03ec09a4e958e9e1b5a746c07f1d193a4e369870e9d2316bc3134e8f8e1e02bc36986f09d1b0b441404e8b83fe08e2744c2e7015e1c6c3a786ea9d0f0124050417b80fa05ea742c64b0d79352634a83e70a150836105820d0d2134566a48d150bd6351a741c6990c261aa2290c69f080e1482740c205005539fe0ec83889cfb138c2b14e7b83aa0e2273cc133067139de1aa8357064609fa73ac30d05f203322e2c025004e1712739c09703ce066a738c21105a609fa737c6a30a6639b609985229cd719fc3594e6985a209f226dc2cf04fd134626880b909b514a62948e6789be13f2732c013004e0fea731c35506b201fc10182d104fd39861bb83549cbf03fc0934e5d810212941da846a9cb703ec0934e5985d2395e3848e558e9e1c6a729c0b9019207ba208c0650821394602f80e500dd081e05f80c50055081610282070d21393e03284a50821393602f80ed088601ba725c4af019939262508e47837a164a722c0e5037207ba721c0e500be1104037473f8e9e1cfa0fbc0b3018207ca0f8c1f7016a07c2720c5a51c7f128426c4e3d893e019421883ad082538ee02f849f0872104a71cc05f01d210fc0374e378d3a38d62a586ac9c671a043594e3188a21582717c2d3050138b6104827c9c5711443154e298d02389e31c86b29c4b11442b24e23896e132c0664e218d3614e43564e1f821605d2549c5310a562a4a70ec69d0d59386e27784f10055386635686730651385e17186629c2b0c641af83469c27082416782469c2315e4707c4e30ac1) (ReplayFast.packedGroup 6 0x41ae65a8e370f5a357c3d7906982ae1c62832c5930d8132d629e877f8d361ab23adc77b0eb61dfa3c0ccb9196a060462d477fa0c61dfa3adc77b010e40fc6af878100fa41943ad8157026633ba043ce21010d419e08e832aa0cb414c71b8784a0c71a7441a50618a9e142a824c07b00fe0c0c824505f8626416282ec3130655416e03d807d0339414e03d807d20a5416608b832aa09b38dc3e3478d8f1a413472a444d84d61eda224c449089a3a6282bc5af0ba14156040807d0b0e15c2829c1e90335414629e8fbca09f1144313504d80f601f473cc10f0339357e040807d0ead356618c8d578d4639e2659c4df0a5a13fa043c7d1010e32cc3bc8157103e1efc040807d0ae215cc2bb84dd09da205465bc6a3026614b42914cb38f7e0c6403d807d0f3e0674658c10f065531f62d7826b06d31144316436780f601f40cd408780f601f4043877919620da43c4836700f601fc03e8c7d10a209ac63f828f1abd31f603d807f00fa31f46ab828b1ab132c63cf8caf842a3af23abc4ed0ae50da603d807f00fa0a9c1b3c3950335021e043836702fa01ec00f801100fe01f4093879f022e313c657828d19610d9e0be807b003e004403f807d04aa049c3cf8117189e32cc1458cb0810f1efc18c834906ce0da43c4807b00fe412c3c4817d0eae0e0c040807b00e2007c008807f00fa095415581270f3e18e408b88510ffe313c65b8cb3010e112c744504b85f60a9a824c6330555411e135834aa08b00bc7bcc4911ef1410e34e83389ba701ec03e8d551902061465a4d6780fe01f46b38dc70686374a820c35f071140fe00f80bb026d40f616e8660a077138427f5039809a029281bc26b068d083e10782110d2140d6348821106b140ce07784d6a0630b040da86ee979f035406d8bcea05f0124816c0e105360292815c1c106a205ca814c0eb204f06ec066447f88fe1aca812c0eb204706f406650218a12154e2d38552a03f12b420b427d858e0a64101827c872706ec1658393070100de64d803719b94076022806e94c7186430a8a62a037183c309860b14b9406627085628bab18542ea50178b5e174a80ad007019a01f41ac501385c60e1a4e3c5ad0b66271a19ecc65028e313219ac3350ce60cf2808c28904e1403e2af84568dd30a2c374500d809e04b2374c08d0dd209c2805c5fb048d4026765808ca00f01fc16880cca00b1224052863309ad400e084817aa0031b2436c4fff81320aaa38ac2b305ce1c541384273856607ec14482729ffb12642f4840a820706fc0818136880712942014ffb83820d4416883809cd30d447344ff985463fde07080a49feb027c0cf4ff39e6a0e7a7f8c4df0a4e13fa7f7c5ad0ba13fb607e8172825704c4009812a9fd70fa42ec4fe98d1617627f3c4ed1a913f96276850a9fc7038c26b4403876a104a1fcc3f9002e100a7f0c0e301493f7e1d783fa9fbb0c4c1944fdb89da14327ecc4ed0a213f5e04f8fd582d606727e9c3090cd93f461f585129f9f0fc42ef4fcd8aee15ba7e5c52b09fd3f2634186b29f8f07a41cc4fc58782142a7e1c16b0add3f062df802a9f7f0c241cf4fbd89fe3eee33886ac9f7307642cf4fb7824a14427dac5bf0b7a00aa7d9c4ed0ad93ec6343856c860b0bcc1824faf86fa3e227d6cf5f0d753eae26184649f531b047c3c6510c9e3e1a7d3c65101993e5e0f381e1019921061718292906b14ac35647f790821fdc7cb88351f4b1a4c3594fa38d363e8630a86a89f3f0c541a54f9d85a63e6e101827e8fef3e643fb863510823e5c41a4f9980f201cc2394f9780f201dc7c24f958a623e4e34b86ac9f230bec1cb4f8f83960e6a7c6c6b706a93e2e0ea81889f1312847c3c4cf01993e162d7862c9f0713842b24f8180b61cdc7588e930dde001c11d4f7f80f6037c0664f7d875a10cc2084f7b809a028a7bcc3a7084e1bb620586ed00d13dde0de80ed1de13dd601a80d9085a01a27b9c2b7070a1bc4386836a9bcb378c28d8de49ee301040514f6f859a19a47b6c4a30cad3dae31c848c9ed3159c70f4f6781fa06dc0c781729ecb05cc0bb810b0ad93ace14481fb1d653d8e06584d49ec3004c09c4f5f8cfa1aca7aece2709a93d6e01980689eb315742c94f579d0e065402482a302623d5634a86b29ea70b2c18743b987720edc3484f51890a1aca74dc077057a3a6a7a7c7070da13a5674a823a9e9b10dc20b4f4b8c9e1aea7a4c1bb07013d1e03081c501993d162d281f49dfb018477e4f438b5a174a7a0c0cb09a53cfe33586b29e7b07241c04f3b8c621aca79cc343035a056a79bc37501993cd616581c91de5392e0e48e4a9e670a8c3594f15838a018478a4f3189561062725c2d91c953cbe25584169e5b0eb425584109e570c541a34f29893e3c82793c49f08213c9624f84d29e470c641a44f21875a10422ebc5d70d653c7e01483fc9cb30ad42f5865b1cb208ea78dcf1b0701081610282329e3b1b6c0344f1b85b21aea78cc49f08313be625680cc9d670acc75982729def00941194e6b87d218d473585d89dc3038c24380a49dbf0eb41ff471380ee0a240fd871287673b8403443b187660ec43484edd854a1aca76bc0d500720a3c7544ed381da134a75cc4e1079213f272bc05b1cad1c4e15987129d5301cc7544ea180e63be2384c0730e113a3e02d8e8e90df016c437470f81a6)) (q (ReplayFast.packedGroup 6 0x2cc673842f19c6168441684d90c2637144124be588362f942108427084a421c6748ceb0b423a525f2c05f17ca106c84887e10ab22f8a848c05f00c22f6c28e85a117c518162ca852f0c0a106c2ac841b00be2bbc74a508f8b76176a846c0192117003c096470f80ea1c3a844c73b0e15181620d880b0c0941e620d880b818a02cc6e284d88c0b181420d806510164224217842d20f22ed474a507980ca41e45d48e94a113106c0328e8519c32ee4359480b884a109c20386af108d181620d86050842421c74a460588360314059806519ce1364269842f085a338c670880b1b8a1812405c41b0c1a184c41d83f10ab51816423861910660fc4828880a8c0318143428600a10f007400786950d260ffc58e50859a56050c6b850839e7e099267cc1431af132f60328061197a33e2840c41b0ab141fe2768592a0fb106c2a8507b803a003c318862f07f941e6284855a9b8b1a946e25073818a00748394457874e115a83bc7870f3a087441d5075818202cc0fa8f00a0e718c423246ed8016000c376507182863602837c3130edd41ae31785d887af0f5c38286d8a0c70c0c1cf4f0180c2017c780504d8c6e1aca6bfc1431afd3b5676a82e88fc314cc29b87e09fbf30b40a28bee9e0332e47808bdf00c2017c78cc13d17dd3c060308cb900be2ffa65cccb9028605246534cb9997204fc67a4e958d663a1606280b309b218c42694e3588f61aca6f2c00f003618d431c82329ba705ac0cc459d83b2167265ec13f1979371603280630c9618126dfc3770735359e03280630b76180a6b2c4df0a41358608e8ff09ab70ad474746c78d8e08ea677c1f9058608ea676c50b0259323e02080dd00dd3236256841298ff032405c81f498db159c0bd46e985661ba2414c05903661bc240bc3bd0d2108fe15d823e901f0b2414d820904fd1d1e0c98fec85cb01e431181ff1d1e08ec3a3871105ca1cac32347f387ee013c2ef47cf8336067c07e817a8f9b12a41de84648ecb055c823475d8f9a1d7408e87648f9b046408b87928f97192c3e4c6a50d751f1e34c86a88f8b3c6422247c3879a1f062d785ce8f7719c427f47b78c2a1ece2e887af8cde1aaa3d6c1bb200d1ea60cd8199009202923d0c5bb0bb11e3e306878d8b5a173a3bec5db0bb2014c7ef477b811611da3b3c63f0ec316cc31346258c72027c155451587be0fbc015433180263c02038c0710fa21d9c3e780870f421a743be877b0d561ab430d860f0c2a1f043e587c90a2a01fc3e685bb06ba1a7403d85310f8e414c3b08339066e0cc4646808b097a1f0a28ac3130f1d0cc63528525010208d419885ff0d7214543128de48ef701c43e887670f9e1e8434e877b0f96183c355477b8d3a1a9435f87cd0ef638d43e3477b8aee161c3e284e31c621f0c355861b097a1f023bace9500d11dce2bb859a8ecf008405e8773048e1dd41848087017e02c41cf864b0d4a3f4c35d86310ecd1dd603887d10f42132482647738612021c03887a104be08547ee878e8ecf1694269475f9b92326c1458dce8ea70c641a34085823232ca038c753010a01c43af9055103d1d7e3c490530ef20c640ab904710a11d4e042831900e2021c040807f0f121d4c6af881f0ebe1ffc41488508ebf21443c4826b0d2a40dc1ae86b3072e18d416e879f107e0874148475380e21e240428319102a1d4c3af876710a209ac81b835d0ede212435286bd0c7a18a42d585af107e18d405f80b11fd613623b7c6a10b6619ea3b3c0710ea620c440a84bf0ece1fc23b5c6a51d091da634b835d0d791d9e29d86310ebe020403d84fd078212323b1c79f023e1de23afc08100fa13742708573103d1d4e0388789010a02fc05884d710a209ac18c80870ea61d7c16e82908ebf0e5c1ae83468ea701c442880710ffe20543c4808700f6008c008807f04d61d4c7e9862f0cd620fc20083cf1b7e0a3c647475380f601fc33487530eb70a3c646475380fe36f2226c35d206d0c862d6867a8113020403e8570810b021c040807d010a1ecc04487af1abe1eb419085770ae10c8603d807d0a4e137c2cc81cb09fe043c0cb875f02fe374a044c7b300f601f4044875f0336072c18fc5790a661662044c1570e321eca042c087010a414c3af8157089a1dea038c087207e1d6c3c687f30ec61d7c3d9876700e2021682a87ae80e31eb403d807d02ae13847c1856300e21ea40458c6d031604f40c440718926055c3a9807b00e201fc03e84c30f761edc135845518fe33b41a58085011206cc33b8321063e18a436486411d991d9e6af87af02ae113603f807d089a35823b1c75b0f1a40fc04387f30ece1d8c18c807b00fa1da40ab834b190233bc145828d069235946ad8333049235723b4c0870f1a1d9c6af8319102e1da42d3876b0a72359a3b5c35d1ab11da6043839906ba04cc82147639abe1dac3b48f550d3a021c040807f0ede1d8c41487728edf130c31a87750ede185435547678eb61e3404387f30ece203c135831900f6007c008807f069632340c181291999203e831880e8ecf418c3b34807879e173a3f9c7f3100d20a613584511b89208e1e784fc900f414c40385451c3a1eca3f9d053010201fc34a8d5f102e208c414826b1b8a114478987f290471e5c008807f0042208c119821d1b1609ac414478da0d638dc3c6506d88a238423c6c78d0ebd) (ReplayFast.packedGroup 6 0x3a6a754c0d51d511f8630587e08dd30354374478f87961e3a810c05b2061338e21e9020812300e4048460580b61812412c82519c54016071900494c7182c5315029859640a265bc4df196d1d3606d874c88b7124422d474b857e1d2a5e7c0d9179d42f63048feea0170b5c8054c6d838631b27b4c1c31ed138b61678e2c815318cc31890bb015202e405380a5214a005c23440a98c6618c485d846708ca429400b80a8a177428485980a4a173012c11950b788ce119427683af0a2142d6233846500520eec7e18282a167005400b90b184fe032c23250af8d761b0434383510add42b62f786c6a15719d42b250a982d615c2853c49d08c942960b590a38ade1a3c1ac50a1816e02e413f909f8052119284ec4af05a6033284dc5b30c593df62558f7ca13300a412350978d120d4a81ec6c1073618f481e509585f60e6a849c69b0d5141f6087832ea0e305ac65e501b823a32ca7b8c3770d793a1607180a69c0f0a247534dfd89520b4c32b46c78dda1b1a11fc1ff047d35fe30a860f13e134fe1e790169a7b185c308861b158d33e649b8a3b023e223a674c6090c2e18545324ce794be406c52c4c6d821631b2670c0dd1ee132f6276856e9887070c7f64c3d8b8600aa61dc53d0d51136e10484da987308041234c358a5a14cc29c8a948fc31a64355475d8a5614c440142e5862619ea069c06105ca1d7406987e1084a109c6a647e180c2017c5fa842317ed034e069875d05ca106c3f0842118723a52069c75d05ca034c61a87e0987301846738b32986b109c2d38061029233f23f0c06100be1d741728ad90d66106c7038cf88ebb1d7420d8559186a0b94213842119d21d742d087e0986b1d7420d855919d21d74172805f0b42147c61a841f189130ce27084fc98631c2c11d4c118b423d625ebc6950aa11f8628f8dfe8ebb1d7409f80d28ebb1d7428e82e48ebb017c57782e501a6106c06080b3027a30145eb875d0fc207d23aec10f1d2a144c3ae4bd78836017c5778d7e8fc3169428f8c4285cb1f8406982e5027e01940308d3e8fc3106c5eb8ce718221f82611c383067d307e24586b297af1f84172806508362f5c6088ce2982b0b8c1c6475d83d21d72608cd3d0d652f5e20d806519ce2ee4405c42d17511f8606987e1021e32f417247e185ca0524069460580ee07fc36442e58c0a017c032806117e6034c172805f00ca01845f985a50b4e30f428d8c3a8e131a2c288460580be019420d87e10ab230ea172c13d1805034e20d8ce101a63a1483886b281a733846748c3300ca017c06982e50b4e300a172c05f05ca169c60042e580be107c2d38c0681a73384674806500be034c4058c2a81a730546708ce90c0a019402f90711bfa30c461f806500be106c0698bd720fa1aca069c1a90836034c01d86b30186019402f801b0e1219ac319866520e6308c13f8c4118720ad460f849b0bd60b92384c0c5018602cc032805f00aa006c26a846d0c7211ec13f8c39183e124c15d870905160a346118255182141f606280b3091241f426a507180be00640078695025a2b5a6fec60519d2338428f8cf980c2017c5f8841f17ed30566708ce900ca018c02f8c17182a107c60c4ce1a0e233e42168dfd00ca3382838ccf9085a37f4619841b00ca01846a38d3d20e1024614780909a7b169c7424cf980ca33a46fe8ba908363a540328ce91bfa30cc0308d3d0b4e33e2848c62f0f4142360a18d409bfb109c210860519d2018428f8d4099d709ac70a4ce98836339c6bf4c33883630cc6758c3300ca01846748d3f9a8a10bc6a34ce99866181428d841b00ca2ed43598e0719c530ce032805f19d230ec577841b188a107c6bf8c3299d3106c69f8e07083633a469f4df9884610a46184d7f9c0e1aca671cce31bf210bc6fd4ce38856338a5f0c825176a10ac5d448258842109c2128dfc8c0b2f8430288251afd421e0ff8e8ea0ff050c6a64d7f883633ae210842519d6339c5d64ceb884a109c210841b0d66381c6fe46058c0a20945f08ceb00ca01842d2907f1afe351239ac2bb0e6941fe5f0842f0c0a209467585a500ca360403080650286351a703c0c50166121483d84d499d70194703842f1c152f86302882517c21694032806100be33ac83f908708462fcc0a28c02a10f41fc032805f187e018402f851d17ed420661f841d186d41fe059841b018a135402f8aef00ca30ec20d86b3188a41ec20f8c32a0fb003c7f08d7b8c661aca675c82500ca017c6758d7b20f330ec619841f188935ee6758d3f80ca017c69f8c31085230fa69fc05f083a108c61b4ceb88361214674c6b319cf007400786950d260ffa5f0c06500be310c61e8423189120963028be100ca017c41285a1187a312420f8ce7186920963028825084210b403285a11c1520965f088250c09339e284908c904b106c00e800f104a14241ff83fb17cb1a4c789482580c216842d38d3f028635ea405cc2f083e30a2302c80b0c0a101c83c882490171814416806500be202c5f288030a8241f461d8df919c710b47044be5a102202c06280c100ca338c703907f0a15202e302882d08362f9440185410aa2106c41680651c12202c309882497cb18145f0882d17ca019428483f1104218646718e0899cb19cc1954ce38c0a14d44164be58836031405984d297c32f94302805f00ca2f84672841b018a))) (q (q (ReplayFast.packedGroup 6 0x259c882c3cf011611d24a1c7cb088e25044a390b312d525064618817118b250c3f089409187230c3f088c4a1ef205c537821d06520c4c4cd4897912e43ce43a90ef843a3f72872c3cf1f0a11d41468d3ea18f054c04590c6902f022c23943bb8776205a86ec21d065d434e45290a6a1670f3c2385097a12e42cc85d816b1241430e25480cca1631a1c2b75097804a009c858482785ba19b23e3d05d13851e6630587c68efb1e643e9877d05fe0aa4155822b01c6028a3bec799104e09e424e8465003a009c1de877d010214542ec85e1077a08c40154fff842a0ca27e4c4f502e215ba54fc37721852a663448e60904f09a43e984470f963f244138f8515322a943f08a9e95333e1454c88bf21ea274254cc7cb0a563e147de87e12221209e3e58fc91ffe209c54c4fff9ffe426c54b4fffa13622cc87a89c49f931f544b6cfc91f0a1f844b64fc992ce426c4b24e3389be13fa41ac5271571209e565908b11692086295880d89be208a404c3b5094a11923eac96b1f0a25d23e9c16b1c651e661a590a503ed1e4e11682a88ee3425c35f41f7a1f607da3b6c31309c619ea182c63d1d2107de1a581f71f920d620fbc1f702ea009c25a846a83ef3e9422e834b0102111c87d87cb21860df435983770d0219f42b786bb0c7a0c1400790d3098607dc3c987711d222024410876d21ba1f4a3b8c1f70ee220343ea90dd104d1e4e3c9879d0f321a6441a4305860a3ffc06650d985f601bc13050c98102386c285850d075e048c01550518c2a186449d502b9c3a26fa7e2c49d08d53ede0e9859e9f43074c4414f678ab2143272ec6150c2e29a24abc017075e255a556c3f31f6d2aae2928fc495133d9c2d447ed81a61fb24abc1270a210d2e815834b013e255c5448aab02f60674806812d055e00541638284955700940138285019611aa544c0c7019243924f8c1531f3d255e1a5902b220a255a4f5c3130659255e4ab8fac93cf130406648a9803a22a24abc09f095211ac013801712420d4486c4921825a067245bc027002e04b2454c0c508d521fe0fa819a8f6f03b40cd434ba0561edc7d0834b10fe255c86d8e5d04d2111c4908f8511522554315862d0c7e16ac49189f102ae22ca454ca9b116e43bc4f9487f92ae436c72e8269088e24847c28aad0c5618b431f85ab12462aaa1a5d02b0f6e0d2c7d088a913ce09a443f835d21b1279e13489e702ae3e7a4f3c9e713f6138482848a9a0561edc1a589eb11522a24855c11f1ca93e864ab866d058e1274872495789520b4c8724955a15618b21a5d02b0f6e24841a549238d4a181a490c211050a032c23588a5877a2292108c2111f410d2e13484472192248c7c2834b124225540ab886c9247248c4ab887121df055c7c150e5850a00a42354a538a7a150452950cb8a7a150452a47b79f4a1eda55fc3e90f4128561e085d894230f043d04a0f8cf213fa4b9c0ed09b1256e2bc8598914b0ebc2ec489186ee43623dbd10520561edc35990d90cfa0dfc35d84a9098a432a3dbc269088e43641ae83770f6e22444528a0f157e3e1473d88a0914b22443db8269088e43dc33a862c91231edc134844712b51ede86c837706ba1edc54888a51cf628423dbd0d906ee111c134897306fe0d7487284a90d6a11ac8658027002e0eec1de8099025e44243db80ed0982285427090ef117e224443d869d187543be87990dd1445285650a90dd115143963e486bb0d2e43bc87251158b5a0b92877d0ef0a7a1ab2865c46b003a401a4b9c9752196432448e853d0d3a25ca889c15306a9444608f88baa21f07540c6510d8b5a18242e75105896a4412885cf5f1e9544168159104a2131a441a686bea20b11ac00e82770102131c06690fb86fe430a507ca0f1421422e26f9050941f3e14507495b9f0a2554708895aa057422c8154fcb89be3f2a4f8cf850c5627cc31f89f0a117020422f809f211644140ce856f09ea44241578203009e43ea884c2c7050a00540965105a116117422f816902ca027c8829109055d44160409104a213442417e8ee6a213006c0618284a20b080c882510786020aba882c22b21f5422e04f845d08be02040b582791fae066c2b781010d1e0d54845802b2052013c15751038a621dfa880c4070be143fe10185dea05740ac714856ea1fb0bec15750fb850a030c0155051823e3f2a795c11f20a121fe795887e9f43080c2ed497392e63e844b34e339c6615ba87cc52b0efd43de7c290f7157e14f48798e1d10f143de4e588b921eb047c82e50f38a7a43c608f84fea1df288c73d88bea1db19dc19550eb9182047c55350e9836e0332866c215065d2afe7c2862d151a22b433b90e68f6f2adc5608abf0f6e085486650e7823e0caa872cab7157626fc871c5ad21a9438611685e0a1bf14ec29e8a5e8fb7034c3ed50cf83aa061a815d0cf08ba3d7c81550d589be0b92815d0d5010240ac35f50dd823e075458850db84120b3c14250d98d821afc3528dfca1af10dc30050d5816e02d4142802502e5434e07e812ea1a30f0473341f3836e07ca867c3512185433617e82ae91231a4c45a88910c3222fa865c95b1f0a257a815c2d12056070400c80cca19325347c28950a18f047c0c550c585a61b021a5c62d0cee16bc1a58920906b20d43ce50c38d66430633e86bea17f14ec29e893ca06307542cf4e9b835a) (ReplayFast.packedGroup 6 0x447629c902aa2371a1c88b90f31286149481591199c3a43ea88bc3770d7d43ee4db89c1133e234c87d8984928718d449588f98a2223e44a1848c91f318d447c5111875e1192885ca7b2213114423851058a5e166287fc1e5073542d626e867921691f6e34d87da9287064c4a150fb85c625341c384dd0d1e0d748898e24a1ef054c7124fff9ffe17724a1c5d9128617821a5c34b0651433608790cca1e718bc7d250ed8c0617fc872c4ad0821434e06381c91ced2afe31a8abea16b32c428850b382a615923d0c63507e21e82857c35d03960e2a73cc313052b0cb473c8294a143020c0ce4e79810639e284bc31321170cac1c6810f1fdf072c0cc4fc18c36198a564c5471c3929be1718a6e957708542ee4ab78b76177246ed0a5212e18d446e4a6f83aa0e32505c28f065d253e7ee89d0925718d47f448c39186185430d8a5a91872b2430c8a669123224446148f98bb20ef47e248e18c6a1762054ca6f01521f4a45ad0ef13a121664808ab7102f43bc4df418b83aa1662054c0a9031613b47e49071098623e20c5c0a9031613b42b7816f102d062e0549071123629bc34a892b1af613b42b7815303162a0c45f8a231582253c486418b8f9623840c588591169062e276856f02a6062c0878fdb216e14947c98f4a91c32adc3f08aba8317433c0c58a0b011623827d6c5590a153d0e10e88c69d870c441954ce5a1de26e254fc9b921de23fa48dc91b14de1f4a539c35906aa0b4413f494d8a161444292810f129929be054896d8d2a3cea463c32d118e174a40bc695102e1aca4aec4ed0a163f6c1d7895780a20ff240bc377102d253e0458f8a928b16fc11385da9237251448d494d99ca1ab24a2c0a9128318bc7aa492b8c5e434a494c5bf0452176a48dc91b1252111c3188e910c7a3eb2494c0a909da41c47e488f8923702a483884ed1f92388422388f90c621f2c7d68ac70c7a1d8247cc49d12ae1192463c3c1021e1442454c4ed00a62296027851090db18bc4524827918e09fa0fbc531151d02a6054886d03ee12d4454846b0052209c328827f0c621acc3b8868321f6131c80a48279152020441386c083ef18c40fb48d5879e0f3451848cb823a13fa463c5bf21fd23162e4867a9177014c1ff48b38d321ab2451cfdd1371228610e8e1886970c441a941f783ee0d2c17f8624913300a413f4897804a09fa43bd0ed0c4d21d610e905690e3037c050486d81521f4a42fc67d0cfe17f23e9c49d08cd1df6344868d0bf902a6223877d0c6618bc31880a90f9621843e988a1114621dc43488a68fa71f2c3e9885f11362a7242fc7cb112e43dc47c886911a11f4e4a6894f122a21a44a944f98a3e319a054c77d0c6218bc31984470f96218405484f90fa622d445f88598fc222ea3e9d08b15062b2c882890c89f3231c43840a98efa18cc31888610fa621b442f86310c5e111c05488b921ca2272054c7cb0c6202a48398081088e13e4872885890c3429485a84a9215d216644c886910e913e63e5862f10b213e242fc7cb0c66111c42f886512164294134909a90bf02a4839808110be1f2c31984471f0a1f8413490a510c1217e317863310be21660b5819d10f6043c42c486d8c621f2c3178633088e21b4537487b90b642947c390ae90db21b44a390e512d521b643690e5118921b643690a504d225b240bc63120e618cc04086c10ee212a432890a101991f4e3be86310c5e18cc223887b023e1f4c40b90dd12891f4e08f88d51f0a09a4851877102a60ddc0c381d10fa521ee3e586310c5e18cc43d88b321ca23144a348c386ee1dc2459c94112d521ee31988c90c6618bc3e588c290c71cbc39b48178116111c23947db8a6a1ab23bec8170efa216c7d6865108ba020425f84c70fb6033242dc16f06fe15bc3eac6870d7d1df67d2877c8fa7047c82e88ca8efb1f4c3be87d510b621c443188b521de21ea42dcfad0c7a1f4c22387cb1d221d8445947d5902e1df43ea84471236216c08f90dd023e417446b485b90b62b2a48dcfad0c7a246a493c3130d4219ea48dce91023e422c4b3482786fa0dfc26380cc8fab2a7c3e5844709861f544968927125224ac29e87988fab29bc3ea84bf104e24f44b5860d12e1209e413853d0d5a387434c891a8fab25744b1896b12e21f540ea8fef05120e324aec6ab0d5e1a6429e895c94df230c4644a0f8bc2176c1fa8fc0941314c454649a186120e5a46ecfc908ba05ac852856f0d161a3c73183550bbe0b4424083f504fe066c46e801b0f59250e3468e628ad715ac3484921938643bc48248fb823a0cba47bc1d90719237604b892090d7283c196485b823e3ef42a084bf14b521667de853d20ba26ea413c9351232150470e48178efa26848698859102e216c43b88a121de21aa40bc77d21a62164223882711f6205c5394827953e111c41388dd102e2822413c447104d226e4da90ef11f9209e44b8e910c7a1b041ae8827070d225e537881711ed21a63508ec290b31df44d087cb128621a442c889b10c622ec45a83cf10f308747a14859888e26843e58879117242cc879885890f313e4859889710b113e645988790b661a8418982e50d5a13e419548699342111c43490b310d92686852910b2169250e3be8943088e422c08f89a1216641744d349a1823e259e82e89ca91ab417446a4945a0ba2682463c945118e)) (q (ReplayFast.packedGroup 6 0x209a2bdc10f03310fbe18982e321150f7e34d887f186a1ab2108d1570c5e41ac10883ef07be1a3c1918325040e11942b943d182d623742b843c387860f444ac887f21f225221e8c87f07860f444a98be5128e258c2708fc512e90f465f283c307a221fc2bd861b0d9e14f470e88f88f4f15dc2cb46cf8a7a1f7a30dd06d127d15ee43f89510a7a13ae70e891c89d3054c7f743d190fe43e44a543c390fe2f941e883c315162aa4293887f07862acc54589b909be0c4c27e876f0782186c55843c389d20f0c29384ea8a33090c30144eb89d20f0c27584e102fa0d0453d882f1056241471889c31fba0c4c10d82170656146436744eb8a4e2b021e1c4e909c230cc27f810f022a04842758801078641b447943c389c20f04402817d0682233c3b787ef1c4a0f0c718815300ea15dc2bd916502b61a2437c87a71ace1aec35f8199033a194c32a837f1efd1e9e42287a68fdf1fbc54048cf89c240aa402c3110626459487b89a69003138443f817d068229ec417882b120a458c1e18e3102a606bc8b2815b06220ca446786f889d713a42708c33078227441898fdd157616ac2dd867b0d422b3a274c87f152a2a948368a7687a30f442748cb509d51fbe2dd8ffe8d8b080c89044eb90fe13a471b89a889d321fc87c8a8687a32f941e8901b10fe13a4275906d0d891fae2bb86ba8e5b18bc2f046c59c6e26c2275c4e910fe38dc4cd44e990fe106c0be85c70682201440088f5152229b422889ab06261a7419583290436085c367867509d213ac31686c5051a1cb41ec84748d9f38c433d8e25035e16dc2a3c0f30d9d0f465f283d110fe42fc2a38947127a254c75c89588a8f0f445f2887f217e151c3f58e1d122d1fae3ef8eb91c3a24423efce1d12251e8e2b091350ac9151e1e8887f217e387448a43d197ca0d040be887f0a8e1f7c1e887a3149a29e41e485288f4721fc0be87a3186a13841a084ff1866045409083c9078626643f787eb11e229a47188e250af6056c37c87a78d96085c7ee47a389c22a0c51a89a70a760c4c619876f07822a0430dc5bb224d0f4629e861b07a2387429e898d07923eec27e43d18c36138429e8341186638741e883c907861e9c3d18995119a13fc7128e31022a15ec0ad86f91c32233e10b86ca8c3714f430d8e1d1339186e29e8e1d1866233c4c483c11d06268c3529091134a186c70b85970df626023efc7df14f6295c56083c922151f8e2bb87ca8fbf45a42a08a5322a628ac52288eb0fbe1f8c22883130d3a13847c1832b065238c433d80f30242085c0d785b70d9d1bee2bb91168a8f21fc37d8547148623f42a48a8b14ee2a942288473010626d4189859f03963f74195828d021e25540a981968a8f459c2a389a9159228da2a3c9830a8e262c51f831308a20ca410a9109078217842ee862f0b7629043b38a8e930738744d8898b11a2114474184710b2e26bc1e085770d4a424488b89b313060b8c7e0516793362b2451346fb94da2a544d58a39150e2a4434e84510d5a459c35546cf82b61bec36751699c3a267c4c78eb9136d459e2148470a2cb29cc00a915ea2c729ec8aa8aa922c33894560515f8332067406f80a4904f209c13f83fb802a00a41fd515d808e09828adc22f0bc12a3e51e8547151d45668378ac0a2af1a342df8a72a28304b48a051559552138454a50bfa17e24f44b1853b12a542fe8aa90bf0a8e24c28aac9350a82252a8a9c9ab0a82263a6adc5ef1ab5434e05d90d2a29f02c405f84d8a28b25341a95125a28a44928a5c07d004229ca89dcd31185a04fc66c51399a6230b40a18d72a247040c09b80c71ced250e1f891388f2f1e5c3ca912490ff44ec43f421194e608441ac48f9923a41b448b487f91f213b46af907102d6163c2c8850b0ae615645f28465101200a400e85bd14e61a24891833f10fe0df435c80cd0bba17f461c806d1e6a099247cc94311f245448a5877f229d44d60a99134a2a314e42998962a29f25d44ac906d128d45362d9863f0c51452e3bf8962a293186c3088970a28f02cc06284d6a28b030c13f5143873209541cd5141a2520d5489fc1bb033144f6052819e91f323e489dc3f121e644e61f584d0a26f0d541ab807f129944d62bb8a98a26701f403f8356a26312bc723512f816202ec0fa8366a24b2534015816782ce29ca885d10b155126160e58388929b0c8c192802a91f3449447c487f9cee0d5c05b90bb10fd24ae1ab835500fe1a2489148f991f224ac4a6898495332a6488b494d8a22043c4a6832aa25b0ddc1cc494d8cf20c4c4a6902a91f324ac31a88f8925724ac34584dd130a44b4893902aa25b440c4c251298332067406f81f4a05726e44d389d11f8b15e471849bf9f8a12324c2d12520562614288810f17ca26fa890c2c704fd26fe2bb905d137e26dc77a899e930b40ac8908377130940ae81591290a2244ae08787c6a2531f543439117130b1a2c1ae90f3130a449e1898ffe930b27044699013130940ae815912589da41c40b585110b1e15cc0878be508ca00a47618a72a2470ddc88dce7706ae446616986bca1f70efc015502b929a446c8798be522420ddc815852521f540ae88c902aa2431a3c34383550386447e2c9911d895e1af288cd0f306ee446288dd11b129939c61a98e710d21446e87989430d0e445c88d90fb8a26043c88e905d21f5) (ReplayFast.packedGroup 6 0x18fc46845b786fa44641a944eb898a12cc06642958422452c0b5858706aa29cc42d90a906fa006c4308e731352033210bc68f1365084614a8217042213ac29c8ab889d70a541088217157238744dd4217852a084410b8acb0a62084414a82170efe2b2a10bd103042d0b86041819e842f084414a82e109d6084414a890912d6085c3448aaf107e138c38c85b702a6446a275c2950422242410b8aaf09d625aa2a6c95f139513ae27187190b6e444a10bc211052a25ac10b84ed02d616e47e185730622240a22ac37707a21af40b18454852b13ac40b84eb052a0c94191868f042e1db442c85250a1a142c09283c10f2e24843c18785005615341ee88ea8f2f085c14a868f10b2149428681250a161db427583230f2e15341ee893490b321643b682170b5e13ac14a83110d1e3d0c469485989d624643b6c4eb052a258c3478217120a0c4442c44eb852a0c94191868f0eda085c27585250a1a142c092853110a22134015854907ba29a2275c2950eda13ac4a783110652087446b494f89d61db44868217052a1a3c4a744eb8eda13ac4ba4921843a405a480c30701991db6881876c90b316bc7a1476d8eda240442c88d9104e23fa42cc295062216bc10b876d0d1e24047a1891f104e25623b6c8590b5e0a5449088d90d4626dc3b688fe936f085c188868f20e205ac2b989038b1e32c4481492190b2085c2d7829506221a3c7a149038a22067424090b690b3085c65a892d12b241c42bb91510b390a5671b82951206084442c490392420a5448188d391a6267e29c8e1c9207085c2dc89b71c6e248410b82950d2a1a6c35590ef0c1618544de890309c61f2c79d85771c62267a4dbce37052a43bc4db4c3d8b8230f2490c295124238da28cc5c30a3139e60b583549c6f39e429c8e369d8b0f842884e798efe38de14a896291af387446b4a8d9dee1c6214ad1030529253e10e832f0652043c33b8a8f0a210a565468cb5129e054c14a494f8aba38dc271894e9c6f19d47624295951a32d41ac82691c6e16bc14a821d12aa236271bc90d1cf2274214accb50aba085c34a85af20ae18a414a8fdd11b10a5614a82910cf20c4c32d902b1e7640d265ac827123d2a3610b85b911fe2acc4ac821d137216bc7dd49ad83b220e60998cf48b7305ac1aa869509da41c435b8a5287df103c301436385b20b54300421787de08441b1821721f22a3222ac64f1f890d8e10b821107de32d471b89ac842f0fbc1088ab9153a085c170c3d102a605ac38c8aae842f08444b58ab912122b2c1708aaf09c216dc50f883d107220fc4e583131fba1dbc195821b042e2b1c08a86a50ed62b341719013071a0d8c1b281db2236054c22a8f828b6f287c41f883b06ba272c8098313159a1dbc56387cb1f8215dc3188e3114fd0b8650f883d107205ac4e5852709be3fc477c810f024204542db85b903321b2c0e583890b320e341b183650afa0b8437746af8a7a386461985cd0d5d422e2bb8562a06b25dc87789d29f83192c3e58f350cd92a464a390ef134d1b8e39c86e291a3415c32f8289135d172e55a8f3b14f10fbe2e583ef07a205ac46890f91582258c8aa8a878fbe270a468c5cb07a205ac1f78a91152a2a1c4d585af0d36138c172894a87df0fbc65a83ef0b960f440b5815311a2137c762c94f0b5e1c64559494f9df2422a468d03512b1172e2e58fc121f2234248cce1d1231234656089631386137c3efc5af1df1172e1f78cb507de1f7c29388d1153e3b1461985af0b96253a762ca9f09c213fc0878ef9211615e40a98fef0b3123464ac853f0af2166480c8ff1039615ee0a9857a8fbf0fbc29387de87df42ec1f78ec5043a38dc46850bb91fa428e4a9821d212f3f744da5091901a29e2845c719137140d62bc90189fff18ec3594fc58ca239d4515d0ff019925861e783cd1465240e4b0890293830f3c1e68a2a92bf0c4c658490182d60f4240bc901102e257a0b3c02502cd25864e090ef12c13f064a588f521de26aa291c6a30266137c29685770a453eee1898ef909ba231a73cc21d1cf13be61898ee29def054c0cc4eb9864a29ca741c04f1ded385e293880c9acf0764564c5330b3d2aee1ae9012951f0f042e94295843a0a52529d03514e5279e22f894c93672ab41f0894c88ab114c22a8e98936315e42cb49af8b5e18a23efc16b0fbd26a62c7845d0ae11f7e3ef83251256072c3478fc3134b15dc2cc47df8fbe29ca4d1c4a70b25267625889e69337019477c498b843a0ca23abc16b0ead260e292859c930316bc4aac31309c63b8a4a8c3cf186525261e787c0927f0b4c13f492b8332066c024812c923b032426947a78a4a1e9a48bc0cb05a6419248ac1070271244e35286bc922303b40fa88f98192135a46ec4a708cd233e1718660919715e42ce487fa2be21b6026819c904f138c2bc8e6e900b092c30148018b661a8486a47ef85c6197a3efc015004a450230dc11d1c650f7e189906687871384465421190fe2f941e1821107be254c30d896287df38dc48a4211878605ac10883d186ee24aa108cbe5078605ac43f821107be0f441f7861b8a4e05ac2cf8597039615dc0cd90a3217615c21f7c8fd14262a9c1f789b487a30f7c5f2887f078608440b58905143a2b0c1719097138508460b5862f04220f4430d868f0ae621b4367c4a708c9186e1ac835505a2)))) (q (q (q (ReplayFast.packedGroup 6 0x36f61358290997332e45ff8f1917bd364e14483869b1b0f9427785109b1701f403f8358993318bc2ed475b9b7a1d6c6c54c959b8e37341458c98992307241aa4c87990e370464a828d1b25321e6438289051e3242643cc8705163632481c1691205428e1638280923b02d448e4d999b3232641478dcca123080c141508b838205ea5f1d07f197e2f8c0a18caaa0ff30145fa814919f5301609e813f180941ee16882849b073cdc4644a918d1e1a345484c459b0641fc622416182c206640dc810c840f13d40b48207206b1b3c2b942078ada15bc2328169040d405e27184df15153ea60b2856e9f070c5481b4f439b9a36641448dc69e6f249413589749dc30134770453b91e2241429d88fc9c6f12842694def97ee147c61f4dd19a52147c6e84d9d85ae091a607ce1b0056048c28649bd81fe0404348497b862a0c4c4bd49a9812a066a490cf97019a02543e7490389ea15ba480c3731e6d218627984648f2f14b45534217842e14e40b346e9803e26f229ac52b0a6a239a14ac52b0a6a28fa10bc1670a4a0a543c3878905f21ba410b868f0a150a560b38295116a25d214ac2110a4a1e5c85182950d1e0c444dd90671c6d0a5610885250f2e12f43f684b3098a428c8a582951206240427589a902a62184271908a92030d545398d9d06b11e5e374868f1a92142c3f683c1042e2144490879e8dd31ba43cb45cb8a5a14dc52142f98a5a23f20b3c5cb0d2a059c35982f90422172c0b38f430a9e3e0c1088def1202303a7c1c1670b961a5435982f904223d0c2a787ed1f062406344821120a607a41e88377222e1af40b1839b0b160b344804f8384223d0c2a787ed181d0be617c863a9e871a5435984850a161a3c1bb8796981f414c0f483771206303c1cd83530b160c1c773497f826625fa697c1331a5d279e3478aad02d6279a48dc8dd1235059e3bf816692df182c30a896e9bdf034c70e87a49bc705ac2b94d9f8d0e142a6cec01b200d365e28f8ddc9b23242c10e897093cf1a3c6af89e70ae50d36245819c84bb02dc16582d51a0d059e2e586950d6609746c8834d02ce1a246cb41678d2a1acc1a6914b02ce0d548918d970d0e1434285818f067e38e489c4d978cca1af21a6c69504223cec359837f1b3a1a3c3448325069a26ec6cb81370b161ae42338d9e9b3b0dfc1be82110d2a1acc8a58d9d1bc614346f7818f0b52132483d8f889bdf0dfc1be821114e6006c7d74de39b3a0dfc0b38137052a1a5479d86b30d0e13bc2838d9708d21ae48b283511b3f0cfc6988def1bc6371c311813313a13676108837f22960df434a86b30a161a1c6cb84c90fda3e226cbc6650d75364612e85cb0d2a1acc31d8d971b221e5e108914b12060d4c3cb827b05a61af4343850b155a0f848924d978b961a54359863b04ba1ba46c8c68f090a142a42ccd8d1b3a188c6cf46e986fe0df4108914b10b1097610885cb0d2a1acc2a787ed067e3e0c79d8d910d1e1a2419189bb102e09fc374876b0d7e1af41ab82471e5e162c2d1866700fa119c6cb819f191e42e412e4d978d1a1a3c092850915230efc4a646e99b221a247c182110b96153c3f6834f0dd2416c54881988dd336441bf832304223e0c344881704fe1a3c4dd868d0b961a5479d833f0a9e1fb43598341024a142411986e90b16168c2338367129a0efc7a184168dd305f43e5876d0d76091c03d87890f3e199c10e86e89b23172c1088f830a9e1fb46c882112296240c2d08fa89b23240c2e582111f06153c3f6837d1f5d32161d684148dd336246c88c851b16365c0ff803b0dd13ebe25d84cf20293e0e2e582110d2a1acc31d8f830d123ebc2d086be9f7725dc30b893c9f5f1a541bf834f1d6a3c340cd4f838422172c34a86b30c76153c3f6914b0b42303a683c265203a097a607c90310c213aa44dcc0f1a0e050c6b544558c1a2b4217cc21103d20be4341868911361aca17cc21120a607a41bb8f8306a60e6c33e82f908aa006c13f4f83842207a41bb8f3f07353d0e3e58faf0ed5172e3bf85ca91af0f3c46b489b86ee0e6c33386bc8b97226c2e54ef782d624aa44dc3110d1e08444dd8e3720ce226a71bc95912ea247c2718cb58b5e3b8a548c1e10b461db24dec011025a416a4ddc5871f8526de31f91009367243c10e8976935323fc4ac8a4d043a0f3480b495182c6434a4a7c4bd0aad246617181cb0719240e1bf816306a9235e1e68a34902f0df432886bc8f0b162c36045cb8b961e1440b88fd12a223ca40bc7850b96138c46b85af102e240c4a88a909207138c77c89b491af2a944118a82902f1e142e5895312a2251a3c2c5cb052a4244545476d9f0e1aea2e5c29508da1db440b867d0b96138c34b8785121a2364469c5af05c91e1614a846d0cfa172c108914b0f0a054c0b185630aee218427590ef0f7921861be90c506a5205e40b84e30422452c3c2815302c6158c2bb86bf06fa216625e87ed09d51e16108914b06aa29cc1be837f0f09205e3b682950f07406c545476d8422452c3c1876d03d20f441bb839b02c60d4c163879784fe1e1600d84ea8f0719f43528f3b12ea23244b885b912ed1db63b682112296254c464879d09c624b461984ff079a043c49e84bf12ee0b8c3c1815302c6158c2bb84eb06fa1afa3c1c355215e06623b6c29512b1172e3528ab30b9623fc55885b98c12) (ReplayFast.packedGroup 6 0x1a4c34a8a9b0c162a823b1c10f0d2a416c3b18814a2ff22f430488c0a2fb04744b840bf8d0202fc8bdd0d30b252ede28e851b176d45e66d88d35066637528bbc1bd036e2a628bac35f070d340616e8d00937b26f4015517386ee0e5a8b8c573188615b28b7c27906b13c7e00a8f1ea2970f0423b45db845a18dc2ed502587e2142a7efc4af20493b5e19f825e9923070c64849b78c2226da1fec4010a9e0ff25f9c05700b201745f94c81870a0adc76b45b18052008400d80152289037602080dc8ad7012c7f043c58ad60d620c1c6372295002e7ef818319010016147800b000a1c2c37286d50122088c2d883c50b9d45b631a85e0a2d703f4080856ea15b01fc16991209fbf0614640445f8a5a2a8a1dfc45f077d358e03b80751ac5383624c90ac87af00d41d2846f07ae381606880689c07195c25786be9b770b4c1424417893e105a6dcd1010d7d36de07685a89aab18543e04c83990636e470185ef1c19320e6418db70bd236ea641c5ed0bd63812640cc8302fe32020c1c1831aa91c860ee87010e4130968b58fde97db2fb40a781431a4d2fb65f68145184945ae0a781431a6145a60128126a2cf008c1fe4f9588f23e528b2c9bd024d057607b815c97b705145ed51638b42071c28684f1026d456e2ae8174a2530a2c15982e6995b050c65650738bda1b1a821c4311e513f8e1d3849108153f4e05a80c909a93e5624e91109f1b004c78e4f81838e3aaa38ac1fb05121c52618c2bb18611c4e62c8c530e26315a78ec02707f93b6e0148027064e0ec2457c07705660a247444885915e07644424ed5a25206e40cc44a5808604b21dac4a5076a1062751c5eb19de1c443a1861c80133e04205800900163a3a74ac3af0d9d39ae3178fd2986318146184d538c660aa26a6c4e50d95352e2c3856e9a77161424e856c9a57036476a80689a370b5c61c4d1980a608ca68ac43904c90ef6345856f0ae60ef43674d0d91fa14fc48248f58a96151447a42f98a720be2685ce1b0a15227e295889e9a1317ec222421b84363af2680c5af22b61742416c30307351f5e23e8fe28f6317bc2f58dde8f2b0d54341835700fe1acc31c8e768f2309dc108475d836e01f40768ea28eb306dc0b9436d80ae3b6a0e6c0e900be072477840039a2a073400180610a660db40998b391d290db600185331a2a04cc68a8061039a34c419f80631a2e017c5fa80651a8a0db41898795000635343ae86bf1a960d741c7857f1a4e410c3ac874e8ebb073468a80611a620cfc59c836d018a03042c987911c421d723c8c4ed0f621e44359436d9c421e720fac0d900d1073668a8555039a1a542ac87951c421acc1b687d703ea1e44401ce6b228d1f5e09986950d661f5c062800f00be0194802882d00c601843c891471bca34045f58d111a16343463780350bda03447bc47d780c234246f291470f231994401436d87820fac41d836d03ea174a1b6c06500c616ac2d68603108d07d6031805f042a41dc17d8260839b04cc0698003018202cc031806100be07d419f8f010f2233d45f78d13021e142418981d9039a075c69587d7006a410c72a82c106da3c743934d159a2a1ef24d6c6890d0e05ac7c68fc28f2b1e5468a87d70006030405980610f7a07d419f89ac9a2b440c0014cfb842a09823c8c0610f2226b43c540c3818a030c31986568f2b000c7ca879486930c541a4475d8eba204c0308019001e04b42aa8133023a32aa416d07308f6451a3d8c0c50166352426b47958cfa018c02f800f00361e5418482610d6618cc3d8480380be0c240318261001e006c7e990e10f6318bc11947958f7a04cc03180610d4a211c3ca8803105a1ec468d482d80c601842f485ef1a31200e032806300c234523d8c0610bde17b46a947958d4a031406186568eab0fac83546ff8a4a1dfa001d1630005102609f813d180d000e00185250efe20b202ac43d0a21000e416806500c2000c29c8d448007459c19f882d0a72017c030916522ce200c5f1800f0032049c0be879517ea33ec06b80d30eaa01541c187b11a76069c16081dd0dfe1bf436d8eb70e8a01a420480029a770c4c821882c9007018402f8bf501a61d5406280c1016607d41c883951a761e5469380d922d232ac08e8031100601a47ed86db0b26352c24b9020a2d3072c0878150a2cf20b403085391a614596416869b0f2a45943d85001a00201a28b2c3130675458e09987b0a2b726bc10a915784d20aa2870c633060619b23aec75d1026149c4164f6b813e3daa7e7c63721c13dce31a8fce8123035404849298c6e24a2224c0790891395e0d38f7284db09b472b4003800608ea505ca0b07190c0618082f10199455608c84fe825301447328128a2a70ddc1cd830107a145462e08410a29708b484751418d2a155c5ce5139808601ba89ac54f0b51449e34d86aaa24b1a9432a86bc9edf3dbc360512383760b64890c0ed1d81446e13b8356a2331af416985b706ae04240ba51139c422742885c1eb22013e9e3278fa6a20f128c35d5025859a4092880c37b06f2033287bc095220d435603d80810919434e03e80810ae541e64129078a18b1a1c344810c87eb18bc1fa915a81bb037405245cb8a72172a85dc5f90d2142e60f4819ea16f13b4278817aa15f06dc0bd4f19833e066c07e900c9b9b01440964dc78376065a6e0c26b1f3d)) (q (ReplayFast.packedGroup 6 0x1b541118287051209fc62b42c58bc617b471d8c60857f31a437580d718a206e462681bd18ce147c63080d918b2032405a82bf058a31ac21b85a70cd21362375c8290e8a31540d08e4318c217b4213800905821bac62e4e438e8a315441481a11c86318c03c8e51057e31ac7268c5d1d2631348fad0e5004e04e2749c2c1066621bc2f1901e9ca310dc16248299052319c24b8c610926318c721d1ff058920a60e381bd1c851d160d0882918a2001c0dc81b7037a06ec5e5833d189e319c62e82bf00ea31ac62d824f049631a462c8c5301b20adc3a24829905206840a182bf058a035c6268c6b18b607140df81c70496093c62e8c4f18ce31a46298c59056e01d43a2c0330e8a3184213849706d91d162fd8729886e105a38dc0db01b231440038bca8dd707140e484f91899192615c8e50858b319419e814f0372314215fc2c5057e31a2162c49b092a319c0e3833c857f032405a82bf18aa0b0c2f582c5189a0cf40a18c51037a06ec6338c5d066608f4388872b0a3e19242d38c610cb21ca2162c2c3034206e462880d723ea1baa15fc05700ce068416282bf1c9a313462e81bf0372313c628807501ae1d1462d871b1d25125624c849518c2318c8ffc4371c9d47d620d8427085a31847948c5e858b0b140dd8c51028620a60228bca858b01145e582c500ea313c0db874182863142162cbcb18ba0b140d0814318b63144127824b037a31646348c5318ce036432d8033093620a41b68741084e10b43248c6118be178c71e4f9198b23a8e1278c5a9d27093c62c83851ca3196c1754e4d8376393215fc0c9016a03045e582bf058a315c62e87ad1c9b0714721d1ff18a13236256841890c70b5c25686568e6f317c1d18862800f001c022c25318b5001e63480e518aa01140038c651c861cdc630843b2406394480e8c57002e00b46298c1d03fe323239bc00718ca47d46338e4318be011462a8c69181a017c2f6841f0746125c20587371d261cd462b82d31c9a31340dc91209c9b001c63291f509f1001e7268c61008a3034072805f1d46031c28e80069c9b10e47264ea389463ddc77e8c4d0a36319a726cc55008a480c62b81ff18d238e4072901d00de314c60e8017005a323664685e30e6a1c2c36a8c5b0446096c7c840459c7231a462a8c6b18be481c0228c6508521dd4751404598d6481c6348c55008a3a8c20d85a70ab101160228e4ca40f31a432d91f09d47314c60e8ea2a40b106c2168413075a317a901c4ad01ca017c03f82d3019a3bf40de8c4d18ce146c632843b1ca2005c8725201a40203a45e5520183f608542fd8c6118d2178c06780b90066109c0348f790db2318c07786d518b20a241118c1d075e11e423251ff828631328fec14323c947ee28f91e4a3f3316c1258c52a3ef1dd46294ee980be039c06642bb856a0aec62c8ee918ad47d62d184430ab147ce2f68c68a3bf06cc0d791df189947c662c91ef84b6316a8f6c5ed047547ae16984a91bfa11940148d7b04fd0ba614482e890c717a462f8c1d083e3ff4431861ca3d3393c630508780ee421a375c5eb00021baa3bac25918b5001e7558c4c800300040038774a3cf019460686551eed479609b8c4ca3c7092c62d51e183423aaa8efc103189d1c867538385034e1c828eec095033d476e31887a8a3b312847a54a09861603a413347818a8a2822005c00b0f01341661c826697ff35cc5ff814719e932860a3814d029e3282637cc6f051a0a2463a4c6f98de0a2c68250999426221c08f892c91eb23d468650858bf612b416b9099083130a68428c28a3af14e4560853f154947561d18ffca3a7162c7a551d197922ee42f78b76a36b014c2004481809a1a4c34a84809df701440974481875e12025ddc6930d2a005477d46eb85861baa5dbd1b505592de659a8bb717692dce5b985eb0bda2eea5b9cb790bd22dca8e7c47d10114636026918ca39b0d640e08352a3973dcc34851c9884235f28e3c10902e547160749138a387074c2cc51c181ce011c03751bf8b66413a8dec63507e243527e8c54f1fa146d60088021236946ee2a7850c981b388460651b585fe08ca662c28d05163312658c1571e45310610a82a6981b1e7c3df8c0d20be1de2606c79f0f7e0c4c658905a97ab17b46204bd3a36a302a5e8cbd3181a2f441448bd4981b0a2c1468c0ca37318bc33651b784a6180a605c087181546d61bb82fb00e146ce05e80bb00e20e02651c133194546c6221806e9f230a2462c4c1d98a6173462f4c0ba2663e44038408780fe01f41ab808697a72f4c605828f1839283e31a8a0e9ee700a401383268e130fc43848f728b0b11742c2856ca35f0ab407080a2845316fc1148f72a35746ac4a951ad81ca40724b7c37712d3412403849658d2a155a3d5c96f12ca183c4b4478b8d2a1eac08e878aa3570f3c4a351a98ad2391a8d3cee50bfd469633b832894570c0451551a388fa038c24e84d4a34307a42d4519f88562eba8cec1f923370ad411d4481890210028ccc4451ef7038c2438f7aa32f10c45d75195823e22528c9c6b10cd94646458811f1529463e34a8c34a31b1a4c34a8edea3171a4c34a8a9d154e185c52151898d261a548c151878a8a1a4c34a8815099207dc3058a08a30b229c08e8872a3072a748c0caa70c122a8a550c6510cd920563498695102a183c30a8a96902b) (ReplayFast.packedGroup 6 0x1cd462e8eb706d620a4626833d03620ccc24a800086d7001c5e5842d085e317c6328f7d092a4084633423f981a001c5e580091dca0dbc630824918a608fc1b5436f85923034004874886870d0c37c436b800e2f2c019810700123de463184a723f6319a1a1c04518d6001c5e58009058608ec7738c5704fa1cd474e86d70686318424c826c8687001c5e59205000e2f2c03480351052317c19e83ad0866104a11dc2c3181a001c5e580090196123c11d826d0e923182136c4270d8d08ee003827c808b3034004810c800f47c43ba826d18d6303402f80e900120d0c24f80cd18a60114634865b05621c6c0038c510bd607e411d8e591d6e0a2438f8c570e9a0b4462e426d981a017c07480090686127c066871b05ba001c628810705ae0b4c16c8c5518ae31741c2877518a61c4c38a826d06a30ccc8f2434381d230340038c5100be0024630834306a231ac25180cd05ae0b4c16c8c5518ae317439a8eb70e3e381c8fb435198c231a432d87751c721cda1a1c0e918d2303402f80090bda17a462a8c6b05ae3b02162c3b70a2109f65e5823f9052035c628871b18b2002462d83951d6a0cf211ec17b189d07ce2138ffc834b06c48f08c4c82b704dc19e410d81de0b12083c027087631840868c4f020e123c24b849108d6319a083c36b18aa056c633843b18c220a462680090a3a3194083871b0686316406585a1183a0b34163859318d6315c2f7823f2112116a083c43b18c220a4626851d18ca056c633810d189e006400f8107034a06c46288c5d1eee168c05b80cb1c8e0de40b481f282bf07fc6ad410786de0dac62a815f18ba10ec63091f306d631540868c4f1052313402c8107004a421c7478c5703f20d447348ffb18a609f414383831d1231620afc43b18c220a4626836b18aa0ccc11e85f718d6057c8f9810706d621bc62a45f786d6315421d8c61020e17bc437836f82b6319c0868c4f004e01e463184a706dd08f60ad8c67021a313c01380cb047a01e4235cc6306df15a4235423d86d631544148c4d00b2041c3778eb7047a31ac1698eeb18ad08f621d8c61020e17bc11e436b86d60b3c62b8077020e0b2462c871b1052313402c82d518ba06c4378870d0bee31441c281b102660dba22dc10d189e10ec630855d0ad2116c63145f786d60b3c62b8077020e0b2462c871b1052313402c82d518ba06c4379873d05ae31ac065815b18ce0434627843b18c2147463285a309f2391c631855d08b513e625391a886d7056c6338829189a006400f8009094239421a1c019003e00240678ef08473178c123415f821a313c013802500ee01e462b8c6309520a140b8846a821b04341b58c6b1052313400c801f00120b34375836b18d620a4626843b18c212bc27c415b88763184414851f1899043621d8c61105231341b58c6b02b6043462a83330e8231720adcc5902b631741b58c6b1052313421d874118c1056e0af871b004a08e457b815b0bee315a11cc829189a006400f80091d25057e38d836b18d6043462a8829189a06ac21d8c61020e03c401380cb05b20b4c62e8c5706660d0c11c8af702be12442ae846b18c50dae0868c55105231340d5843b18c2041c2f7849906d61bdc62c871b0d9a0ccc7268c5c8def0dac065843b18c2043462a8829189a06ac0788009058e0b2c62b8c5d06860ccc28f851d0e96319c632870b0dee30440af436b86d620a462681330d9b10ec6308499105231340d5810700ea043462a85ef10dd0dae21d8c611052313400c801f0012033c06684a109f10436012810d06d61c6c62c82c9048d0dae086836b105231340d58075087631840838d9d18d6316c1298c69179617a43664d9d821a00946ce436b8876318401284991b3a31aa086c10d18d1056e21d8c611052313403a81ab01e2041c28e8c650a3e319c02c86f10e1a3b3437b8e5706d6056c628838302fa3a2a57bc43b18c220a46268075035603c4083851d18ca147c63380590de21c3476686f71e720d0c78b817d1cae0e0c7458c50821b054c21d8829189a006400f8009021a0b5c57b8e93891e394618580cc95ef20a421d8153021a0b5c57b85e3105231340d58075087631840838c5b04a61b345e5410da18a1df42fe868b0219393616582d118b2315c38d9086808b011462a4e4398ba401c62b4c1d9052313400c801f00123cd40778c5d1dca0ccc62a443b893e009c20882bf9052313415f8bcb086e0cf2000c00110dd0afe003843b057e314237ccea318a908e637c8eb703fe0ccc11c4af78032007c00480cf1d8120a60048eaa8e8b0d5414245f786820a12185c0ed01d20aee62881431795041e15d810718d60ae47c8410785760ac401282470ca60aec1588019003e009400480cd020e0a1462b82b318b20c2c90091f886170c2c32b4107803e0ac400c82bb004e004c0128af7129a041c123810b8bee42ea083c027003e0064009894d05760ac401281070216313412385fb18c20d543a0c51f0d72319a15dc01918aa0b0c635800909460aea375cee9019a2f2c0758740858b0b3476042bf828a3192004c00918b20afc8f78bca801331a415f8bcb000e31443a28c5503420ad406d82c50836110c21c8c6518c217b4004849718ce071c28e8c4c858b02d43a28c55056a31a415f8bcb018e38e4037901d183a005400b802d18a607e4162823b0e16))) (q (q (ReplayFast.packedGroup 6 0x136264bc37706a5324e0548fb28a83150429e88ea836706a40d98cfc937b017c02189bc9913087475e4c818002333c1458cd298e714e47d14c6f998a0002635c90b121e18244844c698d7a3f7c35f45158a7214cc52b42318c6e08c44948514988731b4621850c98cf02e406481ec98cb0f0485a46078772181a297c4f1024d148629784e30af2148262ccc59110d318e82e897c9883020c620450f9f4614942874c618a7a40ea62fcbcb127131760089166836b16ec0da45d980f60a9a118c2310bb117860878e5484633ed411885e098b7001c6f6422b844a08ac0154119a30a046408b895298b307644584c5786be3c8a62ad0511f7519e608b91550cf20caa629ccc1081233f2628cf8d0a21313e70982a692f725ec1954c4d8f9a15b2618c1531f9930968998e76983b03548944c11837a3d12103c025040d085e2e3821682cf171c0b34bcb97961daa48bc0c7122d115e24884568e8310dc3a048638bf6218a004c0ef0011205640a9188980b0c0c6a940bf817602fa5ffc02f1c091f5e24e87d68877065421d4bef888647125efc37d2231081e0098206979737147e0491786f2245a57bc0d91ef12b160a08c0490b7164442d42c5875a0b123a0c49f0e812a86682826484fb15a413e4a75809e3a02531c127025601447f249a3809e00ac806823307ca342a4cdc41f23a919ce09281231879173e2958e668a1f1aac33786730b9e0cac1e0810f0a1d25d63058a6092c31cd4130492f86be3562437ce27042120a618381e5073d1fa67f98fc68f27055c2b147758c723d523b9c69320991d4671089748dab19f479d435182323f2a18bc22706a1088616b8264822718dc17d879280b736dc26a40398e6a384c1a9400583f2016c147803900e61c2c00286e50daa1b247818221062e044c195429781160a5a3a7c0171e4d1d2e2c68f888e93155426485568e83169c76946f18de231bc639473d82660cea0a8c13302a11cee02885091cca04b2196c31506591cde6b68d130286304a39ac2d5048d07fe0ff8c308e571a74355471b86ba1b0a38ac63d0ee61b0a389d1a50ba117e62fc810b041a0c9a388c96114820f2c53a470d824a142487d46f98d4a162c32986ba8def0fa48b6417982e605e40e1856c8de7014445b83fe8de3020c6378d03051e34721dcc3b908211bae16a8f3c87f7009401483fb141e0ffa366c937125e0f3c49846c7894a193607e819a8c8f037c05345f78d4a1afa2efcf1b0d7d1626249900e8a3b066c024819889f3013c025819c892b09ac8a6446b8c663d5222dc0fd02e910ee06f80490145054608b8150800f001c69e843b0c32184c562443b9a7a10ec56644598b123ea222ac67d1c4d10ee2e38d3d08a90dbe31991da86d707243b543519f6a17721a1c2f715410cf631c82ae8617009c00b812685d3020403182d7218507de2a281f6857f02042539022820f041c64b8c890512324a15dc8c1022e25da13ec1c3134509d689d8275194e05345f74275828e05045ef426d86060e5a11fc6330c72135211ecc2517fd08ee1f38512836b18dc2ef405580aa14320d8c0e30141069616c902682b7017c2208c0e82b306146404107820e370c1468d94820f0a3c1458d8e815707046e34009859a19a4187400799ce298c6748a6a800320a4626830b047602ac6308065000206c462a82b5000e2f2c38d80570012127c0838c69181a03341698c5700ee056437790870db6178c7ba8e3d18bd056608380ab18c2019424f8009181a033416c81a518b9041e11f80ab18c209f40ad8c6318d602ac630849f0012019411f826d036a401c62b8623036231540ff823b00020ad408387350e161c4474f873b0e5609d432383410cb2135423684590aba056411e426d82b6318c03c80ab18c2127c11d8065000206c462a82b50e36002415d908704da390a15dc0ab18c208fc13ec5e3082d09b611d80010362315415a871b020e00241a8886e836b31740da81a718ce3144797876b1c8108fe05582bf18c1056e0558c61076a06c400480071796041c11f90d702b508fe05591e88477001c5e58829067a20a4626848f0156318403280071796002424a8c6b0476319c2498c63086e3a9420181430c9a3c1c628423b892a31ac4148c4d0156318400384370576479c80f40ab820e002411f80ab026e08ea11fc0071796000438d81b118aa0ad48f9826d18d108ee00081b118aa0ad40038bcb0e36313411d85e318d209b43a8849718c6319c15d85a50a3a13e4632819d1e0908ee62680010362315415a871b047631ac2f784990fee04cc437423b989a00040d88c55056a001c5e5800918d2128c2f684270fee1d443a78c6318ce0aec2d2823b18ae1cd474e86d71eea0cf462f843d08f2134a11dd0ad1bfa00743f484bf0d9d06c60d882cf18ae0b5c63580010e36001c5e58c690cb6478c6298eb3008a188c38f8c630db63e547ba8c5e8363018c0048ea518c608ec0d88c608477018c004849f047506c603180090362319c250823b981a03320d8c06318d200040038bcb0012303406684a318d617a415c91df0ea1011615982e88003316463486f90002303400485eb0bda31ac63082cd133500060008007179601840838009067a47f462d8c51072a3ad2000c04518d630340038bcb00120d0c11f8c550c020b0c11d8ee7019a315c13e82cb00ee) (ReplayFast.packedGroup 6 0xc047c7417782ae0dec0bb812b161d1da653485af11a240dc33d863d0ed1200e3bb8803149624ec1e1c5450785204e22a809f0fe9200e2e58fa28feb000c3fa47fba24e278a3fac1e90f9e02d4064858d1b71173e2e787ed948228ec3decc731485173e2e78a4714961ee652686150e5626322e7c5cf052a1e1c3de88c30d4e43e44cc87b9042a3f7449e47bd852a173c3c39127140e29a482b821513321ee618c835f1c2a315c81b826902ae23c444a878b8c72027c156465f9a02197a3c3ca5f0f0e1dfa3bbca5f0f0e424a2e7c5cf13b91aae4cb861513311a9e5028615140d1a6661a8fa28bcf15842bb87c88b9f27844f180b31f450a5614a8a271452138451689d7146a28c42d787770cf60d1618c8988852b0a54523878b146d0a5635585cf0d320a5451f87dd148611442d7862d04d6239c3f08633179628f214ac3450f9615dc27083cf1c6229a414a8c32868b13843dc86a714d229942d784510c5a3a4471283450bce19ea353c6a712e91ee61e789490f1a29823d7c4511d211a6635585cf1476297c2708a5b08a2389471885770f96296434c85b31db2426a3c3c54514bd1aae4ee89e313b627641e780b31865173e35585cf146e28fc51d84510f0e28f43528e910c7a1e9640e86ba8f0f1d9c52045cf8b9e1e943d787871496299c53586a78b5e114427083cf09fa1f047128f850d4e3b623c3c5cf0f4a1ebc1e78787149a355452447878b9e1e943d783cf0f0e44244614787879e1f043c38a688f5f296c3d78a5e8f6b000c37c86b303d226a428e819b22023fe41cd47af948e11442708e251c62054c0ab8577111e1ebc527853d18c2167c239810f0396020c0cb47af80061f9c35287c90df21afc16c8f971fa6135407187ce8f4b277c4ee89e113c618544a445cf8f4a0f3c3d785cf14d51ebe1e7910d14c2355453247a5948e296c52e8a590f3b11443b3478b904229323c3c7af100d1aae51a8a33145a185435587778d3a2622366c93d12621b342e746ff879e1e322ebc68f1bc5175652188d714bd16ae45088ea871f000c2c390551a7a034a18bd1951485034e2c386ba818b445c33e868706ee17dc36087710ada1acc448863123d5030e2c385a8816714ac4ec40659f52177a031c003062d018600190a51f8609e46ad405f8d4a17dc35d835d0c7a0d1c33b8628803b42bc0cf401b87c2142a00cc43b032a049c09581011a91003e2d989b68007003c0328019025a1e94061801d05f602cc0078003227a000c00d80c50186307c0cf40038f4a000c061401b81861e9400d800383d2000a00dc00f003a1e9417d801b0d2608cc031805f00c20e3c131406180be0184069884d16222d24199878a81a7018c02f86fe818b01943d280c3003a0c24062806300be006400785ab072a095409680d3228e45b40cf85d5200a1acc03085d706661bfe5a1814315bd175e3d2801d0b560e541c7800f00ca0064096805f01a6030c0cf80c5200a1acc5a48b1b02922b9a030c06100be2ca4586814915b1034e069801d001e019400c87a5025a030c17d80b3097a029485c45d5803a1e9418482dd0f7a1ed43dc86150cc516ae0078065003204b406980c3003a1e9417d830900c6017c00d826304663c040f4880280cb16ac069806500be267c22245ab8d2a034c3d2801d05f60c241f583e71ffd030e710800f0032049c059801d0f4a0bec05080610f0e1ddc3ce81170002022c3fd80c30fda1bdc3de90771945030e00e87a505f6003c00d82331bca3e92060c3a307a9007600e87bd0006019402f80d300c6098410a80c1088a030c40983eb1076132442985ab108d030e1ef879c81831e74069899f102604744f5401d81a61bfc001806500be11140318261003a003c25e80c108021a4c2eb40c18992019402f84450782018c13082150032003c00d869507d634643598edd19b603040938fdb0a1a329c2ea80c30fc2320c3fa881908a220da060c7a5018207a48d085871b7e1f3a423d0bd108d33ce1ae839a99b7031400e863908c921360a1813d15ad20762bb8e0e8b57007406284bd08ca1fec42686a500ca018c30086030c7a1a2c2d58cdb0ada413c40e4bfd97fa33cc0a38d6e88c715742314d938bda31ea699c6371ea9336e2bb85871dea20723d2c33f0f49210e1af8d931c2920ce31f87508bab210c2ea8832994f1a2c343806500c6180a19ec09f0679231646284fc8f4b0194030805f0032003c3d284f7025a09d465c90750b4643e43ce811d194e335c28f8cda8f4b388406988130f4a267e2a780028f4b1ef4059806100be08f403281331a5a34c428b8c111a65034e3f680d3133e1e924d4c1e5135121b6028886c9ca313b470f4e4d94ae185c5614e438b1e32f21f4c3e911c1381631f865c9b0f37c46ef851f1a6935466c38c49028635426f7c9fd0c2e278a461c8c3159639745694dc780fa43a26e2c6950a8330d45e1453b8a8214ea1d6c435008e0eb403780b90821370e27187929b6f153c2894d9d9c3614426cac3cf08ed363e206877c9b0b1a446adc4f509e600aa6a9c9d3144a0d7c4fe4d3d8d7e448c2d44d1d816a02dc2c383810d812a4e5498ac30a4e2a9a682cdef1891340e0a38d8499d316842684ce780d22ffc018800099a712a42324ccf80fe4272662c1f923d929f60e0834f238d29c65178a71079a29f2660c0b50192)) (q (ReplayFast.packedGroup 6 0x194521829514721f743f08a3d0ed62f2c1ae86331cf60844445429594861f74337829481c30384053400380063672490c003199d24060018dc691df000c6c248ed800634f2475c00314e923a60018c688457000c1154231800608c2339c0030ce5239e00191228fd3000c3f448e58006268a386c0030e190afe00182be87f7000c1fd48d7800630f246ac0031d490436001810c834b000c0d248d1800628aa462c0031f6922ce0018eee9143000c6dc488d8006342a444c003215921ee00191448603000c180486980064402433c0032215218600191208ebb000c3ae485380063e9a423c003152120ee0018900906f000c607476d80061db2275c00309d520860018fae903b000c49048198006279a409c0031f89201e001899c8ff7000c4a647f1800644da3f6c003141d1f9e00190c88f5b000c3d647e58006401a3f1c00320291ef600190288f27000c7bf478780063e5a3bbc0031f0d1da60018f888e97000c7bb472b8006392a357c0031e691ab60018ef28d53000c73a40cd800603322d5c0031c4500ae001802a86a3000c70d431786a201942d587870aa230d435490f914ae24f418b8ff08d53137c43790f9127a266418986a3118a37122d5c5ab06a230d426f882321f228d22d5c3510b551a660e8818c8a030c4c4c841679af6059a1a8c50106a2225449e85cb0cf10d4680d835110cd140603285c90dd2130c354866f0f0e1a6449e8a4d023a13842ea85008d53000c2c3887a8d33151480d8799127119be00186a50f96205c3a545c98a761fb22c2c1d1071914ee87c901b12790d16713821682ef130c059c5871a9621842b8406580ca05dc05984c30cdd02ce0328177068a18c426180b30d3214ec44a90ab127914ee61a8c0d0f3214ec34d8e670b0a172461d453b8fca14ea34cc6ad068b02cc0bb80650c621e4c26183450d5e30d43bf458589be1a6c33d831518bd0d1652f87e30fcd05de0328177068a28ec52185850cdf28e48818a428b0b161c3e58294868b1aa41a2869900ca02cc61a866f0b0a1ab652f8351111d19be3c38777209218cc33746a980061a6403281770b0e415426784bb220236e436086870ca2352c2b6875d0aae16a2337c66f0c162f2c356434582ee019434c86cd016630d43b483450b0b1ddc33785850c161cac35486ad063211343b5434582ee019434c80b30d9a30d43b4855107f218cc3598bad0baa23541e785af068a137c34d867a8ed31dfc52f46cd800641543b486b30cd6133c25d91011d8d1ab65178e1714a11aa64c48e17131d1a6634c86a901661b3418a90e7112a208444446a994be33e47e546998d521a6405985ab0d5a23c441088e48d33019435485ab0c661acc1fc8c350aa21a645d646a980ca02cc0bb85870f961e1c3b48d7b0d511da600190550b0e1a0433e84590ed91aa635486ad8d5a27fc4108a068d5b1cac1358e150d5a2662395ca31104229a2354c8f111da21a446646998baa440c4e0458591de23342d784df06323b8a29ecf650ae1019605981770b0a1a6435480650a7a15dc2c38a570d3b30d42cb453d94d614f44cc831914861a7471388f1186a137c35188c50ed11a76340867d0ada1aec34e8a688a7b000c4cc83190fe2131429e84b31b723d7434388f11a96054c8238a6880cb29ac5218a0700ca295c3958577186a16640c58ff103962254087819f1fea020c53488f104d62102395c72b13311eee001809f1fea3dac3ae819c8e570c6462b81530ade137465a8a6880cb290c03288950e561a5c1c787bd0a4a1eea3dec11f12790196503899906be01944788a690ea709ac3a940658b0e389c714867d00c91cae50389990632315c0a98d4b09ba29a42d7867a8d531aa487c8a408d3b18f434e471b8c7a1c6a354cc730b091a762238e908cdf19bc354405b8b0e016a337c66f0d3a201c4c446998b0a1a643de8a4080b70e3c02d87118d0e34ea34cc5850e561a6453587112196399a34cc6990eef28d470b8a568e5716143958a33104229aa395c5850e5605dc51a85d5221a2994352838f0a4a2032395c6150e561ab641089888b9f000c35286f91b7116ae527910314bd16163c38a3a8167278c4bc869d01661ab229ec0030cfa1a042c38585098a36e229dcbcb14a10f0e1e189e2852b1f8451e417782ee172c3bf8a4282ef1ddc3fd8177148e293449988e9148a087429e8e1882ef0a540bb85cf0eee1fec2d590bf0a7632243f1d0df149d16ae40985ab0d5f24f464488f08b571e643f186af0b551f8e49a89390fc6165a409c63114be1f9e3f388b3179629623bbc7fb0b9e05dc14a88130f261ddc5268933148a3cac4464777986a1dda3c9ce270cfa0bfc19e862504060b461428dbb05a21af23bbc4e1186613fc1e0810f10321ddc18a90e70f25206604f8f6b033a111c85948138c62297c527853d126e3cac7de888f021e027c17f819d0556200e0a982691f3d1fee14a84c302ed1e4e44a8e192126173427e477789c224f443387930aee1e643e589388b9f278c29583c39c3a25e20c3c21d0e2505de3f685cf052a061c1e18a5f18aa26640bb88f114be43bc62a417782ee278a1e1c7870c2a31541e18a4a830f173c14a87770ff6200c49e818711e221d45344187927a05de71381771ac2295a0bbc0030cfa24f43f88a4d1026225418b815702ee1afc2c6858b030e) (q (ReplayFast.packedGroup 6 0x1e4c15346ab9c061af202dc05b112a1aac44748cb9c422252457c3510a19224e47686ba91170d742fb47cd89da3f6c6a5858715111ee68f586c08f671a9446b86908d5731cc44942fd816e3d8a177c2ef05fa0332287cf490d81122e2fb87b281ef319c32b405b81ee016c032848b0d5636fc1bb91330d2a1ee4287886f234225442c584c51165143e03280f700b6122c3dc850e8d571a540f486c310de1aaa3dcc6951c4e1aac2fc86c386ee07a40f281df0d86063c54c8e6106ae1a2449086bc8d87143434389328a0307940ef8e47124205ac1ab448b81ee016c03286950d66122c4378345091224dc85c810f0a020caa245c0650d2a1acc31d805b01ee122c2fcc2fb1b7d122e07b81e90ab10a967ed850d09e20072151cc6d0545016e07b80650d2a016c71386c302461ee4152848b0d0e13b428285150bf21a1c0f28e410d7e1aec038839110d2194c62d448b80ca03dc02d86c302461ee434a86b3090a3eb2151c2a30d7d0ff68d98868854b019407b805b0d86048c3dc81250d2a389c03d8e87012e323c24586870d1613bc28283510a2a1f3415286bd0736439416685191c050a9607b8ead10d21ae425583fd05491f3628a86bb11423c3c32982a489171a54359848b1f591ee634a86b303d212240cd87cd211605ec3dc87f58b1a17da3e6c58708f63eca3dcd08b02f6031c06487b58b1a1ece32b86c08f33422c0bd858d0d7d1b0e34a86b30d863d9c34a86b30d8613b4278801d0916167200ec01d03391b0e24490b880b7016c26845f98336422c63686be891f1afc89886bc87fb090c49142a5800e3112151cfb32115016e03286950d66016c31d409b82f6066a02dc0f70136414c0f4888b00b646841cd82858b1616341bc881c81370a5403280f70d2a1acc04d86870d4a0a941fe91c51fa63c3c091800720a60a8c6a58fb30e8e12742328f5d060200a405b8285054e08542fc42a3882e0a1c0f4838302f61f3c4d482a3053e3d746b1848f094617e46a881b317e634146e880d91d1222bc15c8dca87fb414c2c5858d0d6e0c0476342a583d242e42888c8f054a0a8c78f89610735026e34a86b320a6026c092850507fa1fd42c380d31f66128c3e6853ba39611921fed05303d2064c04a82a505461ed41cd886921b2162c29d409b83d21a5435990b90332026c151839b06f642dc2888edb07f91aae4ae87568d4f416c4a645b7819a1e1c8ee459d8ab2144a2a5c5391279143e34a8ffe81ef03dc7108a0681ef03dc164ce2114d503de07b851501ee0b247d186c28593297c527854b1f7103de16480f7067e01942ce82950d4e1494032859d0f72019428786ab1302230a287c50f0d0e1a3c2788d8b0b6e04e432e863d0d761af42d281cd0479143e286850f021e1bae82e89988d4f3e8c5348a4d130226622cec4ed13750b26710893c81ef03dc89780f705921bac3cc85150d4e15dc3d9859d1c991ece30a8a5503b2269452a4799949e280c0ec8a4f14be152c4d246eb81ee145437580f700ca1e64087909313c6395449e47999fb6424c5038a5711962932375c0f70ab11b0e5038fb914ad17e63d98a6b217a29922d1c975127914ee10682470e6a0b5c36140ab8bbe02ac35f42c981ee019419f853b059213c427785150ab204e469880f70a2a15646f5853b0d7643946cb453b8d4a14542ac8c5a8593019434a82c90246049407b853b00560834475833f0217098c085825e8a771a5476d8fac859303dc7b3806484bb098c8e0825e8217039c03740f780ca1a5414a825d0b16042c0878123024a303437580f7000e315435286730d7a0b243018ec307710b2634a824306a217e2110cf73077103de032810b181a1bac12e85870b1a048c0bd8137024a162c0be833f1baa34d46b4805912fe03dc29d80b7224a01bc7978c2f1bbe08846fa84990b46384c1648dc91b9e036474d45a3a2f236c43d8899284430b34110453b8f0e35d41c28dcf1dd2050c617410b84ba019419f8f8102161a1c352850d000e168c3cc410b80ca1bac19f825d181a3e0429d86bd0216449416b82d3000e45e46e48979132a09ac466410b8dd61af4032825d067e3e0429d858d0b0e162c3c380cd0f32001c085868b09e213bc0cf90ed0126090c015410b819a1a5428685111db63df428c8d191312042c2fc9003002639cc1fe498984be3ba4131479999ba34d409e8d748a7716342c3858b1eaa262482d853b0d0e1af416b82d313191bae19f825d0b1a1bac1c080b70f31181e345868f0c0d263634a8f550a761a2c34784ef216e06640ce85a31dba026c10988369313416c40e4975843a23c212ec25d0bee1b04003901f067e37c46ef851f1a6a3aac787810303c206624a4cd75185e050c69a425d80ca1a54359894904b925363c38eed0199097619f825c929307040dd8fd30912066a12ec25d07011e661658d068b93070489f453b8a1a14442d1819f0332122c0268f1d02f50a567108a5e80cb14ec5218065052a0ddc2e4876b147a28ec2e58798927703b40f74785861a1e1249cc37722660e6c87f893903be26b442986bc92730ddc899839b21fe077c4299065126b128436047858d52214c3c2493386ee447c88b4931860e22ca445d1a1062e162c3f0c0b709a91f767b48175064a39c2356c1eb01990c5e8d0858d0d5903162c380c4852b0c5c5008a3b0b92) (ReplayFast.packedGroup 6 0x32361bd81728f6b031c064837b0f69306e54a83cf14f5007600e8c1b10fd31ce71c826098db3d4c360499587d626522eac3cd0ba930c66188aca98d312a435d4c6183aa15e48824c5f8a5a2a7262dc8fd14ee022c4534c598b0e0182627cc4f04c1296e123873514b531561af88da906b20d454e4c53921a1f044844c519c5e3a3435e4c4d87da3f62622c1c30d7d30f62c88fa8987731bc66149c9888a07e402d43ff8046435425f83fe90bb076442e460f9392183c4e2440d9afe103260dc04d183521760e8885c9823304462c4c37986a156c5f1440388063cbc7d94c33818e09fc8e64be794d228d42288a4c9473436c51c429381160a4a5e8c45901991e5e29c8796952f10846a349e784860982412c6f1027e2f4223dc6b30b4211ec2b64409904a10245f34613879a2a5c30989e6941328240374c3193ea09ac4844c1b9836007260fcded1aea051469a4c1b814a02d40bd4a61954a29844f4465f8c12197a187c2cd061d2a5e3098619152d305e8d782a8879b305c54e83c9079a29fa60bc3cb079a29da608c1d303a22872607c13313a5230e31188c297e7031c05a830e9357055c4d54bdf8c12242a230c58f08c12f562998ac2976f128c8194b499212185c48741298a1204a2412cc53029232b20fcd079104a37e40fc45358a6a150c47e4b0f9afa423461b4aa188ce23747a5440988122fda517c869145d09b613690628a2b14dc28a4a9b9b5a051c6894a91952217ac2f68de0952336a42f48db295132a2460b85e9183515d68d68fbe88c311842ba426da09209b2544c5eb17a929f605b80c703dd1b1635984eb0c750a6614c86c48be316cc31f85f094eb1cd41cb41f9904a4202002c1f9000a466a538c51f1bc129b609989ca94d73ab47c086be94cf04cc4e14a6184d623f252fc0ed09ad267e16686568e1337846d985ed1be90a8e1f5899e8007000c384422989e20a8a001d1bd07e218d46c689bf0096000c11481b094bb009c0b94a4989da29241d7857294b70b5c35e43bd82d60ef252cc63300fe01ec5db82aa8a6314c45364a5781e607fa0c5c18b1862433a52ac4e3124d29463ee8690949f161c3e44a4b87e23f6249bc02905fe08ac3198936949313b481a8cbc91bf074c46f4a19840e3bda4cbc125024623120b0c0950199041609c8eab020a0582441c88303a23e8450c416d803e05b21fec37707f90186044806087f700841fd47ed87c61fb23eec6890fb9141e2838996948f03b46084207804e081a1f1c5bd07c51c362778ec48a0b141438640f981f23532522c0572001056e023815a9483031c5ef4a3f884e41ca1fdc01507f51c8606d872088bf14e422f42c38586383243dd13310f5003e34f800e915b3f4c755488391060764456489f8a62227a303c6870c0d28f600b809d00a226fa51dcdff1c16108462444a792f211940648fed094d1f7634787dd1a9528e66dd8600946f0ec44fbc051080127ce3c381988fc71a943f149758f960de43a548d7a146097a3f1c8d712e919361bf837d0fc5182e1bf8c910bed17060f4864d217110364fb860b13e5084e121821287b70df489243bf8b8210341ed84f3077d09e61508ff6842709e4109438f8d4a0e3a519c3770bed1516298854491cf18d4473494b8a6214ac4a5400d801a1cc41ec49cd9392182c4e64a318aee3bd2517cf6f073528b62509106941f153c60686a5112616342d58655224a0b5450786010d16410c8304a2b8a562a6a514cc0d0d0e14641a84a278c6619b2507c60121ae17fc8218d9e940b049c01583dd00051fc60b787f10ae21a3c64847f182de15ca0b6c027002621ec3f8827702da0332333c33f15410dbe05a837b03be0dbc1cd81c30cce1b02501c32506fe05b41ad49ab8632411a2a2c545135520264048f95088907de0fb860b0f0128060b88eb893ff0c24133826518720b541cb49eb881e164a49cc91d10c10c0e181893893cf0f2453849b78d0a26da4f0c343048d277e4bc8fda8fbb161c53e86be8cdf1a941bb83d1018a445c35e81c30fb912ae352864b0ed61f2c2c684ab05aa19bc1c049dd8f3205942c385de93b708541e08ab693b304ac00049d79dc242e23a7c74f00dd27060f48210936f1a2c2c38c4d01a523866468f310d750f8e1f188e093470c040f5839a933b0fac2a78c0d132a2674285499f8a9e41844ca899d89de13c44ccc22f044e00aa4cbc1011b9926562ee868b0a15264e05b80cb09ad26460e88884931f0fdc46248e787e23fa4812426da1c2239c13644b5898e12d4066498d87ba20da4c4c21d1ad525fe00980a4894f32f4253897989da45c24bac3510d21258634a84ed0d2125760ab8e2492a312e426680cc926f09e41544933899e0332255c6010bfe12ac8a8492380a64572102c4ed04090ee624f83b89197072406648a98caa194c06642058d2a22a410247e9813e066a2d1c2fb1d8d152e0f490530fd246821e1cf8d00050a5670f817508b631420b3c45109c6055c2b2406588d6084202dc06502ce016c34a82951af638842d1893d022e0cba0b3c9231196019402d8695052a059c34a8d7b0a9614e487788f082cf35ec0b389330785248e4cc8539124524ce4998c890efe24f2499c77f11e1248e3bf899882a3074c299815091db045c72a405b85920a5402d8c73127a233682f8998911f001c0998d348f27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e41788a210c5a43cc4858ac7043a0e240e5907d1ba5001619e8a8115462b1c0028ad10c5a364419486770ba60f2c2648a64800b0cf45408aa3158e0bc45108387159e1144748865b08e61c4c4e78a4b000a0c4c19b4aa385e2288434990f315a2404c826890a867b0bc45108aa315a2404c4858389070e072c16e8ff5219a0cf2551c62d21e625b45638aa31b2245f4197484985e228844b88849139e263e1af881390260e22424c8bd11da25c2416c35d0d7e1af42bb863d0b360e143304813839615ea316c46b1c950bc631689f906ee263c17890e105e2263c4168971139e2124409905f1179204e0ef881291a309dc155416d82da03340ba911a85e325c46948df30c5a27e44c788d1016e032c13b82f10c4a3b1c26b48d19be618b44fc88d10192058c1aa86890cae1af2468cdf3131e212444888d09be718b41bb89f88c5b263c3b98acf158e16bc4e783191be618b426f8aa29be7292c33d462d958e2b3c3168ab112e2231e2d78955139d18b64c78ac70eea25c456784ed1be6111c54085af139e0c644c7862d04d2231c23982150106412a6f9c4ed0ada15dc2c38abd1ad714cc2cb4d37822e22f24c7c971131e34a645e905f139d263e4b8890b1a6e242c4e78d291ad637cc55189cf0d260c4c4248fdd20ba085408790b91aae0d743598ec71ff2004c026898f0bb935ae6b58e4b954625c46f9c3df139d35ae48589711ad62af44e78acf042227e41358f9f02a64174087801d033214940e5859e9ad7242c4b88d37939e2f94694d0ef158d2a362bc859903962a32115d0fd116e08aa691cbe5042e2b1a538cdf314e234da637ce210231301643e811f1369232e2c386810cfa15bc06986bf03820b6427546e3874a11bc2c486e3011d1bc625088ca8c8f14246e645f387d635aa19acde512d5037e4a991ab1ccd012e19f8e211c26093c12583350be623241cd8e57009604ec378404b849e0cd42f98c050736037c72b879f123e384c637864710e2012c00a8e4b048e379416b84bb14f931be4b886a1046a06441ab892506320cea412c825187731bc61d4d11802a45a2602c5f3066a093c125839b1c26232448f813b0266344469182891a5117ce4b8891f0d42384c1258235180a044c725875112ee16b46f2863f0be50cd61ae891f046a0cd472bc133123d392e710896a8c4338843104e0b9c42274a651c00719b928fe70588c8913f07a47638e6903351f362c384ed1fb61f347e48fc314c5151644f8ca28a7f15144da853f1385286e24b8a3e8ddf017403c84910ddd1b1e363819e910b22144c881d3143500767ed850d0a2613c400e4d7984220a0227cc145028e301a101c4f90405300e6bc841f085a300a101c2030465333e04184728cbf18fc32f4ca1843a247a110c22108212fa62a7823a947f036415a8a3e97c700c47bc4bdd869e400a5edcedd199d2b165f18ca117b62b140a58be897b732845ed8bdc9af335e42138c009867183408343bb8776429a539cc3302ea29ca723c0b71e8138be5238892858b0b1420a48d7a122235a711c025002608ca70ecda9092e36ba70dc5250a9630d270cc22b054d3596134914c8fdb2b2c66d8766814315e46b2404b8142004c02587ec876f3cbc1da8415076e15b21f1c62f128a0fd41f1802a9a3316cc3144c81823204ac640498f931e265a452c2331a3222921c5c2dd07153836551811f1179382e47e811f10c9332e091819e98df0004637828f1995380e74b819e858b0c2c1624dff822e21925efcbdf121d37e654a81d3114d1c36185870c9beb04941f68510989b049462647c38c1a1f0a6f5c01b106e0fcc09285129bcb25dc30489709bc3012c0d84dd59c9e3ca42464dcb92c614fc4a94dc78b8600aa298c5ab0aad14ae29585309a93013c119498d80fe01ec15545d980fe1762446c98d111914be6a4852f047536e67658bfe9b3f093c2ff4c69857e31a26cec58f0ca61f226cbc0fb1255294682981e9098a173c2598a2e850b0bec0f4905323423b1c0618dbf050915ee72a857b0691268e76e8f1892ff35544bf817a926f16b44934933804e05d23d6c69509da26dc52847938f5a1e4a356c30705ea2f4c06644cf98161ab41cd44bb899e12ec1fe86c10b4a0e6a2e1c021126d084e2e1821280c70054031446189e6118200dc4ef0035141603e89328a0312bc28040f98246141202cc05901f125d64ba876a8fc71a543f140b18162268a409c64f1025084e191821293230e0c4c84317a0a60c5a00cc0490031018e010806282b70f740ad4a5d94ba429a6c2cf33013535fe32b8e03095212bc7d84d3ba1621aea5e8d0531a762f426b7cf73077535ae4cb85dc9ac73db435d4d5b89be3bfa4cbc68b132e1442253c9df1fb63f941d784a692ff25fc04d4d5583d21ea269ecd3d1fb1026e0f485c101351ab60f186ac84531a1c1144d518b22214a6a6c5a71ae934f618584a69a1716340664d058b220332680c1c3019933e653b808b11f923e605a88f88f6f02543db48ef8b422722462c8c511dd27ae11d914f06a124d632589ea9123128c49a427d84fa224266dca7f155e11445654ccf89f2457a13cc04b04f127ae35287c90d7a17f40e489ea841f083c1684cc386f2449265aca7b0a4e29da525c6a30d3e273a001ca4b000532b655c88b903aa287a653c08b14f1328e4588527114d) (ReplayFast.packedGroup 6 0x46c2b2c5f31385046e458905f138504462a781cb0222046c2fc8c108237138c8958ff5033229ec0a991608223153c271882f1056072c4f78315111e1dd453d832b021e044408b88b1023615940cc81fb13e1159618a832b021e0a1c2bd819902a63e7c7128565057a3b22447cebd13dd21264ad89628e631cc44a34845908a417c4ad89c2908b256c45848039df2270a3fbc9591156417c4dc4099813223622f9c54f10623f7487782150be62ae23f8c11711611f3651684d68f73323c757819a8f573b6c4ab401d8a2600744eb82108f1731047c5404f87d63f442a7804f00ad1cc677a87508b7f04ec756839a8ad3155c06144c794ba3d92246c40714d1117608c8cd687ff38843a88ebd13f50fd6602891e872b0e5419f42778e5a38e4133417186ea0e6a044c025140100460448631002205c40b586b30d06398a0b8c27708ba022487980110c620ecc7aa817084ef004404490f3076602a464981718c6212fc45d8de109190046008869319321cb41fa868b0d1a1a142df90d3118a05c47ca8572802318c41a1885b096a00446af83fe813332844e54089898e18c435990f314b21fc4044827705fe1a0c52c863105560d4c04c872b0cd9131e044845d8c6215a422e86b30d0632441aa8359098e1f9213bc277096902260548fc9011215b434084f30e6202746e34741986a3362398c7f10c623cfc46884b48baf175c1ac471383d6078c66186f901991ab62c686ac8e130c2438441059e1e2454082470992ea0e7a376c11913b102be0cd851d01c602ba371c6bb12fe1a663438bd08cef03743634589991e1b1a1b9c27706e60d5a2c2c04901fa064c0934541880e2252297c09f0b0a1e2a1d9c029002e08ca19ac7ab066909ce06c827300660eca257ce211529023e0818f81011d124e3c3843b8b0e034c16c86be856315542a04279801a1ec438441af816e0b348d341918b4a38da057c489047e3f82047c9150add01d64a58dca80bb12bc066404181f61292006c6991ada010460987310d3235b433b85a7001a07bc78281b91b5e344c02e84370a3e36a202ec6991ada19dc2d3800d03de2db46608f3b123900360be86991ada169c0068c8b0082304c01780d116da01740c78d5d19c6369c8418075083610dc5ff8db104ca36a436b86d907461ccc3728ffd011e36cc2368bb680eb00346458041182600bc06886771c7e13646d7849d0dc5017634c8d6d00821ee460940418d3235b471c804108862fbc2d3859d0ab5010634c8d6d008216946d78dad00ba36b434c8d6d0cee47140378cc900260504389405d8872145c6d440419c72010466491c5087236a402e8c351b59017634c8d6d1b5a3f9472485171b5d015e09581270202142a020c10f0d3235b46d681411a26391400681030339003600684890f99003605786991ada015c0ca8cc90cee2db40068c13029a00c46d687411b52010426984d1093a128c79f8dab1b6636c46d185e915ed0106006804104f2098a020c6991ada015c0ca8cc9001a304c0a68dad0e8236a421e8da7074636c420d813f1a263e0470e81911aba06bc0dc803100ea03cc03d8da301b229141b686ed05622184548400d815e1a646b680570322357403a8195199203cc33b8c8f008238e406e841b088610e46d385131b5a36c46d484fb028201741d18d13001a3b546d1826d09ae2a4c251865b1b6502be34c8d6d00ae0654664819116da169c78686b31b5a2f6c0a68c1300823fe412f40578d3235b433b852f1826015c0f785a71b5a2a6c0a687f71991015e2978c1300ae3dec6d386991ada06840db81bd037606e46ae8daf1b4a344c03a813f19923d5c21d8da308da11f406c82b71b560e9424980af0b1114be34c8d6d191e01046708443097a36b4297812b1c8a33240a08d12835f06bc7c08dae8fef01240ca8e5a8f9b2db435947b9999204fc09d8d128e6f03ec32347319b5a2a6c0a68f1119911b8639886e08e2704d468946998d32304c3898d13028a04f46d68bef1991003612b902d1b12368401f85cd03f60032389c69918263c3c664814b1b5a19dc09c801323611b8e3718daa8dc31b845ff469980ce072c0a48cc91e1e1cda33bc0e901de0992316cb250d651616401819c8a8f13742b99016875743ac4bb42f19c42288c4e8835f13f500164b882f1000a383482e89ce85e307f44b882f115621dcc56788c7158d0d9613b865685e30bc45108005117a0d941d585251fb63f943e6810f157a433c0a98a4887570d940fe884913f21a546bd8005117a0bc4510858520622af42a783ab0ee63ab42a389ce8b0b00141788a21117a1f348188abc8a8f0cfc44743ab8d2a1f742c383530f723eca1b2c77503fb0bc4510890b03fa0b8c5688971000a22f41b283ab0986264419e43ab921625c41788a2106ca001445e8a8101161a621b2c0051a6d0cf6505818c83fb0bc451080050b0a22f2002c2f1000a2af46b38a20800b25c4002833d15620d74271884913f2273c52581fd06aa054c1b2884913f22b3c6918e2515010d963b98acf11a62b1a0fec00505e228844e7836506ba292c19e8ab109c621240be88450fee1a2435f857706260b94195856107560ca42b181fd007a151a19ec35d109227e473c868f137500161788a21109227e40028ab102d60cf4568901312160e240e5851d18b10cf60028ab11092)) (q (ReplayFast.packedGroup 6 0x2f9406781190366034c87888fc836713fc4a940d381a60cb410e90f11539034e87889e8819f220444388c110e622fc45c886505c608746de40b3815605dc2c380a90bee0d7452786550df21a943e5807320aa02cc3d681c11ff6388406685df01de3f240d9856d0d0213cc0718e190d8a266406780d3187506ce05486f90b0e02cc2fb86a5015601cc0e085df1c423fec3d689b70fba05dc1e28119067e2c62055c17701521a9482a86f90926374c0398587036606dc23e80aa836f02a40bb8a4f0caa161c2fb86f920aa02cc0e0894c836702a482a8587149e19542fb838f1f6615c40e0853082ef05dc054838f0d4a06cc340868f09da253c1dd41778b0e45ac05486a500e63ecc2b88177025506ce0548a4f0caa161c2fb86a500e641546a581c10bbe13ac4dd81b282ef05ac4ee40cf91b2232447e90f510c9030e46c8c5511c502a603980cf0152030c2c3833f02ee110c0478cb882ef155c7d98f951fb1034e84c90130755033e05480c3019e130c25980d30d0e19f423d40d38876195c06940cf819e06dc06984a302ee02ca0dbc5870d0e15b40d9c30b214d05de2c386bf0876034c0e085050cad033e05480c317de01cc2c380cf0d0e19f44d6856d08b2127423d8f5f08ca05dc0db8d1d036643cc26a41b78b0e1a1c2b6849d08b2415435a87770fc235fa0d9c0730b0e1b0468e838105960b5411f83b304c105de89a88b682e72bcc0afcbb908422eba067c5870d7e01cc06781c102d6177a067c0d3094610ec2c381771ac502a682a85870152033c0f3818f1a9615c4343843b18d2124a067c0a90b0e45ac2d38a62818b03448048ce6815b232408e88fc815301cc0568e210b0e001406281bb02be034c06786870ada02a41da838105aa0cfc3d8800c82bf03140dd8073015a415432782d910a61ef40728666819f01cc2c380d30d0e15b46a583b502060cfc53840c5815a41542c386bf0d821a1c32786510ada352c3c380a90eb2009c7d540ad815a01cc2c380c50d7e1b04343863d0ada352c22383b5020606dc07682e91c4200142d3833f019e00342f68cd71a5a05046ee40cf9c4200148bc9113138e189a062c0c502be02dc07280ce82bf06ec03990550b0e057c0d282d9095205cc1c0415f837602b4062815f05aa0df42c38073067e034c3438d4b020615b41da825f04f2361c10a8005066a3af4206415f8b0e034c3438d4b00e641540af80cc818b01cc82a80eb018a0e4c0dd87bd0366034c4d681ec836706ec0398587095205ce85481ec818b03ac2c386bf0d821a1c166856d0952031207bc30f18d902b687980730b0e02b42b8856d036e1a1c2ef843b01a605ac07b40ad8b0e02b403986c101a61a1c6a58e21000a0ed419f815f02e6039448082d504f105ce03980ad01a61a1c6a5833f0206169c13a415f8196319c0b5850e815b43cc25480ad0cad033e0398666818b41542c38901034a1f546a540ad895202dc21d86871a9601cc34280c70c7a111c5f29111015a05ac0f640ad9c4200142ee82150ec20ffa039c1730b0e01cc0f480c503c614f482a88670d7e1a1c6a58759004e119433e8e3480e705cc0568587018a01cc0678d3b0d820dec1fe84c5098d033e0398173018a161c06780b5098a131c05940cf819e05cc05683fd0735033e2c390550cd203bc08685cf0f6901ce2c380731d8e1afc36082cd01de1a62039c6cd018605cc0568587018a41541bd83fd06f2253406784c5099603bc07480e3136e3b3c39d83010806293c0698569076e19f427b846505021b1401483a10e6a171c2ee821500e6057c2c184f500d21b6438283d91c0237ec1618db482bf38840fe815f1d7a25dc8a4893c82bf278c30889fc80e701cc7108a8903f901ce6248c3f184e312c5ec8c21183206cc24b807302bd160e2c18143152e2c3a2c1d1c91b0113d601780351939100e1808173015a0ff426584c5136e031435a8569111e2582180c0ad02e60ff426580c30b0e3ecc2ab4173815a161c06280cb0172032424e84b309461b8c29e40ad8b0e031441780ad09ea15b424e8172845738840024173815a41544198172815b20bc3b982870b0e0e0c82a85950aba05f414281e90d9a0594398837909d616ac02d8711129a0c044348bef0206033c39d822b0d4a155c2018007147606cc05681dd0a7736046be8421180d02b638186fd0e461cfc2c18dd1015a0b9a115c587109215b482a882f02ca1cc41bc80c50e2225343a384eb136e240c29d86b10d2a08aa447cf7308c9212682a8587105e05943988379018a1c444a683010e8e16ac36681e912061a0434384ed0442268c0968d63054e005451c47118e2228b2419c8cb1c4d05ce2c380c5105e13d42b68465004e05cc3ac80b50b9e28ba27ac68709ea323435f482f8b0e352c2b88d3b09e638a466947319d8e224418045f38e6225622b2c83312ed0446088854f155215940e988ab03b2285c0e589590be617e44f682fb19e615ea2f9c95911fe17cc75e882f13d917ce4ac8215043a17cc55745658222153c2928564908b416445545658b3e2aa2088c54f0222223c27189631a662ae45438ac0822314942a7811110922114292854f02222124447854f0aca2412447c52512b604462a785250222258c2bc859712c5044629289b1022120be2a782108be70fac2ee8367132d04462a78111120a) (ReplayFast.packedGroup 6 0x2f9465345d98b7a38844dc85d90bbf170c1ef8a8a8bb3085475e89ec8baf439c54545c3822226522dec5bd1c422aba2dece21153d161e71089588b07160c146828f16f5160e5aa828b16ad15d61cd833e8ad324ac09541b9837222222a5ce83201914f621b91f48a7704cc70541f7952607dc0bb8609000914d68348aae8a1f04343604507998636740664375894234020b8c0c706ea058c0b8819903361e54817835689ff07a427f89fd03fa141c89a8f550a1e03240b180ae8a1f13fc4fe905303d2143a27fc53106ba13fa298c1e9073603bc82985cf112228ba287c3770d8204346df4507954e047455391a10a4a40ec0398ab489ff35644e944f980e62ae20b6d13302d90a0e1088d790506032c84f44a58baa2c7222ecab7000910d67e9809a875b251c439808b11910e7e1ff8145029e2fe21ceca7d0e95027e3ba812b013e3c62180c12b0d2a459203bce2100ed01e62a7888c80ef01e403b884f1f0a20f45f28f990ff909de1ab837d019909b61808fd884bf38842ea403792d21c2401b89fe825312e41fe403784da00dc03684b907fa268201bc22b0aea323c136839d06120e0c13b825f006e04a471084350eb630c430689e304d629a2094cdcf193637243af8c1d0e3a1b946cd8e211212024478188c911e211b40be8117079633740948dd8873b136c46b432792f602ca122c7c70165082e44e8a0d03aa29ea0f1c33f03e235d40efce21182106f643d893306ad049e31c8a3c803f008400f8126825b00ac3fd916e824f00ac8978126820f13e427f4101860e43fa07fc6090cb9018e0ef839a806f094c01b806304a20e7c606897480c700dc07f825104a6093403182451c722adc28981010a960e7c6378cd919aa33740f18c0d0852201c02d4101873e144c08385130f76416c0ef8d79100e323c61a8c871c420402083cc6f0e81018e01b80ff04a2094c12682450486018c083854b025a38840de412da0b604b20dec0dd186a33646cc80ac820f041c01b824301fe094c0ad8c6f181a04b20adcb190d65041e126825104a603fc01b82450486018c31d8e39156d018e03185d9072e0e7c41485c90f26128c3a587c880c733841cb82a722e641ea01bc0ff04a2094c1268e1302b6009403180371e160a9c089839f19c204d42a581bd04ea041a0deccd9186a38e4289410799ba37b40a08d3480c7094c08340379c42018c0ad80151c2603fc1288253049a0e0c0de820b006e08ec1938cdd19a23334663828918d50c9e13a80ad1b36373c1448dc8806f323c00380371945082e25f8a08837b018c70980ff04a2094c126838301ba06f401b8275020f082c4d04037820e326c6e78dc9006e232415981171d51082e0ad8241004200541298fbf01ca06ec4a8806e837b30ec1dd905d1191018e0ad82410042005470980ff04a2094c12680631c420e5c1cf83ad000a06ec07280cd00de26540de8e1b023211742518cdd0bd2337a0deccd91e8602b20adc25104a629d2080c0ad020104c66ff88c8825b144c02388ae80bb06f402e410191ea336207fc25104a60e7c07f804304a2093407281310d0e0404283812d024e3f9427781df02b600ac12080cd0946392435d413184a2094c07280ff008609340ad820b026212940ef802514ea091406686a51459082e71c850a83833884487415b9816362c2ec91b281ff010c12882530d1e082c07f812d064e049c67687e70eae056c7578c0d1119056e02180ff025a049c1ce83670382056c3dc45058a26010c02b450190760d5227fcbf7029e33f2263c67720fd121624284d089271ef4474447d854e436c130447b8b36165c0e58525033e144c22cc083229510d6478860d121109d6003810f066a047421d81171c4211f423d8275086a14040cc81031b6e153c71c8ac4886b001430484ff000a182421d800708b246ec27687ec84eb043c19a811d022e3884002847b04ea10d43048a6c886b043c19a8117023a11ec7108c0f04eb001c21d847d000a0cd424983130d4204ec26385011b6e153c0f4833f04ea10d469685ed067514065648ac2898f001435083350626182426384ff95922ae2263c005000e10ec09d91bb1b6e153c0f484dd067e09d421a867b0bca34b2249c9cb000a18244e9447f88fe185409989cc88ff04cc307447b866a047421d810f029604f40a48e21000e001423d800708fe13b402a447f8222001a23dc50d0a2624545fa8d3104a611ea23ed17f117111ee5fa8d17086a17b46a24459800e2fa421dce212305103630a80048807063c09543ff9812340c67f43d990ba237c42b43c599ee300409f8cba8777388446c417f869205fc72a4393905a0e1a1c7c16b0bad0e067108788865b0acc0fd901080af015c289430f980614ea180c4ed0eae3f0c74a8fd704210ba63408606835701cc3cc419181da06420aec1ab02b90a0634d8a4a847f00942e14213844a084a031c02500c507f67108976838307045ee41ed93d614320dbc41b0c2506ce0f4850082ef1e0441a40d3883614d2058c0b50161033e50382e311e102ce71089628157104c64285bd20d502a671089ee80e7161c0bb80b300e61a547d9847f1fb101ce710807320aa02a452785870bee19540598d4b038213aa039c0731c5202ca039c0b30152293c32a905500e6216c275407389ba02ac03980b30b0e02a41c785250f96))) (q (q (ReplayFast.packedGroup 6 0x2f948df894681b701dc03986a5000a036c88989b90f3a2f944d340db87be028603b80730d4a38840028a8b12a626d455285b312a901de03b8c351f2501de61a86a50d0a037c03b80db01fe02840d9820306061a9440080048607001456583e90aa229a41db848d0c223822101c1b301fe037c35280050d2e438a0d9c0a10cb2036c35280050d0a2a940078a4307d210ec70240a181b619f40508f3b154d03fe03b80df186a26d44e886a5000a16cc26f8697040606ca06dc0df186a036c4da89c301fe269a101c9ad1dfe25f207fce1713961a1473383c10bba085447d40db81b61a9400280df095e137c8ac40db81be01dc06d80ff186a19f40a888a7135a43cc6bd808f13d22a945308555153a23f46e08133043a054c69082031a1d086602e8dbe81ff0f7c06f40db81be0c4c18183df153a30d4352800501be460455385ad10221a5c07f86450c860c842cf85970ba21e3433184e709ca15fc01f821901b61412181c6a5000a1a1434480a1154e2a942d9863f0bb623f431488cf04d2298464b85d8852b017489640a181be30d430d407780ee405c050902b138502860508c35052a26c454542958142358406f40a181be1a940028aa912aa16cc5604077a02e037c352800500ee07ac40186a5000a01dc0f58c35014226c44dc41eb8b5a16cc56540a181be405c18986970cf501de80b8c350d0a18d47f580771486285427e4077a02e1a940028c350d2e1a1405081eb193241ac03b83c109f9028630880a11582101c2f840a1801e2a940508ab283d72b0c2908ab481bf1a9400280b312a6037c0fe81eb12d60a5446485b90ea10a56352800512d6385c4a386390cbe1d420f5c6850bb6037c0fe86a5000a23240f5892d0aca233a0f5c0df0d4a001434488c90ea215942d9862904d2325c79b40df92a630d434280df12d6434483540df8d4a30d44a980050ea21f0c49e84bf01bd06ce33c887c82db14ac65a405d86ee44cc0d9807303d207ac0b691170d7a290402e416d836607a4710807306ee07ac8bb86870d12325c73081750026028c14a81190dda0c0c448816c860738846598c5a852b01cc0ba802508b63d5428691bb1e0a0a543608637127d06ce71083030ce2199c1bb911703661af2338d17712750e7631d8f9b07d61772181d17706ee0c0c36088890ee10c0e2bb8e2106ee0e74108830303661af434489ad1cc2405c0a984d10836158c027439d86ee44cc1ce4667935a1b0c08885588c9f1fc4059411182221552320c9f5043a2492313c5ef0019185688e86be8b470dec2d1461383d2414c76383990b16143a058c6f919860ddc51991330162342a307c6f919861a9426284eb0b1a22821ccc39b0732021c49846078b2205bc54c45f58d3e356a2f2d1d922f6171a2efc66d0d7a1abc35d45d99c42284a2ebc5791ad5171e8ec80cd10a619b416586bc8b870ddc43d45bd9422399a2c3c153214101de10a909712a5016603b80588a0b01dc74c436d80ee0db21d4c0770da10dc603b86ca86d701dc744433b97da2ff2152c10d0c010a5e1b587ca809f013c7108ab503133884879805b03122abc26489590c6623fc10e863114f22acc15284b902220a5c4ac863311fe087455985af0b260cec35d8687151e142a19dc81f05e71334429429789922acc3188a7912b218cc47f821d0192119c06385af1552385c54581110ba60f04285868b09de24d43e2829701ba141433285331af2216412c8c94854b34fc54541899c4243cc02d8aaf054a132455984bf14f20a5c336863d12b2062410a821d11fe455c4d741898cda207c26688530c7a13245e58005031227b475e895883131a7c55485af12b2019445582bd142e3a444d785d320620754237859b0312145c73d8fdd06e217d215ed1771b7d0a5e559895905ba0bfc47f821d1b7a0a5c4f6806511550a962648a8b12b2358455441fba03612ba0dec65105e619b2027ce21009d03d605b80b91039013e0278587149a03d455981bd13da07ec34486a5192e09c66b2800483f707ec17d8377091e36fa117c59b0396198416e8dbe83f70ddc4dc83130b4622ac2eb8111050a1fda0dec58703f61dd40de41fb8b0e293453c8315108a0c54195810f068207ec08e8a8a83f704442898459054906f654583151d7a0cac8738215021e14bc45540f5809e161c4518587142e03d44f689b9062a0cac087835f2082315c0e5817f02a6066445540f580ee2acc2c381bd155e086410f85af050e0d044dc831303f603d43138f850c8209c438b8eb719de1f7c3388059067503d6559905d062606f45578219043e16bc1438ef900ee001440d867101ea0ea436586c90e2e1c2c11789af0c7a33bc19b835d122508be0ff8271057a0cda0fdc6091c0906f603b8ab310360a1c2e38183000a45343b389b906263f7482e876f007a07ec11180f507523d3a027c587009e06f47108a4d142e08bc2de881f05461e0a2dec8ff1552084453788aa845f23fc2c38ce5155d06f62c381bd1c4216f447f8aaf13da285c10e822e8b7b38842de89ed062a170c8338a8a8b7b085471088ff13da285c117c2e31b7a2aca027c587009e06f67108a4c809f16f42ec83771c42013c0de89c1228506f62ef89b8809f388447f88ab009e1bdc2e183d114f2431c545404f915623fc1bb8227045e450c8bb8871037a09fc48b804f0dda) (ReplayFast.packedGroup 6 0x178c2fd8b770c5a2d0452b8b8481e7057c07386b11c9e095c6ea918d1e4e009c34082c91ed6303424f82ef0d060a6c8e681790542077434a8017025e0e8420b85e305222dfc58e8b3f0bf603cc0ff8b708593057c07386b104ae375404182c88523057c07386b104ae37548c68e4f1756020c3498bb10522203c5d782c916fe0bfc461429182be039c20b867f0cfa17fa12bc6930d2a039c1fc829084ab2e5c2438b008327039c8a0415f81ce016c34a815f1772109412a415f8d2a039c02d842f084e155c5da406780ce06dc0af415d81ce016c349867f0cfa1a54143815d0766095c45d824921da10540b9415d850e05740c2819320860b2457480e700b61a5457982cb8852155c57742c98326410c14842c7885e467a148c0e700b61a542e58557051b2eb4138c42d1785077601a803316b9064e0c280e700b6064c770817382e606de0db880b15d506de20f842715d1064e5848b03084e2b520c2c25104b6061433e867f0c06039c34981dd173d061607780e70e9d05760ae8287030a0a34073805b0d2619fc33e869504e2064c5d4842d08522bac5da82510aa2180c00384c3036d0a360c28bb904e30b1c07388991e4d09562ab8bc2830b039c02d8185084e10840c98bae830b06140dfcaf30347096c5cf418581ce016c211841f080a020c349867f0cfa1a54077819315d22d745d682510aa244e42d3860316e22c740cf8b4b0bda06143694193858e039c34a83fb04fd057604180e700b61a4c33f867d0d2a1ac40ae83f91baa064c0d18427037e094430181dd800e3884002866916e506fe570828d15b9057604180e700b61ac40ae81bf1baa064c20f81a2837f039c0d7c6930d2a097a0d1cb67051a2e120c9cb5f051a2e020aecb5d051a2dfa073cc0d01cd03ae0df815c81cf106c34a80eb01ce093c12a825b035e064c0958c6f16262c545888ad70066035c0a1814f00d20b2c59186d71d5a3a7458d82c1198a10dc58f419381d6039c12d81af049e1a540c98adb03ba040c0d141dd81ce096c127819301d62b6c0d78695033209c40d1cad9028a2bbc2aa8adf0d2619fc33e843709920774575419381d6039c12d81af049e1a4c33f867d0d2a064c5a181a304e22ca40a38b510aaa10dc2648b4d03bb180c2f6847f0009068e5888199027e040c594419381d6050c0a481930332040c586419381d6039c0a7814301ae096c0d7825508361a5445b827116722cac2aa8f5b0b2a1b7438081a301fa064c3238af9097a2ccc2e683d7214e2cda0d1c0d702fa2c9c0d18c2303b909c634a81031b2d06be34a86b116a62bcc1668149167618b4081827081cf03ac07381af037f2b945a386950d620a440a481bf02b609c607d8568835f2e7c33f867d04a2095c0068b5908722e642f686030d26001429c8b9d04e204142208b31172e04cc2e689c481cf2e7c07581af02ba039c128800d1c4200141b882c8835f03ac0ae81af0cfe19f412883ef1dd105765a386b115ca0a440a48e9702b503ae075834b0592057420784a310bd0576075839506962e7c71082c90196106c0028371001a094457289510d261a543588275102a056c7ab84031e2204ac5808b3d166205f45ff81470dae1bd481d815c86e317b42f58b99095a2e82164c2c901990d2e33e80c909250ac634a82b086371ac45798b53178605240a1862d0e6e2cea148c29116610b360a1825b15e503fe166842d01fd0b361e28ae902922c72138c6950d6204ac13841af8cfe19f406581ae85971a546378b0c859319f416582cd0d790a465728143168d09c6637815a83672b7c57585ef15e903fe56c884d15b5016e710805a819f323c89c819e80b724f402d877301fe0b240d98a0711e2246447880ff0592233444a8a69019e0c744f140cf836603fc16488f104e2033c375810f0522085453488cd112a28d46e9819f17ce020c23a876707821172148c0ff059206cc5038ebd20260a444f1835d04d20d2a138cbe500b506ce49e81b3119a22520d9c31b04e2278c0d9821084e303fc164893d04e223c402d8a69063b0c541958dc11d7a043c0a98215092a00148478ab70c6a21fa138ca6901fe0b2402d8113830609c4089431b82e203fc02d807317ca28d45f38ccf086905c61bb81e902e2184a181c5b30be9080e5248fac83671dcc02d40ffa1e6016a06ac0d5051e0b9a06fc61505dd028680d80a081b7028480d8e210d4a001406d8077014225ac3a887c3127a037c26481fc81bf388406d86a5000a01dc03981eb202e1a5c33d8e2101b625ac050807700e62564352800501be1d4431f81b30a5a399c1e983c7123e04cc32c87b51d5611543cd83830d120c7418c831b06e22494393821706ee325c637812b1c2632dc6548ca50b023c2206fce2101b601dc03990170d4a001434b867d01be196407f896b12b21d444968565066a1fbc4648e2703671ebc4a340ff9c4200140f580ff05ca272a07fce21000a44543048e052225037e33e80ff1c4e03fc71080db0cfa06cc36a80de83673cec0fe40ff9c421a9400280db00ee028407f896b03fa1d443e184c9127903fe03b8e2100e61a9400280db03d603fc4e98955156903fe03b8e2101b60284264805b0baa14a206fcacd13a643bc48740db80ee43cc03986a5000a405c06d8ad303fa41bc4e940db80ee01cc352800521e6036c4ac85650ea2)) (q (ReplayFast.packedGroup 6 0x3647ad86d70dbe1ccc391840b1fc6125c5df8bc701021d2c0338b5282b304bc01680e70d2a099c2a980e70ae905360168b66826b106c0738069029e027c5a2814d00322c5a069c05b01ce1a4c34a86b1085610945d48b8d07f2121c1578b03051e034a097caf317860ac4358812f029a18b2097c12f0b4a3c4407fcbc70a362cea079c49f00b63c8416340d581ce036428b8b8c807719f401d86be81a336e4048409f81ce03640688afe80a7039c130403b8cfa00ec05e86aa807712842bb802d01ce00ec01f8baf15e62e545b38ba701b20adc02980ed1c82169426b841b08da01a436b86d90db61ce4372870501222c243eb8bbf074a0f5404f843717721bbc22b81ad1cf9027e3588bc309f60064316405381ce2e54579802d16ce03645d3803b007e2d4c029809f0dbe1c8c0338260813f01a420d8f2e80cf039c5ca8ba7070a0adc3418e071d4e03545c2828716120b3c71680e306ea0d52029c1a701ce2e5415b80d91772019c034836d0dbe1264248872317922efc7038dfd170900fe0ee8ae9007e2b7201dce3d005a039c5798b9516ce2e9c5dc80d9006600ec720874b0b4a106c4c9806908da121c36c8b090dca024201dcaf30066039c5ca82b70d261a543588b53034e00ec2488bbf09020ebc23c8b0913ee0564316403b95e6039c5ca80d906da109418d402d8076014c079802d049619f433f86031c42001404684a30d26195c063809f000e10f409a85ed15d62ed407f8b1f028e3a5c59a4135807600b4125867d0cfe014c07986030d26027c003843d1c42001404684a30cae031c56f8b7501fe04d40a38e971659027e016803b049619f433f805301e6180c7108005011a128c32b82d90d7e0b4c05b83c101ce1a4c3588bb915e62e545c2809f02be135c2438b0905560a2c629415f887a2f0c2d2812f829e2d4a04fc05b09b210942d08bc2811b2dcc8e8403b805a023404f803b0cfe19f40978aeb0496180c0af8ade81ff1a4c07f8274825f04bc5d4867f0cfa092c3018b7102bf1dfc0aec5ed000904be3498695067e03fc1258275066a1dfc0028135201a152c07e8287025e1edc0954135963e17b458a412f870630340738683000a2dcc2518501025e2e342f68b6a825f1a4c06c8f750dbe1c8c176860901f739544fa409f8076023404f802d01ce1a4c34a843715de2e445d680d91eea1b7c39180fb1646092c2a58b75050e0ad409740fb8d2a31bc082813f167100ee046802d026a2ba401d8ad70282052c56c813b15b500ee0738ae30d261a54125900d0a9604ac56f80fb050e05f415a8ad9028a2b6c0ca8ad50076308c754413581ce1a4c34a814702ba092c806854b01f60a1c5978b2d056a04d20aec14f029a051c586813b162104d609a871f0db63dd40adc147166504d606c812f98460b9a046c09f0d2a1ac4046843715e62f0c097862d201a03ec0a38b3a825f027c046843717860534579408d813e106c01680e70d622bcc5ca8baf177200d41d1808d0c5a04fc59d824b025e1b640fa412f81ce2e5406c8bb90d2a2ddc1618bc9025e2e1430280f1026a040c4958c6e825f06e40a48b52811b039c5ca80d90d261a54125854b02562ddc806828702fa07d407886d90c0a1b945c2808d053a2c2207fc67f0cfa201204fc05b02e600b402d809f15e60b1c146849f0cfe19f412580ff0bfe3d3207fc6950a7a2cec2ad85a702862d4a04fc15b093e00b402d842d085204bc577853d00b61a4c34a855b0b4e03fc806854b0256027c07e87b709a9056e016805b0d2a2ba45d782c7025e2eb429e8b330ab6050c2d38b4a825f1a4c33f867d000e092c2ff40eb8d261a541d78479080100b60168ae5172e014c0758b9f01e62e6409785e30bd2346c5d0412f972e014c0798b9901ce2e2406c86930d2a1ac409791b5075e2e6c5f188b702b504be0738b8901b22e5c23c8255208a2e6a079c6930d2a10c476f40eb81ce0992062c67d14b500b601680e70d261ac45c48ae517420ae401a8265173e080432d8f75085a34ac36b805b050e1ccc6a4899b02b62e6421b814d173900b6073826501e6128c16b802d018a04bc32b40c58782468c3eb84450b4e03aa016c2d7040203cc1e080e70d261a54358815d02be08cc7ce8d49005a2e245728b0116fa056c033828b00b60314222817d0a4a1dfc51f415f8782039c34986830d6226341558dfd1b7638844e485e30c1614945cf83c101ce1a540db805b100e16ac66983a117122b945cc8f750dae1b7c399872f0816187c24b859718350576123812f8bc62e7c0738b8915ca2e645cd803515ed03ce073886304c9039e073869501e6061402d815f02ba04bc2568f2105962ba20aec15d02be04bc07386930cfe19f43018669000d0576079815c82bf03cc0df412f81e604bc0aec251049e2b92097c12f01ce105c097815d01ce016c349815f000e2dcc17f80050c32241a0afc1a31c4204bc07980e7000a105c0d9412f8cfe19f42ff885f0d62039c07986930d2a09441248af515e62b74710812f1baa0fe42ea8ae8825f388407980e71c9e2bb4349918d101e2ba457085cd0c462b2a079c0e70cfe19f40af8417025e367c073805b01e610ac0c9412f81ce016c079842d02be1ac472782571baa463479380270d020b247b58c0d093e0bbc341829b239a05e415081dd0d2a005c09783a1082e) (q (ReplayFast.packedGroup 6 0xee34a8c350992172a019ce21235500c649082a8805b1a5434983f90d6200b2017c695025500b68c68dd4802f039c3498695005a00ec0698159005e005c5718aef02e609840188d0915ea196c5158acc806300b4073803b005e005c571817304c21a4c7108acd0cb603fc57a401781a600ec0ac802f088a00b401f80e700622e445ab8b8b0b9a04d436f872f04c200cc0738b570b9a127c20d86930d2a1ac41da841902ee2e3c00b84bd09960f5c57f8e1305520292019c41b0bc60312018c02d01ce09840188159083600b4017803f01b200ec03486df0e5e034c01985e31a12027c32d8b6917621734062c5390c3d027e2f1809188361882019c03102b2106c016802f007e00ec3498335102a3884019865b05722b34695821d012100ce01d802d0d26205419a8031005e00cc048cb5d09f60cba029c609081900ce01d8693102a0cd401880d302b200bc222803300a6218c5d8405389f63952019c02d02b2106c017803f01b201a436b8ebb065a384c07f8b868063056420d802d005e00fc06c803b00d21b7c397872301a611145b18bad0b9a014c01880330cb6218c5e24033808a384c5c140318836178c684861d0cb62f12017c0d3005e3e545de81590836034c0178aef01ce2e440168b63006607d436b873308622ed4029803b074e2bdc0f985e301fe2f12017c1590862014c0628c0d01ce05340688091177600bc07580d7168a1d2c06a8b92805f039c358802d005e3b84154803b02b210c4069919901c61a4c34a8091066203440a68053018a303433f867d006200cc0bc809f03022de40a78b4d1dfa06e425b85fd03ed0606250837513e6135a04fc6951b9900c6218869516be05e40188dcd162500be0488bbb01a20534016803b02b210c404f80eb03022d7c57d802f02f1060635880e7055e1a4c34a8331083600cc0fa86d90dca05e4581828f1e0605f477d8e21147e2c7a0bccaf70bc614b440a40eb805a00ec02980c501ce2e345ab803304723de2048c0d1029a00b401d81590862014c062841b181a039c349869508da12f42588487100e027c0d08091171a2d5c0198f79152618240bb4091813e02445af8afb092200bc1b682b9056e145c5b48b5b0d722d92048c03303ea1b64372809116062bdc2f185e90cae2c2a068c14d02b2106c01680e701d611b423c848716c22e3c0688b0481d70534016803b02b210c402980c50836034c60680e70d261a5407580e3233212040268bb316c22e3c200803303ea0e8436b873303e62f0425184d70f0e053c5a740eb8d261a54198814d005a05642188053018a106c0758efb1c423e5435880e7055e1a545b08b8f160a2c841478a3e81d7027c073817d01d62d845c78b051eb63b2c78140eb8d261a541d780eb13ee05e20a6c02d02b210c402980c50d261a540a68aed075e120423c80eb13ee06040bcc86d0eba067a062c67f0cfa0b5c2fe80c4829b05e40738ae302b2034c218814d181a061407191991dc2135c066817d050e16543c38adb0b521c840e48ae6830b00b456e80e715c61a5435882af15aa0a3c17c418195ba039c5718ad5051e1ac415786930d2a0cc477d8e21147e2b5a0bcc15908622bac1d380d3029a00b456e80e715c6014c20d803b08da121c56a80910dce3ac47fe8fe315ea178c16b865682bf10a42168aee82b300ec3498007005a039c130824304ce016c0698695067e056426883f903f2127c26a815f1c4231bc09584a482b300b4073803b0d2609840038267067e016c06986950d6205e425185fb036e1bcc2438159055e172c2df8c6f20fe275c4b9417980761a4c003805b01a600b4073867f0cfa1ac42fe8e21231605e42a182af15de4634146417980b6034c01d802d01ce1a4c8c58b490a862d8c5778b91051e0a342438b0682bf039c34986b101c643dc44f81071c422d220accb1f084e2b5a069c02d01ce1ac4029807f01a6128c0ac82af0552038c0af417395ba1734574415f8cfa1a0c35f864d21b5056602984db181a034c03f867d00a6128c11a802d01ce099c0ac80e311420cfa0acce21020e236471088c9062619f435f835d0d460cda083c0e70b062bfc57d828915f903fe16b8f6c81a719f403f86ba818b0904062407f8b421a542aa4053805a014a01dc0d300fe00ec34a80ff0b42155207fc43717721a543588bc70a3e2cec0e28e970c5a028c16c8e210ec616ac2aa40a38cfa1aea03fc67d145a2f0c57980d3005a028c03f841b01ce2e545b384451772036401980690dae1ccc7f18f95177d01fe0518af301a6106c01d802d01ce10c45ca8b67007e036403486d70db23a74372919d16ee01fc5c2827310c6041c5e48623177d01fe16a8b6701ce2e54358820900fe03b40718b53055e2c247348f0303022d0203fc07f0de23d1c07f410781ce2e5440491cf08da024458440a395e6034c20d803b005a039c35885e3020e10c48cb8b95007e036403486d90e0a0ed420c8bbf002e0e840ac862d09f60f54236846f1612038c0518fe10b921f9415441598d2a22da083c0d3005a178c01d844501ce098439a82d5004200945dd88071d7e06ec083414d95d62bbc250851715e1034e016896515e62d9c5e180f301a504be2fd900b0052104a033c5a10aa100ee579812f0076178c073867f0cfa05340ac841b086e10f43018bb910be2ebc5ca82d70746) (ReplayFast.packedGroup 6 0x17fc32a880680df38840368abf07ce3f640878979088e00b40378e5518c501f62e681e280db0034789800d1c4e388425f800507ce3f64087808d00da417419a406d9fce3884002807d097e0f9c0468133011e13dc236841b088610dc63d8d471a822fdc27a806c811b02644e990bd139501fe82e809880fb003427683e71fb216142b984830d6501e600686b31c6a1224114819a80df1d444b58d831f0901b637080c080d31c341f389bf013a044402b4067920a238c0c58864809f1f6c02d40178b2e167c00b81a906d5011e308805a8083152402d403f801a0d12018cdf500f100667108047009e010400c8aaf156a185c01f8a79079600c2020c03f14f2006455783cb042a010431982ff055e020c23b404793723f744ac404192b2006454f8aae80331dcc00c895911fe01044f690f3156a0c745594041a1e600fc00c804f083601041bb84d11fa6184a020c9b911fe00fc8798ab5009e106c00c8a1705c6041419f81330a6e34c469280ef19d203da01fc03f00762ad201fc00d007e389c47f403f809e2f945578617030e256201dc00d1e7500c63e08ab2805f0d4c1ab831102a61e2c194402d801a389a00cce210fed005e0eb859e801b00b400b800d0872217c07386b10cda006434a879708be02341298ba11712196c5cf402d801a005c3498695005a00c401780471dbe217c1298e21011a0012017c02d001a005c349867f0cfa00ec0178006807700b400b805b0032003433f867d175e10745dc8417005f094c2ff402d80b600640168b9908462e7a016c05b003200b45cb8429173d006600680e70d6219b400c800d002e1a4c33f867d0d2a00bc01d8bc300822e7459182530bfe09d201dc443002d00be34a8557001a005c349867f0cfa00ea00cc00d002e1a4c33f867d003200bc018803b9786001c2ff8253173900c6006809e805f003407386b10cda006459c800d178a1a4c5e18067176a217c017401980fe0062017c47f0bd2001200cc0a3001b005c0068259005e005c221802f002e10e400c8069007600bc710801701ce1a4c34a86b1023230d40a5852d12a62a740368b67007e2d4c10e81e1006202b2034cbc300773884006801700de00ec1298068807701bc00680170cfe19f48db80190d2600ec13a406f805e019e21c8016803300bc710800d002e00641298067087201a65ba8bc30cfe19f45da860302b9019e00b8443005d006600b80e70d2a1ac400c82af00ce04ac3638c3505f20784444810680cf1ac40738019055e1a5403482f880333884349869500fa01bc05280191626173462f40198a4a00bc34a801900ce16a461a40a5802e149401786950d6218b400c804116a6051459d407d9c72005a037c0170a4a00bc34a8b1d003201045a58145166501a60738b13162e0a3c000402f80de3884006801701ce1a5412c8c8f0b120464017825318e601a2037ce21001a005c07386950d62039412c8eaf00de323c00a8047055e01a4056893f020d01a635880e7055e1a4c3168b13162e2c7400085cd051e2422033c00d01ce1ae42ba403f978e2f0c28b8bb8801b1a540068555231e2e7201ace211aa5003600b867f0cfa00d42218439173e2e745cc803f001a180c2f69187000900fe00b8035173e10fc5cb8443173a1a4c34a824d16b2173429c8a9d203625aa01ac017006a38e45cb4035806a1a4c5cf8007002e03a402d80e7083e2e642fd8d06806b1a4c34a84c90986016c1fc8b971c420f3200bc07d002e019c01a867f0cfa01a4301841b007e15dc07386930d061a5434084c9097e02fc05283551c421af406285470ca215cc3a5818907360a0406882f11c62251c53f88d3134d0346052867d006a19fc03486031c4200145d18b6f0bda2e9a062c0a5007e005c03384c9017e12fc266867d0d7a354446e40a5807e005c07386b10d7219b203ec03f0386005c03380a500fa0bca04fc0e7232501a634a801700ce132425f803f01ce1a4c33e86b11c4202fc5e58a5b1c26005410082a91fc2041c47e88f312123434406403581ce00d401f8067002e1a54358866d099210dc04f86b915de2b6457380d315be0ccc29f403580ce027c21b8431018a056c04f8067086e10c406280e7006a051c5974035806a019c20d80d900d21b7c04f8067086e10c406280d101a7005c07386b1210a19b2068c0d1028e2cb2068c72301b2005c32c82b505d60e0c0a3833f1661031600b80e70d6219b403384cd007e19645d68b9117863dd406c8c0d0dbe1cac3918ba5056e1d341758b510706291a04fc03f038e019c00b867d0d621a0426684c90bc9019e04f80d1018a005c2618066813f027c07980c481a3463c04f40c5813e149402d80c515d2057c57940c5813e005c349869507f2130c61a409f813e0314577409f807e027c06880c51e5a2eb2068c05b002e06bc2618bd704e1027e04f806780b61a4c34a83f900ce2f82062c69500cf019c01f409f807e1a5404f80671769027e00b84c30d2a016c2138551178500fe00b86930d2a00fc04f805b018a03445f083f9098630d45da84271b890346062809f00b600fc82182c7051903164b2809f802e1a543a4809e814b039c8c98016813f00fc00b809f2182039c358866d0972133460681a500762ce40a18b50813f005c07386b10cda1334860903f1e2900fe00b8695007e1d24577403f802e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a08ace2100de288c3a88111003243cc56989d106260cac087856309d23052037c171000b38841088111023600fc69980db15822b4c0028a2306ee445c35e85770c7a08ba002ce2102361d4408880191582084401f8d33154a138406d863700de2a0c569884b105a274482e8fdd07120e4c08a8121042a073c0ed82dd05be0abc0c18083000a11cc49385b50891046e710806f1506044400c90f300ca003c55283cf09c2475c27e41119c4227440b587510222257c0ce41119c422144039821100fa216c03782070222072c560819504da475c2cf411182d614740cd812d012a0a7c2308276807f00fc7108ac1003215e42718e6f13a100fe710875115a62744007885100fa00fc541863b20ba043c088811b0df2014c00286ff221a24dc6328aa48237046c1bf837d0b6d046e3b886c10bee0d92088ce2100321d4418988510aee162c35184e31cfa0c840a9800507b627ca085ce21102627ea083c50313b621aa07fc903003103ee276801881ef1c1c1d440f59fb20062079c3bd12c103ae2b68018817f32f400c40618792016a027c77300c2013c2a78284809f0bec763835d03d200b4829805b009e003c0398dbf06f60de405080f5019a1be43c78004814327946ac89a680c301842ab828480c30bec7639053099612dc434403783a2045c19e400f92d6003c07d88b8801f25ac01b89f5017e003c19f89cb143e24240308acd05c601f431d8105026634941c3835d01d61a1c34480a1155a0d4c00f84db0532042a075c0090d790186007833f00c200dc4fa8acb0076246c66d89cb020a34ba05fc061003205f408d896a813b0cfc6ef4037801e287c4b5898f1395003e01b80f3117201f4007809d017e07a452884890b1a1f3a05fc09d017e00dc07988b9186201f44fa896b157203ac7cf80ff003e054c1a6859c81e702744fa88ed12d500de05f8036813b02fc04e803681cf01742fc40bf81ce03cc55c80bf020e22e2079c96b13ea0c540888061005a22e407b80f2822300640168cdb1c2100de08380371171041e4b580fb822e259a079d0e71539018603089f5001e287c079896b00c227d40078813143d01860078a1f00e605ac108810706ba03ec03089850a3903ee083837f06fa20fc0398211139603ec4b54107907e01cc10889cb02d625ac73c83570d1e1e447e18c3d01f7163c066809512be3f52007c00f0b2a13e2007c00f005a25ac07d84ed20362a7207dc96b020e2a7408e80fb02d63f0c6f1837313520afc50c4107817e2ae453f883f020e27d40b58fc306e626a47218d04801f003c10889f4801f2ae40758111003e016c4b68acd09da25ac61e8acb001e079404b85e1033d003e41f8507001e001208dc8b90a9a138c0168a7f0aba2b2c66d8e250b0e11ca08cc025078502fe07389cb12d60c4c2ca84f90b4602fc76386a302660d7419c41119212044401bc383006d044650f89cb12d6210c75e4037943e20fc01b81e900fa18ec1b78119022227d208cc3770f0a36fa088ca1f006e01f431d836f00e625ac5658909068225fc18690ff06ba3e0a01bc83f157208444fa8c3100fa18ec1b785330222072c0f28853006e0e444d286c0822325ac08881530bc20662088cf9f12d5041e27681070a4a165c2bb8fb3088e11c41e080ff0a21041e276850d01ff043c72a896a81ef29fc1a0817d0a6a03dc2238fb30f4e277a07bc96b08e20f042f08fd881e70d7c4e540eb953a35844b540e786ee00b402e9094813b25ac073806f0139039e41f89cb00e6006427180e7000a07ac77c40e786ee28cc37c87130b1a0e62072d103195a167a06cd0531142038c85c406980d2255a06bc5970cba198c24d82b9002d03560398018801b00346b740d3801a1eaa068c00d077103160068220818300347a840bf801a3612052c00d041d028e0068a36813f00343374099801a39c203fc00d14a501e60068d7a80db00341064069801a0ec2033c00d0d21015e351873c803f388403480670c6a007c1f3850b0476015c34587f280cf019c00c806d003e12f4011811b0a4a019c4d8801880d3019c00c806d003e12f401180790c7201a203cc09d00f204c408b90ef10f901e603f832e804702cc43990691249007e25e8e2107ce007c28980670221007e033801f07ce026428580210d0e01b403384c1096201e4724848f034a1aea00fc3e700ce007c86a809e803f049403680670c72027c0118071003d027e6f580999c42044203ec00d0d6501be006886e80db003403684bd10dd01b671084bd00ce0f9c088850b0476015c34784f11a22049c5394067801a0f9c6af8fe71fb213b404785250a9e043c0368abf077e3884352806f0132344403e868d1cbe26f4016809d013e0cfc60881f100ce395c67a409f9abe181c6618806813b25ac4e58ab902a222e203ec00d07ce3f64036806f013234447f386a51c420efc55f854f011e13b46af809d005623ac021802d013e01f419f8c1103e220e44e5407d9c42027c19f8c1103e235c403e889a813f325c661827e80cf0cfc0f8889b043a019a04ec06d00de026455f8e211fce1a942a78525011e0f9c7ec80fd22d639842bb833f182207c467a802d14ce470c1028865117226244394099801a13b41f38fd91abe313409188190f6501be006806d0d4a0efc1f38fd909da357c0378c4d024630f4339802b041a) (ReplayFast.packedGroup 6 0x6442bb84df1cdd00764a0800f008a0314115801d00b61e3c01d81a4803b011403c817904520a34059801d00e20c24062822b0b66012c25f8827026614cc00c808f00b204342538e8504aa34f40e98441086631ec6388c75179a166450d8c7880b313b425f8309051a30f402a80d3099a254409482db07360a0c0c78572808b01e41468045052e01640ae83bb00c6016c413801909da0cac087805480c701e402c80451282003c062822b00761e3c0d34059808a2504031404580f2007403880db18a2011402c8063801e322414d405986120a343178343015613344a88129186a1d240318058815718bc06d91d9068639ac4a28309018a0a3402d8c350ab602ac02c8be509a6247449c80e301d2380c64381f9186e39944724059840a37847bd872c808b01e480d815e803b01e414e90f3001e0a4418a801d13160eea00ec29d052243cc0078079018a08ac2d9828d0cb20074061815b02ba1a8418a829905ca3af48ba9041046e087c0ed83391c2a011402c871e852301e4148429d80f206040a5829d21e6003a14fc3c11f590a5e18a83130269012e03e8633000a0a5c0bc818102220a4418c844d061203140258396852f01f40dc800f052e0a7418a81b91316003a14ed0ef02690a6e00e8134852f0a5c3198235018a08ac0a583bb0d420a64146815d062a0a6c1ae839b03962b2214dc0c504560eec3508235066d0a660a583150776030c19b4297800a18cc0dc800f05ba0c2414b815b01860e1a14bc21d21de36f409a429182f206040888ceb030906e6062862f128a27820c8c6bb01a718f431440c58ed606444b781b9052e330c4a883770c9646e414886a50f960a344ba84a1039a031475585591392034c56241918c9606e48dc8a27181a0cfc0c842678222080682e83ba832306e4148876b052e1f2c146829b03220a6413382651c4608046a48ed119710a6e4a882d51a2a0d8a14cce47039906e616e876b06ba0a644b781b885331dac35787ca852318c45e5829106120b743b5835d03730e1c0dc42918c62192c336428d80760a3403c81a7034a43cc00790ef03510a36039801921e6003c146863d0f5e0012146c4c9051a43cc007805b05221a943c7822a852343cc007805b079611b40398aa100320014228833f052231746eb4291a1e6003c02d83cb0d7a11b40398aa123a600640028451067e37a46eb8f1f1e42376c25587350c4e08aa146c28d0c660a448e986bd07fa0c3425d4291a1e60a44264805a85231a94115878f001d0a3614684c9045643cc007878f00b50a366068bca8517042c8778186850b082c1c481a2850306b40d28d61033905a60b48018840713b40b5820284ef060c11542739c424642050ce210141003e710800e8047388401142719c42318a046ce21011909b67108bd484bb388432042599c420c72089ce210225095e710864e84ab38841d642539c4213fa098ce210261094671083f48417388410542459c420912061ce210185093671085f2815b388405642499c421bb2120ce21147d08ee71085408473388460242339c420eaa117ce2119f108a67108d82844338845ef420f9c423792106ce21136508267108dfe840f38846fc42059c4232020ffce21183507de7108e4c83eb38846f741f39c420aea0f5ce212131079671087fe83bb38843cf41d79c421e6a0e7ce210f7d071e7108778838b388441541bf9c4220c20ddce2110a906e671087d8836f38844ea41b39c4228720d7ce21144906b67108a76835338844d341a79c4223ca0d2ce21128d068e7108a0c83433884542419d9c4229ea0cace210ff1064e710889c8317388445841899c4223020c3ce2110c90616710892c8303388449241799c42247a0bbce2112a505ce710898682cb38844da415f9c4223f20aece211209056e71088e282b33884561414f9c42270a0a6ce2113c9052e71088da828b38844fe41359c4225f2093ce2113d1048671087d08237388444341159c422202088ce211191043671088728217388443e40d79c42229a04dce21154d025e71088108127388410b8be5001d00360068464807f183402d401d9c420c4c4c5800e800b38844e88005117e417c3a840059c4200745118751000a0bc4085401d9c4200fc5608751000a27ec18a884b10a20e0c00e828701262a942358d3315a6003c1958533021e167c06b89b10396014c00c819923ba0594283401d9c42026c710890d0ea200144fd801d15a643cc04b401d9c42044401f8ac115061d4400289fb062a214432c832b021e11ec00e85770a4a167c0e5857b06ba0e6c36088f902190446710800513f61d445f2802d0221026e5528093a0361d4201fce21022a046c5118be500fa00fc039800502423b1c298858d013625fc0498ff88243388400289fb06ba35644e8411b9c4204548798ad3007e243400289fb05c645d44e841159c4200144fd8751007e044648680979912003a037c07300fa1f3c04b863a807f38843a8800513f6013c51182f110250016088800500f21dcc01f40059c4201bc511800502222144486811506ba0dfc1be811b007e1da41be837f0eda1a24410411b9c4243cc8098ad2822b3884486806f0ea201f4088801909c6046c8798be5022a27442bb83130d7e1b042fb877106561a1c34280db05a6384c7cd810f0a220e7419f825c823738844868751116a)) (q (ReplayFast.packedGroup 6 0x14240a48cdc80ab007c02a80fb09de030c6f3812300aa13c407d80e1020625242218c1e81c335a42af8df11da203840cc4123803e04ec091805509e204dc66e8d35028204fc6f68443185d048e02a84ef01f6007c0c78d69025e12dc2d284631be2157c6f34055803e0154091818f1e2234d4097854f20c237b421f8147185d04be0aa84a1025d05566b480bf1be2157c6f3849d018904ee06481e1025f004452f412380aa048c00f80e102063b4474b80bf019237c46b4855f018a379a070c94917de307a031c06302ed01760118185025e017425984bd098a077430788690456105c09d80cb1aed01760118185004201360bc81a501c2013402e81808277077438986c102f208ac09d901f0266032c69c412f8042008c0c281cb03ba00440fe80e1034a13142e785a9045612f4259804710d21ca40658df681c305e4088810d08da022c026818115320ddc6df810301c204cc63b404d81aa32c40864023821a074400881fd004230540884021821a00a40c08021030a05540b780b32062008c026812f02a60062097c021030a00a4097818082df03540ab812e82ab04340148181004206142bb806d0166370c06a404d81f601d2010c02d002207f4014816f01aa02cc02680fb0ea20554075800d0041055607d85770b2e1494621850b1d2a02c2006c6a50d7603ac329800c809b069400881fd070600a40c0810d03ae05dc06d80590d761afc31e817906ba197433083191e460d1c15981550ea205d4026800f1b2a34fc748844b1d41013606a8637009905d600881fd02260cd202cc0d5016615dc02c416f805a04340b5c0290302055c0d2875109c63892011c029004504be62b817880b7109402d4129884e016a084c42300b50416217805a81e714dc02d40cb880e016a063c61700b503162ae84668187157423440bd8aba05ea00cc56f003102ee2b88018816315cc00c40ab82de006204fc5910031023e2c78018811305ac00c408589e6006203cc04f1aa901de00887b480e302c404f406b809e275a032c5a71c5d00ce008827c805300b400281a500ca02cc014906d003100a60388029001e0694035803308e101ae03586a500ee18f47b8806501660694276808500f2080a042c185021a40c4555847080f313b43528de301e641c46c786ce80ef0014014800f1d2201c60d28065016600142238451003201c403a80e7030a40c408690a900e715dc6b54071834a00142288019088e019405987571f6604340738577030a01b60ea859a80d700440fe8005005208ac19a8e0480cb0694002801103fa01cc00c80650f3a08aa032c1a5000a01cc00c84510052003c1828005034a01cc00c8a310f9100a60148276809b05dc03a85bc805318dc0d2801103fa001431f8d3302ee08b48df80190ece45342238269071e305c156804d010600a2031c0850219017e0fe8181000a017c31e863f04561a9435e817906ba1d4a02fc287045200140fe8181016626bc00780631a3208ac02f8abf0aee42fc2cb4063935e003c00f805b0cba1e848a4405980ea165a025c18503ba0044039810502f20cfc09983871a4a0d745f9850f0aee0932022c18b030e233c31f822b0d4a061c1718392808718dc3e4800f0456014c7024039848a09cc059402f83d6075473d838d06ba0b740178269000a45341158183001e26bc06d8714805336547e7800e8043111c3b3822a803b41740d440158796016a008c01d00720044062828d1c260844021881714b6011400a8029064606e42e1804b00420dfc62283548043031452d80210bbe19a48ec8015036206e461c8e13051a171c25a895110c203a402d812f1e3e0164187404b851a0844062866500da0d6435d85670095010e1468039002208440628e130d1201dc64b894100c601b41a9837d001e0314115828d12a2016c30681e28073004406280430d1208fc01c40438c6606f40388011018a177c3348e1318720aa2008c0790086019400882bd067e0992032c66b008602ec33485df06fe1b043448011016a031c1ba8e6106b63e6c19f82628023010c1bf80b5018e02ec06280110cd619a42ef86c10d120dd41ad825b04561d140148e3b04f10046146821100860af4062822b000a019425f801100b60064035800f0c1a022443a815d02b631840c3408981660434630818480db0dfc0638c2503861dc2035c631018e02ec4a283e304fe280a032c043051a247421c8443087e0dfc05a80c70176216c3e9806500da1afc1ba835b00d6211a036c6870a1601da032c2bd018e3e6c76b4043851a01b405e80cb0ca2205c1be868700ee1b042c980650022391c03c805505ee0b6c047808904f6010c502408f902e1a1414680770eaa01e4343865106fa0b6c13d88a504c101b603684b5015601e404740ab86ee01746df88910d51012e0ba8e1f0212012a047c0ab00da254402d80c50456001404780ef21e6003c3068cfb20ad023e002806d096a0a3410880c50456254442980cd11aa38dc7928c8311221aec1ae808f00ed02ae146821100da12d44a880c501d2214c06688d51c6e3c9444886bb045600141ae837700ee320c047cc9300321144142406d80da01c68798a5880db43cc031c00f0702077487781ce80b3220c4428c3307b1012e2e28066808b01b452d401d800a0314115828d0b6601e402280b302f208a400e80db02ee) (ReplayFast.packedGroup 6 0x6b47ac803109c61a8c0798e6c80df0d4c344835702c644cc06f405189520312026c0890175012606d86bc807711440024001807601bc0008070807701bc02480c9004200ec008804d00a20d7405b80b9091501be01d84c50042004403781cf0b9e0232037c03b0042012406484c501de014606a800503ba04440bc85cf00ee26ac0c0837715321dc4360915b05a6225a027c3bb011606a2024c03b14a200ec0088253000a0004763835d01aa086402486a504561e74050404986f6414c1bc85ab00fa07a451680af01b203f4028402180420004001804908da086403c40498042000c82e802d035100860278020807700ec000806f034a05e406a8219030201240868167000901c607780031caa086409a406f8076000c82e80050aee06a477a80d4809307a47638dbf06ba35640c0403b800201c402780931d8e00ec5f281c9009e07a4037804880e3130c00180a502f200b472a813500e202365f2808d0455029601680d50aee03bc0868e7d02a6055c1e8818080f30a5c19540498b160ff2009c13303510006000830705f61be41fe86ad0bed000617a8bd3000201dc275400180fa0c1c17d83090002029c81c8ff900f2004c02480511fa6058c6db80db0355000617a83070612000406480792172170418b80dd00a2191c34380db20c23f4a028c0d50c260ddc05e400185f602940be82fb0612000c02880db01c20004045801c800305f4001830905f62f4c02880db01c203541158001061603bc0d4808d05460b1406140ef80064172070c22b03fa09540bc800102663c3c63d8335133a011a028c17d17a608ac17a82fb0006014412a817900023444185824711c229ac0998c791b2631c2028c17d05f6014406a822b0612000c00e808b00020c2c470905d011a0a8c061c0cb000a030c2288c9e80a30c1c06d80dd0192014412440dd80f217040b881aa80a30bec11780a501160142064c003021a030682e810a814b0444001820080a30f7c0d44027a0ba382a001c027000631ba013c10f217201f4244810f009e42e406e81e90332040c013856b1dc2468400185570812014434285dd001e0294060813d180217345fd40c197d617345f840a5821e052409f83c50b9a33c2028c027096e043c06c4027821e07a40cc857702a639f406a40038022009c028810f00062454755851101823f4a001c0a5021e032428884f10d0e043c001911703560662064c10f1c72002c20440a5821e1684035c5130b5238e48b18ac480a3043c6db806b0005010631d807c804f07a4001c10f002203540f98003021a05e400280510262010411580770192009c3b28180804f001431f810d00a203541bb83d122b639448df8013004e14440d2887b07e209a405240c98c7e035418883190302398464b8e5104d246fc28881a507e202964d7800e80a30354016816a8083035408680710302077400281670c1e0692001c10f022e042c0998041001e1dcc09887731b1a071c15180d5000a000c0c980c308a20144352807118a229ac08a826b1a3d01461158077058a08ec7558d428083045c08580d513020012012c5af0ba61f04063820c80170094008800b07da0fcc1fb8fd3001e410c06381fd008208d4705831300ad010660682a51245002e028802503063b841f585bb07ca010460680c901de03b4074810906a200ac00581050b821a945358377014a0c048768cb904962094070410580820fac00580ef07e2004417e81048213089c4f3400b80820cfc00541058172133a064c01100a20fc41f5802500821be426a4051801e01440638025141e0102028c0110082003c00285af1c1607f44aa80d48083004402884d107e611e41f08943001e07dc0129043145201044d885590191014621883ed004a28a402840c9820a1432028c43d07820094008805107da0f7421880c90a1a3e54082cc0d016203f435285190055032600f88f91eb2001400f9109033a303438c86a50a3220dc0c98157029a0c7c519820a812338440ac4051893e03240088943001e38e409b85091d2e014406381091c1501461ee80c9026e3a5c28480511c72009424f84a30c0202e42f18c0d048620dc7bd81ef020a046411e8383049e0cec32d8bcf0c9202443a18724826f38e4012849f094618040648c0d025e04dc1f68eab158a394c121888c826f004401284d104860fcc0f6412f887a1562094c023030904160f8833f047a142465c40e182220824133400b80160382012c1050022250c01f843d004a003c029803f003e06bc0ac833f122207641368d72804b00440828943001e014c0ac803f003e23e411583ed087a10fc19a8c0d078204bc4468e0b04ea009443c813704420bec136853b02523e544138cab0b0a03ec058412f80a605640c481511c1504a61128c4e824703ec2864119873e0ffc6a78143188d041608284c907d60464007820f062609d41954119820a0fac264800f00a6382a084c0f3026635140948bf4820b08ac01f804721e60fc40d083c1000a442406a403f845600fc007400b8a12169c71c8cb91ec230342d385091c7232e4082800f018e002c26181190271002e71c8cb90206002c08c8fd3026d041687983f11159002e243800b032e0622070ce3900b60384616812920863772070ce3900b6041408490431855016e71c8c2f01c237b402d90431bbd038671c8c2f1a9a))) (q (q (ReplayFast.packedGroup 6 0x8ac019844d0d4a17dc35e809f020222a2019c00100120d0412b8326805f00040028009092a0572011c00102ba008c0ce40298c7a18fc0144023800a1144004826b092a0da4715822b0cea18f42f3401d816632240ae400d802202140c2400b808e1972004c00b003a002406a8013001a0a5401180b302ba062c01b81b28047002c00e800901aa004c00682950252028401780c0801b002c00e8009001a03ec06a833f04320ddc04383d1060e02ac01988b3011e03aa006c0db000a002400e800b0022003410c8377010e0f447b883070c2a02ac454899e801b002c00e800901aa004c01c800d00ee05ca006c01d0012035400981290016004482e8233048207ac04680448013008c00e8069001204340098001003a002c088818505c60032004c0690046002c00e8009030e064c00284e308a23bd43d187670aee046c115888b20250026002800900da08aa004c0090aee00140348ef5003a002c009805b009a07940278e7d016e079c0a99153184a2aec0d14009803a0014005801300b60104035807104561a9437c8a330bee1f242dd805106fa303402a88a911261e1c1a780e901c616ac00480d10a4a019c084819f09ba03e40878e25020e06b2038c00500db01a431f85b3237e01c2035c01d000a01a40a9806b0d121a941ac8d65045501ae00e800b02a60f44002804d00d21afc1ae8c0d00aa08ac2d9901314aa05ca034c023003a00440dd81a103fa062427180051c1638c471283130aee054c3b7822b0d4a0152025c011034200ec0484023809601a40c2817d004501a6025800b20be0eec01b8172809f1a9437c88a9019a0df435e404b8002175c059905f029d00be0e9811720ba013c0c6401d805e02a400e8827026900be0c0800b029604840088145000206dc809835d182a072c017804b2036049a025c2a30a9e003c035810f21b900be17188cf0cc618f40238029922608aa00ec14d0016052c00e8181002203540a280a9052e01e4194810f042a0974002802904561a9455b83c108ee020c147819f0cc2072c31e87eb0b3500a631f914d0512198200ec181001605340a581150ef60f04138810f01ea01a2006c04b0025002e005814d001a00440028145003a08ac8a6863f1c0a09a4330805305ba003c1168fcf08b20a9a00ec011000a06dc00e80a9028a1a944168e7e803b00440a280d508a21d9c11586a50306003c748863d14621aea006c021001600440a28005003a002c0a680a90ee600a40938135104e14cc07d85970aee0032014ce17001d00761158e0500a6044c007400b81ce001400e802f0052002c0088026801700a400580c1014641740d4806d08a2025477a87670c7a15dc3e4822a80db035412290cf00da054c2bb80be814700a482e8172805f0074002800b005e02860ef8ac904ad00be005802901aa3d5431b800f0b5e045c2718ef9021500760058029000a028406a801d0072029422380a3001600a40088233005e08e4238876701ae3f741e083cf0456085455b800e814b002c06a8039005200440528233005e08e403d8fdd042a03ac01483130016035c26e876f0a8a08ac70b8e6701ca0f040da40a58052028e7f8905d02c902860058029000a01f431b800f003a1144050401d81160072050c30501b61e9204ac45110ee00a2049c1f103be35ca00cc0b10d9e0062046d05d14de07aa045c1ad023e064a02fc011043a017a044cc890381021603a81a503fa0444171808511ee02ca042c0d518fa001203ac1110682017c03a8081822205e4675800480eb00040c2406180c205dc00880db00b207f401180ff00ea208c00780810222404c38d88ce81030774118406182ee42fc03084fc80ab002c03e821100b6224c35f86f90b4e0df402a405180a21f2203dc18b0aee15142cb40778216053c128804f221d01a608a811f024d019672a8349021e054c2af8ccf032d016e05a81e102c61ea2020c00b00810136005804d0083003c10b801100810136026800b09c60014009838121e6070403e8be5034e11447128e310ece054c2bb822b0bee1f2437c837d06fe22a407680558b5602ba026c0d5002500c6005809280270844005c02d0062004c005837f06fa1dcc0028029002201dc044808f002a297c0cd401580f60582009c03100161adc1bf837d0ee600a42c5801500261ba4066809523ba066c1a780a30d6e16ac06881cd11dd00562c587870d4e257c0e7401380620ddc3b9837d06fe002c19f8f810b161adc1b385ab019a02548ee8ccb033604941a780690026084c3f1400b80ca00a43b9804d00620dfc1bb800f1d56002c02d85a700a9004e007803f1a6a376400a801280b7142c343868f1b16224a02ac33f226a015407480ce80ab32e4614810f002a0072005c33f0016015402d4065809a00c41bb86e901b601940188377067e013406d86bb0dd201f41bf837d0ee616ac251825f07f216240578103185101360188377000a00a43b980770112006402680ff010a0204096846518fe147203bc00f0b5e01be271806f08a2158477c8579029d01be77c81a8806300b4018800500521dcc037807701120d5434486bc80ef003c13485af1f0a1144038c955035101be3b9800f000a16bc018826901a500c68998773001e00142d7835706a616c40a9816301121a3c344806f0c4a1afc35e86150aee18f482781a92032) (ReplayFast.packedGroup 5 0x64010800b0b2a155461a80db14d60bec0048341002205e46b581330aee34c435f8391132623e43e68a2d01d2005478c847c80570084014c01103fa406c04d40238c6e002401080db0682198416e892905a232bc1544021801614cc01080231f6e0432011c00b0a661654011810f1362048c09780f48047395400440218012008c0d285e10016165401485590a6610f401040298046002c2998029151a048a014c0090bc20692011c00b0a66002400e8e55021e00841e0859f08ee072c170401d801614cc00c8009002207f42cf8597039615dc0bc83191aae0d7481e40198032175c00540198016007407d8019088e01cc0754019803a002c00c800901f611c41e080f50a16043c2928fb91caa0612010ca8d01e9007600e800b0b2a0a0200ec01d0016002401183150b2a0cac0878719136241a418f81531fde151200ec0090046002c00e85d91d7a085470b8527004100760048023062a0074637832a803b002c2ca801d0aee1a7200ec00b003a0024011831501b60cac087802902a602ec22384730106065c0e5882d071100a6004800b0046036c00e882d0691008e0058595034a06140bb802309be0182011c0231c22002a011c1a5088e00ec0058595030a069402c806109ba03aa00ec00b0b2a002400881a103fa0c541948215003a026c549880d0043399c00783c1156e0014181822a803b0074005801103fa002418a832b021e06bc09180210aee260a010c01d002207f40048341017e054c01a8348803b002c2ca804a80170044005815900120084001801d035d0086008800b001239540fe401d925e382a005c01d004600840054023803a002c0028773001e0354271801901aa11447488e310c7a15dc021807c8033068c00481a50032263c0d44019834a002447681928017002400e8287000a02cc0ce81c5037e395475e803d042a002c00c800f0c6e423c115914d008e008c3b34019801602cc0048ebd1caa0674002801103ee014c2e686a5221207ec08781bf01f6048c07a843307ba0fb412b8519003205a4015400b8166002475e8e55007a043c00e8005001616bc3e083c103fe01bc07a400b842a06fc0e2819d050e003c31b908f045618fc8a687670016008e137844f0462088c07880f6803b00140048023005202cc0ce81b302ba0074171826b001e0a4c12c818a80530024002801101aa00bc0148381034e114472a876704561a9405684e31c1e25742bb81870d7e224c1ae854f1fa63ad40324029805e0354002800904d63e7c7c1835d005238ac31581950346114c1b08841182a086c387402f830a02040044023800a002400080b3037e057418a8023005e)) (q (ReplayFast.packedGroup 4 0x1e840078013042e00041e88a33004a3da414f40138022002c001802d003e003c00981f5018e022403a4013801e002c001802d003e0044009800100be05747aa83bb104e03ec2428fac8027003c82b80048013000411580030016007c2ac85150036239c20a803f01963822001c019000600a432c800b00ea06040bc800301b605dc0048523222d0026004800300c5003600680148013000c0098181002600c40044013830a05e41af8f2302a63854134801300161fa431281cb0715004e04081848007002c5f2800f2036000c2aa801701b612bc0098c6f0256081c06b8e55197e470c09386fb03e1004e0058013024e395475e810f042a017c297815e803300b400540038016005c016800320ba38cc0b240038022000c08e80ad0136176480988cf06ba18f40244017801630d425e85ca802b2f94007400b80161654010801d186a008400a801701ae002c00480db0b2e167c2bb86bf06ba05fa00bc00b005600242ca8021002a005c18a80db0a4e137c70b90f1001e01ec35d86bf0c7a0d740028023206e061a00bc1ad02da022c7194015803a008400585950aaa30d4004801501b639542cf81cb14d6131a00ac00b0042036c2ca80190706002414382fb14d630d42aa8015062a406c04b816500ae355c2cb8133058215f400b8d26802b) (q (ReplayFast.packedGroup 3 0x24bc1dd4009801600040068180800f000400580310006007c00880090456001c16280cb013900260018013001e0044000800b0062007c079801501aa00b400b801b06ba00243e4805d0c7a0a2c08b905f004e0eec0b980c70fdd0026001800b0062007c00980f3002a0354016801700361be435c801d0012136c174401d8026000c0058031003e03cc00a80d5005a005c00d86b9003a15dc352807f02a639f200ec0030016007c01880f3002a1c3437c84110ef9006e35286bd224a3094728915b064a026200bc37f0fe9005600085590125004e000833e80131a3c8e68e5106b1000600180090022002c00f802d000a) (ReplayFast.packedGroup 1 0x58be50032003c00380110006002c0028009003e000464481f510e90006000815b0296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30273 : (runProg 6 (evenMask 217) (s30273,get4 s30273 0) p30273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h90 h91 h94 h104 h107 h110 h116 h117 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30273 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4561,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5588,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z6785,Z1763,Z1763⟩,⟨(R Z2662 u116 116),(R Z7817 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4977 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5745 u124 124),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1957,(R Z6922 u28 28),Z1957,Z1957⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z422 65),(R Z5294 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R Z6062 u28 28),Z1222,Z1222⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7202,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨Z654,(R Z5432 u91 91),Z654,Z654⟩,⟨(R Z1600 u91 91),Z6466,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u43 Z2414 43),(R Z7472 u116 116),(R u43 Z2414 43),(R u43 Z2414 43)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4650,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z5645 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,(R Z6827 u116 116),Z1822,Z1822⟩,(R Z2691 u20 20)⟩,⟨⟨Z294,Z5015,Z294,Z294⟩,⟨Z1114,Z5780,Z1114,Z1114⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7038,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z3033 57)⟩,⟨⟨Z460,(R Z5334 u90 90),Z460,Z460⟩,⟨(R u57 Z1254 57),Z6146,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u43 Z2210 43) u171 171),Z7234,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,Z3548⟩,⟨⟨Z705,(R Z5458 u91 91),Z705,Z705⟩,⟨Z1659,(R Z6566 u28 28),Z1659,Z1659⟩,⟨(R u104 Z2485 104),(R Z7568 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4695 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z944 84),Z5669,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1859,Z6868,Z1859,Z1859⟩,Z2829⟩,⟨⟨(R u71 Z327 71),(R Z5054 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z5848 u117 117) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2069 104),(R Z7080 u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u12 Z550 12),(R Z5367 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1447,(R Z6286 u116 116),Z1447,Z1447⟩,⟨Z2256,(R Z7270 u116 116),Z2256,Z2256⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R Z5491 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6670,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z7639,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4932,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5698 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1908,Z6894,Z1908,Z1908⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z363 71),(R Z5243 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,Z5982,Z1196,Z1196⟩,⟨(R u57 Z2089 57),Z7145,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨Z626,(R Z5400 u90 90),Z626,Z626⟩,⟨Z1555,Z6378,Z1555,Z1555⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7333 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4068⟩,⟨⟨Z788,Z5529,Z788,Z788⟩,⟨Z1743,Z6741,Z1743,Z1743⟩,⟨(R Z2612 u116 116),(R Z7753 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5598,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u43 Z1782 43),Z6792,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2667,(R Z7828 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z264,Z4991,Z264,Z264⟩,⟨Z1077,(R Z5764 u117 117),Z1077,Z1077⟩,⟨(R u104 Z1966 104),(R Z6957 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z430 65),(R Z5301 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),(R Z6094 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2177,Z7207,Z2177,Z2177⟩,Z3498⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5443 u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6494 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2431,(R Z7491 u28 28),Z2431,Z2431⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4660 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5655,Z897,Z897⟩,⟨Z1832,(R Z6840 u28 28),Z1832,Z1832⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z298,(R Z5032 u117 117),Z298,Z298⟩,⟨(R Z1124 u94 94),(R Z5821 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z7044,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z488 u76 76),(R Z5346 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6174,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2244 43),(R Z7246 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3611⟩,⟨⟨(R u7 Z714 7),(R Z5465 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1677 1),Z6602,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7590 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4704 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R Z5683 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1873,(R Z6881 u116 116),Z1873,Z1873⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z331 71),(R (R Z5206 u90 90) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5857 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2073 104),(R Z7097 u28 28),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3319⟩,⟨⟨(R u12 Z557 12),(R Z5374 u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6314,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2260 12),Z7277,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3824⟩,⟨⟨(R u71 Z751 71),(R Z5496 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z6710 u116 116),Z1723,Z1723⟩,⟨Z2563,(R (R Z7650 u28 28) u116 116),Z2563,Z2563⟩,Z4400⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4941 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R (R Z5703 u117 117) u124 124),Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R Z6899 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u104 Z2914 104)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5250,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1205 u20 20),Z5998,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2100 57),(R Z7168 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3378⟩,⟨⟨Z632,(R Z5405 u90 90),Z632,Z632⟩,⟨Z1565,Z6398,Z1565,Z1565⟩,⟨Z2336,(R (R Z7360 u28 28) u116 116),Z2336,Z2336⟩,Z4092⟩,⟨⟨Z800,(R Z5549 u124 124),Z800,Z800⟩,⟨Z1750,Z6749,Z1750,Z1750⟩,⟨Z2619,(R Z7758 u28 28),Z2619,Z2619⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4581 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z5613 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),Z6799,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2672⟩,⟨⟨Z270,(R Z4998 u117 117),Z270,Z270⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5770 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),Z6978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u12 Z443 12),(R (R Z5315 u90 90) u91 91),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1235,Z6110,Z1235,Z1235⟩,⟨(R Z2187 u110 110),(R Z7213 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3506⟩,⟨⟨Z680,(R Z5448 u91 91),Z680,Z680⟩,⟨Z1638,Z6518,Z1638,Z1638⟩,⟨(R u127 Z2443 127),(R Z7512 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4668 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z5659 u117 117),Z909,Z909⟩,⟨(R u104 Z1845 104),Z6856,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z318 71),(R Z5040 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R Z5830 u124 124),Z1129,Z1129⟩,⟨(R u104 Z2057 104),Z7056,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5353 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1355,(R Z6194 u28 28),Z1355,Z1355⟩,⟨(R u43 Z2248 43),(R Z7253 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3641⟩,⟨⟨(R u7 Z722 7),(R (R Z5469 u91 91) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6626,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4716 u117 117) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),Z5688,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1879,Z6886,Z1879,Z1879⟩,(R u127 Z2860 127)⟩,⟨⟨(R u7 Z335 7),(R Z5212 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5866 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2077 104),(R Z7118 u28 28),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3325⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R (R Z5378 u90 90) u117 117),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1487,Z6334,Z1487,Z1487⟩,⟨(R (R Z2289 u107 107) u124 124),(R Z7290 u116 116),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,Z3868⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5504 u91 91) u117 117) u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1730,Z6717,Z1730,Z1730⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7716 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z4948 u90 90) u117 117),Z194,Z194⟩,⟨Z1044,Z5712,Z1044,Z1044⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6904,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u57 Z2940 57)⟩,⟨⟨Z387,(R Z5256 u124 124),Z387,Z387⟩,⟨Z1210,Z6018,Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z7188,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388⟩,⟨⟨Z644,(R (R Z5410 u90 90) u124 124),Z644,Z644⟩,⟨(R Z1579 u63 63),Z6418,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7445 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z4106 u117 117)⟩,⟨⟨(R Z807 u76 76),Z5572,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1755,Z6756,Z1755,Z1755⟩,⟨(R Z2634 u179 179),(R (R Z7766 u28 28) u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R Z4508 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4626,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z5632,Z873,Z873⟩,⟨(R Z1817 u107 107),(R Z6816 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2680⟩,⟨⟨Z289,Z5007,Z289,Z289⟩,⟨Z1103,(R Z5775 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z6997 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u12 Z453 12),(R (R Z5320 u90 90) u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1248 57),(R Z6130 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2195 43),(R Z7225 u116 116),(R u43 Z2195 43),(R u43 Z2195 43)⟩,Z3524⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5452 u91 91) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6542 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7527 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4685 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),Z5665,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1851 104),Z6863,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z322 71),(R Z5045 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5841 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2062 104),(R Z7072 u28 28),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5358 u90 90),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6218,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7258,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3661⟩,⟨⟨(R u71 Z736 71),(R (R Z5486 u91 91) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R Z6646 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2525 57),(R Z7621 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),Z5693,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1895,Z6890,Z1895,Z1895⟩,Z2878⟩,⟨⟨(R u7 Z340 7),(R (R Z5220 u91 91) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z5962,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2081 104),(R Z7133 u28 28),(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3352⟩,⟨⟨Z615,(R (R Z5395 u90 90) u124 124),Z615,Z615⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6362 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z7309,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,(R Z3967 u124 124)⟩,⟨⟨(R u12 Z777 12),Z5522,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1736,(R Z6729 u116 116),Z1736,Z1736⟩,⟨(R Z2607 u116 116),(R (R Z7746 u28 28) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4960 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z5730 u124 124),Z1054,Z1054⟩,⟨(R u104 Z1951 104),Z6910,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z402 1),Z5272,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1217,Z6034,Z1217,Z1217⟩,⟨Z2140,Z7195,Z2140,Z2140⟩,Z3445⟩,⟨⟨Z650,(R Z5419 u91 91),Z650,Z650⟩,⟨(R u127 Z1588 127),Z6446,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u43 Z2402 43),Z7461,(R u43 Z2402 43),(R u43 Z2402 43)⟩,(R Z4116 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5579 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z6763,Z1759,Z1759⟩,⟨Z2657,Z7799,Z2657,Z2657⟩,(R Z4545 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4562,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z5592,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z6786,Z1764,Z1764⟩,⟨(R Z2663 u116 116),(R Z7821 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z247,Z4985,Z247,Z247⟩,⟨(R Z1074 u117 117),(R (R Z5748 u117 117) u124 124),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1960,(R Z6936 u28 28),Z1960,Z1960⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z424 65),Z5295,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,Z6074,Z1223,Z1223⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7203,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3473⟩,⟨⟨Z657,(R Z5433 u91 91),Z657,Z657⟩,⟨Z1606,Z6478,Z1606,Z1606⟩,⟨(R Z2425 u63 63),(R Z7484 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R (R Z5648 u117 117) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1826,Z6832,Z1826,Z1826⟩,Z2735⟩,⟨⟨Z295,Z5016,Z295,Z295⟩,⟨Z1118,(R Z5781 u124 124),Z1118,Z1118⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7039,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨Z473,(R (R Z5336 u90 90) u117 117),Z473,Z473⟩,⟨(R u121 Z1279 121),Z6154,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u43 Z2212 43) u171 171),(R Z7236 u116 116),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,Z3550⟩,⟨⟨(R u7 Z707 7),(R Z5459 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6574,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,(R Z7578 u28 28),Z2487,Z2487⟩,(R Z4321 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4698,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),(R Z5670 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1862 104),Z6878,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2831⟩,⟨⟨(R u71 Z328 71),(R Z5202 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5850 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2070 104),Z7083,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u12 Z551 12),(R Z5368 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1461,Z6298,Z1461,Z1461⟩,⟨(R u12 Z2257 12),Z7272,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3799⟩,⟨⟨(R u71 Z746 71),(R (R Z5492 u91 91) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1717,(R Z6694 u116 116),Z1717,Z1717⟩,⟨(R u121 Z2548 121),(R Z7641 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4933 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5699,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1919,Z6895,Z1919,Z1919⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5245 u124 124),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1197,Z5986,Z1197,Z1197⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7154,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3372⟩,⟨⟨Z628,(R (R Z5401 u90 90) u124 124),Z628,Z628⟩,⟨Z1558,Z6386,Z1558,Z1558⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7341 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4080⟩,⟨⟨Z794,(R Z5530 u124 124),Z794,Z794⟩,⟨Z1744,Z6744,Z1744,Z1744⟩,⟨Z2613,(R Z7755 u28 28),Z2613,Z2613⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z5604 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6794,Z1788,Z1788⟩,⟨Z2668,(R Z7830 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z267,Z4992,Z267,Z267⟩,⟨Z1079,(R Z5766 u124 124),Z1079,Z1079⟩,⟨Z1969,(R Z6961 u28 28),Z1969,Z1969⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z431 65),(R Z5305 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z6098,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2183 u110 110),Z7208,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3500⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5444 u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6502,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u127 Z2435 127),(R Z7502 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R (R Z4254 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4665 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),Z5656,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,(R Z6841 u28 28),Z1833,Z1833⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z315 7),(R Z5034 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),Z5823,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z7049,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5347 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6178,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2245 43),(R Z7249 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3613⟩,⟨⟨(R u7 Z716 7),(R Z5466 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1678 1),Z6606,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,(R Z7591 u28 28),Z2507,Z2507⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4713 u117 117) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),Z5684,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1874,(R Z6883 u116 116),Z1874,Z1874⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z332 71),(R Z5209 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5858 u117 117) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2074 104),Z7107,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3321⟩,⟨⟨(R u12 Z559 12),(R Z5375 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6318,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2261 12),Z7287,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3825⟩,⟨⟨Z758,(R (R Z5497 u91 91) u124 124),Z758,Z758⟩,⟨Z1724,Z6713,Z1724,Z1724⟩,⟨Z2570,(R Z7687 u116 116),Z2570,Z2570⟩,Z4404⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4942 u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1032,(R Z5705 u124 124),Z1032,Z1032⟩,⟨(R Z1923 u117 117),Z6900,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u104 Z2920 104)⟩,⟨⟨(R u71 Z368 71),Z5251,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),Z6002,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2102 57),(R Z7170 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3382⟩,⟨⟨Z635,(R (R Z5406 u90 90) u124 124),Z635,Z635⟩,⟨Z1574,Z6406,Z1574,Z1574⟩,⟨Z2339,(R Z7401 u28 28),Z2339,Z2339⟩,Z4096⟩,⟨⟨Z804,(R Z5562 u117 117),Z804,Z804⟩,⟨Z1752,Z6750,Z1752,Z1752⟩,⟨Z2620,(R Z7763 u28 28),Z2620,Z2620⟩,(R Z4505 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4582 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z5615 u124 124),Z859,Z859⟩,⟨Z1814,(R Z6808 u28 28),Z1814,Z1814⟩,Z2674⟩,⟨⟨Z284,Z4999,Z284,Z284⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5771,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R Z6980 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z446,(R (R Z5316 u90 90) u91 91),Z446,Z446⟩,⟨(R u57 Z1239 57),Z6114,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u110 110),(R Z7217 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3517⟩,⟨⟨Z683,(R Z5449 u91 91),Z683,Z683⟩,⟨Z1640,Z6522,Z1640,Z1640⟩,⟨(R Z2449 u107 107),Z7518,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z915 u90 90),Z5660,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1846,Z6859,Z1846,Z1846⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z319 71),Z5042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5833 u117 117) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2058 104),Z7057,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z5355 u90 90),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1358,Z6202,Z1358,Z1358⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7254 u28 28),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3642⟩,⟨⟨(R u7 Z723 7),(R Z5470 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z6630,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z7596 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4722 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R Z5689 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1885,Z6887,Z1885,Z1885⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z336 7),(R Z5215 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5869 u117 117) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2078 104),Z7124,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3326⟩,⟨⟨Z599,(R (R Z5380 u90 90) u124 124),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6342 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7292 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,(R Z3914 u91 91)⟩,⟨⟨(R u12 Z771 12),(R (R Z5506 u91 91) u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1732,Z6719,Z1732,Z1732⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7737 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4446⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4950 u90 90) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5713 u117 117),Z1046,Z1046⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6905,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z392 1),(R Z5266 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z6022 u116 116),Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z7191,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨Z646,(R (R Z5412 u90 90) u117 117),Z646,Z646⟩,⟨Z1581,Z6422,Z1581,Z1581⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7449 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4108 u117 117)⟩,⟨⟨Z808,Z5574,Z808,Z808⟩,⟨Z1756,Z6757,Z1756,Z1756⟩,⟨(R Z2635 u179 179),(R Z7767 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4641 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z881,Z5633,Z881,Z881⟩,⟨Z1818,Z6817,Z1818,Z1818⟩,Z2683⟩,⟨⟨Z290,(R Z5008 u117 117),Z290,Z290⟩,⟨Z1105,Z5776,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R (R Z6999 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u12 Z454 12),(R (R Z5322 u90 90) u91 91),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u57 Z1250 57),Z6134,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u43 Z2196 43),Z7226,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3545⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5454 u91 91),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6546 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z7529 u28 28) u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4305 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4686 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),Z5666,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1853,Z6865,Z1853,Z1853⟩,(R Z2821 u117 117)⟩,⟨⟨(R u71 Z324 71),(R Z5047 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5843 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2064 104),Z7074,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5360 u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6226 u116 116),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2253,Z7261,Z2253,Z2253⟩,Z3663⟩,⟨⟨(R u71 Z739 71),(R Z5488 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z6650,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z7622,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5694 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,(R Z6891 u28 28),Z1897,Z1897⟩,Z2885⟩,⟨⟨(R u7 Z342 7),(R Z5233 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,Z5970,Z1177,Z1177⟩,⟨(R u104 Z2082 104),(R Z7134 u28 28),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3353⟩,⟨⟨Z620,(R Z5397 u90 90),Z620,Z620⟩,⟨(R Z1499 u125 125),Z6366,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7310 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z4056⟩,⟨⟨Z778,Z5524,Z778,Z778⟩,⟨Z1739,Z6731,Z1739,Z1739⟩,⟨(R Z2608 u116 116),(R Z7748 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4962 u91 91) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R Z5736 u124 124),Z1060,Z1060⟩,⟨(R u104 Z1953 104),(R Z6915 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u65 Z415 65),(R Z5273 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),Z6046,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2151,Z7198,Z2151,Z2151⟩,Z3446⟩,⟨⟨Z651,(R Z5424 u91 91),Z651,Z651⟩,⟨(R u127 Z1589 127),Z6450,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2405,Z7465,Z2405,Z2405⟩,(R Z4196 u91 91)⟩,⟨⟨(R u1 Z817 1),(R (R Z5582 u117 117) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z6779,Z1760,Z1760⟩,⟨Z2658,(R Z7801 u116 116),Z2658,Z2658⟩,(R Z4546 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z5595,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6789,Z1765,Z1765⟩,⟨(R Z2664 u116 116),Z7822,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z261,Z4986,Z261,Z261⟩,⟨(R Z1075 u117 117),(R Z5750 u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z1962 104),(R Z6949 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z427 65),(R Z5296 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z6078,Z1224,Z1224⟩,⟨Z2166,Z7204,Z2166,Z2166⟩,Z3489⟩,⟨⟨Z663,(R Z5436 u91 91),Z663,Z663⟩,⟨Z1614,(R Z6486 u116 116),Z1614,Z1614⟩,⟨Z2429,Z7485,Z2429,Z2429⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),(R Z5650 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,Z6835,Z1827,Z1827⟩,Z2738⟩,⟨⟨Z296,(R Z5017 u117 117),Z296,Z296⟩,⟨Z1121,(R (R Z5784 u117 117) u124 124),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z7040,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z484,(R (R Z5338 u90 90) u124 124),Z484,Z484⟩,⟨(R u121 Z1280 121),(R Z6162 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z7238 u28 28),Z2242,Z2242⟩,Z3551⟩,⟨⟨(R u7 Z710 7),(R Z5461 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z6586,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2489 104),(R Z7588 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4701 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z5680,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1868 u116 116),(R Z6879 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2832⟩,⟨⟨(R u71 Z329 71),(R Z5203 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5854,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2071 104),Z7084,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3317⟩,⟨⟨(R u12 Z553 12),(R (R Z5369 u90 90) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1464,Z6306,Z1464,Z1464⟩,⟨(R u12 Z2258 12),Z7274,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3800⟩,⟨⟨(R u71 Z748 71),(R Z5494 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,Z6698,Z1718,Z1718⟩,⟨(R Z2556 u117 117),(R Z7646 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4935 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5700 u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1920 u117 117),Z6897,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u104 Z2907 104)⟩,⟨⟨(R u71 Z365 71),Z5247,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1198,(R Z5990 u28 28),Z1198,Z1198⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7155,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3373⟩,⟨⟨Z629,(R Z5403 u90 90),Z629,Z629⟩,⟨Z1559,Z6390,Z1559,Z1559⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7343 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4082⟩,⟨⟨Z798,(R Z5540 u124 124),Z798,Z798⟩,⟨Z1746,Z6745,Z1746,Z1746⟩,⟨Z2616,(R Z7756 u28 28),Z2616,Z2616⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4574 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z5606 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1794,Z6795,Z1794,Z1794⟩,⟨Z2669,(R Z7842 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z268,Z4994,Z268,Z268⟩,⟨Z1082,Z5768,Z1082,Z1082⟩,⟨(R Z1975 u110 110),(R Z6972 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2962 121)⟩,⟨⟨Z436,(R (R Z5308 u117 117) u124 124),Z436,Z436⟩,⟨Z1228,Z6102,Z1228,Z1228⟩,⟨(R Z2185 u110 110),Z7209,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3501⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5446 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6506,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u127 Z2437 127),Z7508,(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R (R Z4256 u90 90) u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4666 u124 124),Z35,Z35⟩,⟨(R u84 Z903 84),Z5657,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,(R Z6844 u28 28),Z1834,Z1834⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z316 7),Z5036,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),Z5825,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R Z7051 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5350 u90 90) u124 124),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6182,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7250 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3632⟩,⟨⟨(R u7 Z719 7),(R Z5467 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z6614,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z7593 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4714 u117 117) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R Z5685 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1876,Z6884,Z1876,Z1876⟩,Z2858⟩,⟨⟨(R u71 Z333 71),(R Z5210 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5860 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2075 104),(R Z7108 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3322⟩,⟨⟨(R u12 Z561 12),(R Z5376 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1484,Z6322,Z1484,Z1484⟩,⟨(R u12 Z2262 12),(R Z7288 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3854⟩,⟨⟨(R u12 Z765 12),(R Z5500 u91 91),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1726,Z6714,Z1726,Z1726⟩,⟨Z2576,(R Z7693 u28 28),Z2576,Z2576⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4946 u90 90),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1038,Z5710,Z1038,Z1038⟩,⟨Z1924,Z6901,Z1924,Z1924⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5253,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1208 u20 20),Z6006,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2115 121),Z7176,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384⟩,⟨⟨Z637,(R (R Z5408 u90 90) u117 117),Z637,Z637⟩,⟨(R Z1577 u63 63),(R Z6410 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7413 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4098⟩,⟨⟨(R Z805 u76 76),(R Z5564 u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1753,Z6753,Z1753,Z1753⟩,⟨Z2623,(R (R Z7764 u28 28) u116 116),Z2623,Z2623⟩,(R Z4506 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4584 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z5628 u117 117),Z864,Z864⟩,⟨(R Z1815 u107 107),Z6810,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2677⟩,⟨⟨Z287,(R Z5000 u124 124),Z287,Z287⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5772 u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6988,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z450,(R (R Z5317 u90 90) u91 91),Z450,Z450⟩,⟨(R u57 Z1242 57),Z6118,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2193 43),Z7220,(R u43 Z2193 43),(R u43 Z2193 43)⟩,Z3519⟩,⟨⟨Z689,(R (R Z5450 u91 91) u117 117),Z689,Z689⟩,⟨Z1649,(R Z6526 u116 116),Z1649,Z1649⟩,⟨Z2454,(R Z7520 u116 116),Z2454,Z2454⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5661 u124 124),Z917,Z917⟩,⟨Z1848,Z6860,Z1848,Z1848⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z320 71),(R Z5043 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5835 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2059 104),(R Z7058 u28 28),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5356 u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1362 u28 28) u155 155),Z6206,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u43 Z2250 43),(R (R Z7255 u28 28) u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3645⟩,⟨⟨(R u7 Z725 7),(R (R Z5471 u91 91) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z6638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),(R Z7610 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4724 u124 124),Z88,Z88⟩,⟨(R u84 Z1007 84),Z5690,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1888,Z6888,Z1888,Z1888⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z337 7),(R Z5216 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5954,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2079 104),(R Z7129 u28 28),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3327⟩,⟨⟨Z602,(R Z5391 u90 90),Z602,Z602⟩,⟨(R (R Z1496 u94 94) u125 125),Z6354,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z7297 u28 28),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,Z3947⟩,⟨⟨Z774,(R Z5519 u124 124),Z774,Z774⟩,⟨Z1734,Z6720,Z1734,Z1734⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7739 u28 28) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4955 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z5714,Z1049,Z1049⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6906,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z396 1),Z5270,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),Z6026,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2128 121),(R Z7192 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨Z647,(R (R (R Z5413 u90 90) u117 117) u124 124),Z647,Z647⟩,⟨Z1582,Z6434,Z1582,Z1582⟩,⟨(R Z2347 u125 125),(R (R Z7451 u28 28) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4112⟩,⟨⟨(R Z809 u76 76),(R Z5575 u124 124),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1757,Z6760,Z1757,Z1757⟩,⟨(R Z2639 u179 179),(R (R Z7768 u28 28) u116 116),(R Z2639 u179 179),(R Z2639 u179 179)⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4642 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z5636 u124 124),Z882,Z882⟩,⟨Z1820,Z6818,Z1820,Z1820⟩,(R Z2689 u20 20)⟩,⟨⟨Z292,(R Z5010 u124 124),Z292,Z292⟩,⟨Z1108,(R Z5777 u124 124),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7014 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u57 Z1251 57),Z6138,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u43 Z2198 43),Z7227,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3546⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5456 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1657 u128 128),(R Z6554 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z7553,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4687 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z5667,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1855 104),Z6866,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2825⟩,⟨⟨(R u71 Z325 71),(R Z5049 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5845 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2067 104),Z7075,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u12 Z547 12),(R (R Z5361 u90 90) u124 124),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z6254 u28 28),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2254,Z7265,Z2254,Z2254⟩,Z3670⟩,⟨⟨(R u71 Z740 71),(R Z5489 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z6658,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z7633 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4362 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),Z5695,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,Z6892,Z1899,Z1899⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z361 71),Z5237,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5974,Z1182,Z1182⟩,⟨Z2083,(R (R Z7135 u28 28) u116 116),Z2083,Z2083⟩,Z3355⟩,⟨⟨Z621,(R Z5398 u90 90),Z621,Z621⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,⟨Z2295,(R Z7322 u28 28),Z2295,Z2295⟩,(R Z4058 u90 90)⟩,⟨⟨Z782,Z5526,Z782,Z782⟩,⟨Z1740,Z6733,Z1740,Z1740⟩,⟨(R Z2610 u116 116),(R Z7750 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4476⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4964 u91 91) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5738,Z1070,Z1070⟩,⟨(R u104 Z1954 104),Z6918,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z418 65),(R Z5275 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),Z6054,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7200 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨Z652,(R (R Z5429 u91 91) u124 124),Z652,Z652⟩,⟨(R u127 Z1594 127),(R Z6454 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u43 Z2406 43),(R Z7466 u116 116),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z4200⟩,⟨⟨(R u1 Z821 1),(R Z5584 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1761,Z6782,Z1761,Z1761⟩,⟨(R Z2660 u116 116),(R Z7813 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4547 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4564,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z5596 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u43 Z1773 43),(R Z6791 u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2665,Z7827,Z2665,Z2665⟩⟩,⟨⟨Z262,(R Z4989 u124 124),Z262,Z262⟩,⟨Z1076,Z5761,Z1076,Z1076⟩,⟨(R u104 Z1963 104),Z6955,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z428 65),Z5298,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),Z6086,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2171,(R Z7205 u28 28),Z2171,Z2171⟩,Z3495⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5441 u91 91) u124 124),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6490,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u127 Z2430 127),(R Z7486 u116 116),(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4658 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z5653,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,(R Z6837 u116 116),Z1828,Z1828⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z297,(R Z5019 u124 124),Z297,Z297⟩,⟨(R Z1123 u94 94),(R Z5786 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R Z7043 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3079⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5345 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6170,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u43 Z2243 43),Z7244,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3609⟩,⟨⟨(R u7 Z713 7),(R (R Z5462 u91 91) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z6594 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2498 104),(R Z7589 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R Z4323 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4702 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z969 u91 91),Z5681,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,Z6880,Z1871,Z1871⟩,Z2848⟩,⟨⟨(R u71 Z330 71),(R (R Z5204 u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5855 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2072 104),(R Z7085 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3318⟩,⟨⟨(R u12 Z555 12),(R (R Z5371 u90 90) u124 124),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6310 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2259,(R Z7276 u116 116),Z2259,Z2259⟩,Z3823⟩,⟨⟨(R u71 Z749 71),(R (R Z5495 u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,(R Z6702 u116 116),Z1720,Z1720⟩,⟨Z2560,(R Z7648 u28 28),Z2560,Z2560⟩,Z4396⟩⟩,⟨⟨⟨Z141,(R Z4940 u90 90),Z141,Z141⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5702 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1921 u117 117),Z6898,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2908⟩,⟨⟨(R u71 Z366 71),Z5248,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),Z5994,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7156 u116 116),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3375⟩,⟨⟨Z631,(R (R Z5404 u90 90) u117 117),Z631,Z631⟩,⟨Z1564,(R Z6394 u116 116),Z1564,Z1564⟩,⟨Z2334,(R Z7358 u28 28),Z2334,Z2334⟩,Z4084⟩,⟨⟨Z799,(R Z5547 u117 117),Z799,Z799⟩,⟨Z1749,(R Z6746 u116 116),Z1749,Z1749⟩,⟨Z2618,(R (R Z7757 u28 28) u116 116),Z2618,Z2618⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4576 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5611,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z6796 u28 28),Z1797,Z1797⟩,Z2671⟩,⟨⟨Z269,Z4996,Z269,Z269⟩,⟨Z1088,Z5769,Z1088,Z1088⟩,⟨Z1977,Z6974,Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨Z440,(R Z5310 u124 124),Z440,Z440⟩,⟨Z1232,Z6106,Z1232,Z1232⟩,⟨Z2186,Z7211,Z2186,Z2186⟩,Z3505⟩,⟨⟨Z679,(R Z5447 u91 91),Z679,Z679⟩,⟨Z1637,Z6510,Z1637,Z1637⟩,⟨(R u127 Z2441 127),(R Z7510 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4667 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z5658,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1838,(R (R Z6846 u28 28) u116 116),Z1838,Z1838⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z317 7),Z5037,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R Z5826 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z7054,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z491 u90 90),(R Z5352 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6190,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2247 43),(R Z7251 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R Z5468 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z6622 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z7594 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4715 u117 117) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),Z5687,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1877,Z6885,Z1877,Z1877⟩,(R u127 Z2859 127)⟩,⟨⟨Z334,(R Z5211 u91 91),Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5864 u117 117) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2076 104),Z7114,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3323⟩,⟨⟨(R u12 Z564 12),(R Z5377 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1485,Z6326,Z1485,Z1485⟩,⟨Z2279,Z7289,Z2279,Z2279⟩,Z3866⟩,⟨⟨Z768,(R (R Z5501 u91 91) u124 124),Z768,Z768⟩,⟨Z1729,Z6716,Z1729,Z1729⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7695 u28 28) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4412⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4947 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1041,Z5711,Z1041,Z1041⟩,⟨Z1931,Z6903,Z1931,Z1931⟩,(R u57 Z2939 57)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5254 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1209 84),Z6014,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),(R Z7178 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨Z641,(R Z5409 u90 90),Z641,Z641⟩,⟨(R Z1578 u63 63),Z6414,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7440,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4100⟩,⟨⟨(R Z806 u76 76),(R Z5570 u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1754,(R Z6754 u28 28),Z1754,Z1754⟩,⟨Z2632,(R Z7765 u28 28),Z2632,Z2632⟩,(R Z4507 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4624,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z869,(R Z5630 u124 124),Z869,Z869⟩,⟨(R Z1816 u107 107),Z6811,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2678⟩,⟨⟨Z288,Z5006,Z288,Z288⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5774,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),(R Z6990 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3018⟩,⟨⟨(R u12 Z452 12),(R (R Z5319 u90 90) u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1245 57),Z6126,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2194 43),Z7223,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3521⟩,⟨⟨(R Z700 u110 110),(R Z5451 u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6538 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7523 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4678 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,Z5664,Z932,Z932⟩,⟨(R u104 Z1849 104),(R Z6861 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z321 71),Z5044,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5839 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2061 104),Z7062,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5357 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6210,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7256 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3649⟩,⟨⟨(R u71 Z733 71),(R Z5481 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),Z6642,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),Z7612,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4924,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5691 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,Z6889,Z1893,Z1893⟩,(R Z2874 u117 117)⟩,⟨⟨(R u7 Z339 7),(R (R Z5218 u91 91) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5958,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2080 104),(R Z7130 u28 28),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3351⟩,⟨⟨Z609,(R (R Z5393 u90 90) u117 117),Z609,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),Z6358,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z7308,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,(R Z3966 u124 124)⟩,⟨⟨(R u12 Z776 12),Z5521,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1735,Z6724,Z1735,Z1735⟩,⟨Z2605,(R Z7742 u28 28),Z2605,Z2605⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4956 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R Z5715 u124 124),Z1051,Z1051⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6908,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z398 1),Z5271,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),Z6030,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2136,Z7194,Z2136,Z2136⟩,Z3443⟩,⟨⟨Z649,(R (R Z5415 u90 90) u124 124),Z649,Z649⟩,⟨(R u127 Z1583 127),(R Z6442 u116 116),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2401,Z7454,Z2401,Z2401⟩,(R Z4114 u124 124)⟩,⟨⟨(R Z810 u76 76),Z5578,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1758,(R Z6762 u116 116),Z1758,Z1758⟩,⟨Z2652,(R Z7780 u116 116),Z2652,Z2652⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4644 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,(R Z5641 u124 124),Z884,Z884⟩,⟨Z1821,Z6822,Z1821,Z1821⟩,(R Z2690 u20 20)⟩,⟨⟨Z293,Z5014,Z293,Z293⟩,⟨Z1112,(R Z5779 u117 117),Z1112,Z1112⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7016,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨Z459,(R (R (R Z5325 u90 90) u91 91) u124 124),Z459,Z459⟩,⟨(R u57 Z1253 57),Z6142,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u43 Z2207 43),Z7232,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3547⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5457 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z6562 u28 28) u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7563,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4308 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4688 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R Z5668 u117 117),Z943,Z943⟩,⟨(R u104 Z1857 104),(R Z6867 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2826⟩,⟨⟨(R u71 Z326 71),(R (R Z5052 u117 117) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5847 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2068 104),Z7078,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u12 Z548 12),(R Z5363 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124),Z6262,(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124)⟩,⟨(R u12 Z2255 12),Z7269,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3750⟩,⟨⟨(R u71 Z742 71),(R (R Z5490 u91 91) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z6666 u116 116),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z7635,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4364 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4931,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5696 u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1902,Z6893,Z1902,Z1902⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),Z5240,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1191,Z5978,Z1191,Z1191⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7136 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3357⟩,⟨⟨Z625,(R (R Z5399 u90 90) u117 117),Z625,Z625⟩,⟨Z1554,Z6374,Z1554,Z1554⟩,⟨Z2310,Z7332,Z2310,Z2310⟩,(R Z4064 u91 91)⟩,⟨⟨Z787,(R Z5528 u117 117),Z787,Z787⟩,⟨Z1741,(R Z6738 u28 28),Z1741,Z1741⟩,⟨Z2611,(R (R Z7752 u28 28) u116 116),Z2611,Z2611⟩,Z4485⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4975 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5741 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1956,Z6920,Z1956,Z1956⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z421 65),(R Z5290 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),Z6058,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7201,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨Z653,(R Z5431 u91 91),Z653,Z653⟩,⟨(R u127 Z1595 127),Z6462,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u43 Z2408 43),Z7470,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z4216⟩,⟨⟨(R u1 Z823 1),Z5587,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z6783 u28 28),Z1762,Z1762⟩,⟨(R Z2661 u116 116),(R Z7815 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4548 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30273 ok30273)
