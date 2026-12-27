import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31654 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116992773347000344) (lf 90117) (lf 90117)) (node (lf 87046201075363972785569808) (lf 954863184077553718) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 48933166964745) (lf 1103472078725873686) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056429) (lf 130851816718356) (lf 2056429) (lf 2056429))) (node (node (lf 1138699) (lf 8412526031313100505116) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 136352327336000) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 1130507971215212582) (lf 14698586323) (lf 14698586323)) (node (lf 3244331) (lf 972881979022753824) (lf 3244331) (lf 3244331))) (node (node (lf 10134659219) (lf 1116992774689177644) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 1026932872743518284) (lf 12953460881) (lf 12953460881)) (node (lf 1126020317460381850) (lf 1130534361507938372) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 85769423388683) (lf 130856782774366) (lf 85769423388683) (lf 85769423388683))) (node (node (lf 118757524684948) (lf 1116998272784269364) (lf 118757524684948) (lf 118757524684948)) (node (lf 864796144030826654) (lf 1130488177992351752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16644882660) (lf 7305604284502109274124) (lf 16644882660) (lf 16644882660)) (lf 116557561544788))) (node (node (node (lf 1335431) (lf 864774698855563288) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1035927977370370102) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1130493676758532122) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3195139) (lf 96767089967126) (lf 3195139) (lf 3195139))) (node (node (lf 95118293049477) (lf 1026906483658801180) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299309580) (lf 8412724209487914467392) (lf 26391299309580) (lf 26391299309580)) (node (lf 119311307415701) (lf 1130512369530224682) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227975) (lf 96768163708966) (lf 3227975) (lf 3227975))) (node (node (lf 83418980732527781374738436) (lf 918828887084433452) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 29140413874196) (lf 1008922872280514644) (lf 29140413874196) (lf 29140413874196)) (node (lf 122610177917086) (lf 630578716770140168) (lf 122610177917086) (lf 122610177917086)) (lf 864790088797028363)) (node (node (lf 981871590655615114) (lf 1117009267900710964) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033746499) (lf 1103490769484300296) (lf 5033746499) (lf 5033746499)) (node (lf 62129856897103) (lf 7453250294686092181516) (lf 62129856897103) (lf 62129856897103)) (lf 7517061131))) (node (node (node (lf 4630618117) (lf 954846691000483864) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 16643588154) (lf 15369281669) (lf 15369281669)) (node (lf 15906480269) (lf 138000520839200) (lf 15906480269) (lf 15906480269)) (node (lf 3326221) (lf 10335027226) (lf 3326221) (lf 3326221))) (node (node (lf 1302673) (lf 1117004868243521564) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1008922871206674504) (lf 3288719399) (lf 3288719399)) (node (lf 6510288981) (lf 1130522265537675312) (lf 6510288981) (lf 6510288981)) (node (lf 702645114081869848) (lf 130853293113386) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 6641530511650192507012) (lf 1117009267363840044) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 8486529214475047567450) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 9127067656) (lf 7181492323) (lf 7181492323)) (lf 9060286522)) (node (node (lf 10537353356) (lf 136351522308148) (lf 10537353356) (lf 10537353356)) (node (lf 55530505183301) (lf 1103478675124649996) (lf 55530505183301) (lf 55530505183301)) (node (lf 679987) (lf 8191210129628363997196) (lf 679987) (lf 679987)) (lf 1116978479695626264))) (node (node (node (lf 73735) (lf 1026904285441196056) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 1026943867054456890) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 1103486373316771876) (lf 16040714443) (lf 16040714443)) (node (lf 3277083) (lf 7969885237237047148570) (lf 3277083) (lf 3277083))) (node (node (lf 3288473613) (lf 1117018062383251484) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 125351439925320) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007576) (lf 16846143582) (lf 136354476007576) (lf 136354476007576)) (node (lf 1035911486239457304) (lf 118760007204926) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 1253401) (lf 819754093060210740) (lf 1253401) (lf 1253401)) (node (lf 32438948806682) (lf 136354475098208) (lf 32438948806682) (lf 32438948806682)) (node (lf 9003074083391570215076) (lf 8191210127429340741640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1026926274868150283)) (node (node (lf 14966579355) (lf 8412580088802280210486) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839556) (lf 1103472078591655956) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1728691) (lf 7231817312605183361044) (lf 1728691) (lf 1728691)) (lf 8043591147639215128600)))) (node (node (node (node (lf 286731) (lf 1026904284635545624) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 8486484158687564480566) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 1130500273559961622) (lf 58829979623499) (lf 58829979623499)) (node (lf 140754267570412) (lf 8191237155624174780436) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 614411) (lf 819740897981153308) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 8265096213702441074752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 1130514568285077542) (lf 14698569875) (lf 14698569875)) (node (lf 3211569) (lf 93469494558756) (lf 3211569) (lf 3211569))) (node (node (lf 10403111059) (lf 981879282807029804) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1117019165116121164) (lf 3959857203) (lf 3959857203)) (node (lf 6510338139) (lf 1130525565549002822) (lf 6510338139) (lf 6510338139)) (node (lf 94561892663307) (lf 7969885257028256448574) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 1269787) (lf 1035926877187407924) (lf 1269787) (lf 1269787)) (node (lf 4362584112) (lf 1130493675550572552) (lf 4362584112) (lf 4362584112)) (node (lf 60480320979018) (lf 9395503116) (lf 60480320979018) (lf 60480320979018)) (lf 119853881704455))) (node (node (node (lf 1597579) (lf 1026904284635660312) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 954868679756480570) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 16845586458) (lf 1679437) (lf 1679437)) (node (lf 3293443) (lf 111060741341206) (lf 3293443) (lf 3293443))) (node (node (lf 6346382602072256233604) (lf 8043645193033766928412) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1117015865775882304) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 1103503965905731626) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244363) (lf 111061815083046) (lf 3244363) (lf 3244363))) (node (node (lf 117108525670547) (lf 1026915279751938092) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 1026937270790029396) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332622901280) (lf 76974940848136) (lf 53332622901280) (lf 53332622901280)) (lf 981883680853491723)) (node (node (lf 18143888236565) (lf 1117012566435643444) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1103500665089097736) (lf 13624713411) (lf 13624713411)) (node (lf 7449960527) (lf 96766418878476) (lf 7449960527) (lf 7449960527)) (lf 16644137072))) (node (node (node (lf 9463472261) (lf 8412697165899917639704) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 136353132675130) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214727) (lf 134703328296992) (lf 5302214727) (lf 5302214727)) (node (lf 3260687) (lf 91269800181786) (lf 3260687) (lf 3260687))) (node (node (lf 1433739) (lf 954848890426392604) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 116555749425224) (lf 4228243499) (lf 4228243499)) (node (lf 6510288921) (lf 1130534360165761072) (lf 6510288921) (lf 6510288921)) (node (lf 819738704393715736) (lf 8781505956480817807402) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 7822230220957683957892) (lf 981879284283686956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161190) (lf 1035947768177016922) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504007331) (lf 91268592222216) (lf 15504007331) (lf 15504007331)) (lf 119856096297018)) (node (node (lf 2214846491) (lf 954863182198292534) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 1130507969470382092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007267) (lf 8781541968785162420236) (lf 2007267) (lf 2007267)) (lf 774702703623634968))) (node (node (node (lf 1122439) (lf 83570400772120) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 1035953265466703930) (lf 1368229) (lf 1368229)) (node (lf 15101190349) (lf 1130512369127571492) (lf 15101190349) (lf 15101190349)) (node (lf 3244321) (lf 11006148640) (lf 3244321) (lf 3244321))) (node (node (lf 9731940489) (lf 136349911695388) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 126451354222664) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 1130511271360757822) (lf 52232909840411) (lf 52232909840411)) (node (lf 136349643530264) (lf 111063828348996) (lf 136349643530264) (lf 136349643530264))) (node (node (lf 48930482233367) (lf 8486322028001467220020) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362592315) (lf 1117019166726733924) (lf 4362592315) (lf 4362592315)) (node (lf 60480052543558) (lf 7010429357724455305228) (lf 60480052543558) (lf 60480052543558)) (lf 105560632983563)) (node (node (lf 999903581552459926) (lf 1116998272918487094) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630151028807) (lf 1103478675661520916) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007253) (lf 882786895388737556) (lf 2007253) (lf 2007253)) (lf 810731503327019032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349642866712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8412724203990356328502) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130507970141470742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 770110) (lf 84672461881366) (lf 770110) (lf 770110))) (node (node (lf 1663115) (lf 8043600157037493141532) (lf 1663115) (lf 1663115)) (node (lf 94569476931722) (lf 954868681635692608) (lf 94569476931722) (lf 94569476931722)) (node (lf 48384216547396) (lf 1130525563401519142) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244351) (lf 104464611000356) (lf 3244351) (lf 3244351))) (node (node (lf 14161240211) (lf 94565516656684) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 8265123246295321624660) (lf 3959840787) (lf 3959840787)) (node (lf 778271) (lf 1130525565817438282) (lf 778271) (lf 778271)) (node (lf 1008900880973791243) (lf 8781623061066245931070) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 85231410240267290920763402) (lf 8412634130898297126964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567408) (lf 1130496974085505032) (lf 12953567408) (lf 12953567408)) (node (lf 15906676941) (lf 90169349013516) (lf 15906676941) (lf 15906676941)) (lf 123152819290123))) (node (node (node (lf 7158066364012550996100) (lf 136349642981400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 1035933474257109050) (lf 15369281699) (lf 15369281699)) (node (lf 13758980293) (lf 1130512368456482842) (lf 13758980293) (lf 13758980293)) (node (lf 3227913) (lf 7305766419586253045782) (lf 3227913) (lf 3227913))) (node (node (lf 7527046286980775231620) (lf 954848888547246108) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 1035933474525855808) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973270551) (lf 16845766704) (lf 5973270551) (lf 5973270551)) (node (lf 3244399) (lf 7231979452087373643814) (lf 3244399) (lf 3244399))) (node (node (lf 117108525703317) (lf 8412634126500250615852) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152566636692) (lf 1117019165652992084) (lf 134152566636692) (lf 134152566636692)) (node (lf 141302345490649) (lf 81372987424776) (lf 141302345490649) (lf 141302345490649)) (lf 98963563118603)) (node (node (lf 144131132739452940) (lf 1117015864970575924) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 14161600707) (lf 1130534357481406472) (lf 14161600707) (lf 14161600707)) (node (lf 16040706222) (lf 108861046964236) (lf 16040706222) (lf 16040706222)) (lf 7084252369413516525592))) (node (node (node (lf 10000375941) (lf 1117012564556595224) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1035944469373550650) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 138003608223776) (lf 7449731143) (lf 7449731143)) (node (lf 3227925) (lf 104463939911706) (lf 3227925) (lf 3227925))) (node (node (lf 1695879) (lf 8486484144393913319452) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 119854284357704) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930389) (lf 16845930564) (lf 136904298930389) (lf 136904298930389)) (node (lf 954846692946640920) (lf 111062486171696) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 84022336846697872777953286) (lf 1117015864433705004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 136354072494170) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778798148) (lf 108860778528776) (lf 6778798148) (lf 6778798148)) (lf 126453166161978)) (node (node (lf 2080595991) (lf 1035927976698921014) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1130514566540247052) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023651) (lf 8781650055176219508748) (lf 2023651) (lf 2023651)) (lf 8412490000317058220056))) (node (node (node (lf 1122313) (lf 774704902646890524) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 126451354222650) (lf 11879620745) (lf 11879620745)) (node (lf 13826097296) (lf 1103503965503078436) (lf 13826097296) (lf 13826097296)) (node (lf 3227941) (lf 1071953475719790624) (lf 3227941) (lf 3227941))) (node (node (lf 1187977) (lf 810742498443296812) (lf 1187977) (lf 1187977)) (node (lf 11215908654132681342992) (lf 16643915848) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51683154018330) (lf 1130522266477199422) (lf 51683154018330) (lf 51683154018330)) (node (lf 85771235573788) (lf 111063962566726) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 48929945329673) (lf 1035926877187293236) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592287) (lf 126451354255462) (lf 4362592287) (lf 4362592287)) (node (lf 16577781959) (lf 6493929530858903093260) (lf 16577781959) (lf 16577781959)) (lf 125353386082376)) (node (node (lf 35736342732825) (lf 100063074910262) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217785703672605851654) (lf 1130507970007253012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781943) (lf 91269397528596) (lf 16577781943) (lf 16577781943)) (lf 819738699897421848)))) (node (node (node (node (lf 1335429) (lf 8265006119719660945432) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1026920777712959542) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 1130514567211335702) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248821441) (lf 90170020102166) (lf 17248821441) (lf 17248821441))) (node (node (lf 81000833945388945089052676) (lf 819740901605031964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8486484164185122619456) (lf 26941055131661) (lf 26941055131661)) (node (lf 48384216432660) (lf 16845717546) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227973) (lf 130852890460196) (lf 3227973) (lf 3227973))) (node (node (lf 46731190542357) (lf 8043645201829859950636) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 981901274516242516) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926708908190) (lf 1103512765488545886) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 94565113888779)) (node (node (lf 120407194837147) (lf 8265096207105371308084) (lf 120407194837147) (lf 120407194837147)) (node (lf 17181450416) (lf 16845438984) (lf 17181450416) (lf 17181450416)) (node (lf 1957999) (lf 8191102043237306908684) (lf 1957999) (lf 1957999)) (lf 136354743484427))) (node (node (node (lf 2483101701) (lf 8043735262827291246616) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 123151745351738) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 134701180551200) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195149) (lf 8191237156723686408214) (lf 3195149) (lf 3195149))) (node (node (lf 385055) (lf 85769423749148) (lf 385055) (lf 385055)) (node (lf 1062944631225090188) (lf 136352327663680) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51682952757318) (lf 1103490772168654896) (lf 51682952757318) (lf 51682952757318)) (node (lf 3219847) (lf 108863060230186) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 8265096202707324796972) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088551858214) (lf 8412724223781565628506) (lf 34088551858214) (lf 34088551858214)) (node (lf 1859683) (lf 675614713043927048) (lf 1859683) (lf 1859683)) (lf 864791193341919286)) (node (node (lf 17594132365324) (lf 1035926877456089140) (lf 17594132365324) (lf 17594132365324)) (node (lf 8338874188302428700867) (lf 1103472078054785036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584202800) (lf 130851279847436) (lf 7584202800) (lf 7584202800)) (lf 8412417942723020161048))) (node (node (node (lf 13221666949) (lf 1008889886931681304) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 1035947767908483130) (lf 11745419427) (lf 11745419427)) (node (lf 1827023) (lf 1103478676735262756) (lf 1827023) (lf 1827023)) (node (lf 3293463) (lf 118757591285786) (lf 3293463) (lf 3293463))) (node (node (lf 7600842271574581133446) (lf 8486511165991677591580) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 123152416637000) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007636) (lf 16845979722) (lf 136354476007636) (lf 136354476007636)) (node (lf 1008889888475185176) (lf 8781623053369664536624) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 711652314142883974) (lf 1035922479812231212) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 32439015923739) (lf 1117018066946654304) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789637) (lf 130851011411976) (lf 15369789637) (lf 15369789637)) (lf 16643473415)) (node (node (lf 6375596055) (lf 864791188845625398) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839618) (lf 1130534357749841932) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2056403) (lf 7453160227091591118868) (lf 2056403) (lf 2056403)) (lf 6715425574329711493144))) (node (node (node (lf 9740205143287027277830) (lf 6715425576528734748700) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 954868679756546112) (lf 96768164659336) (lf 96768164659336)) (node (lf 1728595) (lf 1103478676869480486) (lf 1728595) (lf 1728595)) (node (lf 3260711) (lf 13556596768) (lf 3260711) (lf 3260711))) (node (node (lf 1812111379) (lf 819749695013699628) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1117009269511323724) (lf 11879702701) (lf 11879702701)) (node (lf 120410684874907) (lf 1130512371275055172) (lf 120410684874907) (lf 120410684874907)) (node (lf 954848888546885643) (lf 118760812511306) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 119307280507017) (lf 8412580087702768582708) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115691372703) (lf 1103458883646619656) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711999717) (lf 6272586616372495335436) (lf 16711999717) (lf 16711999717)) (lf 9060614216)) (node (node (lf 53330676293657) (lf 1117004869988352054) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457663250566) (lf 1130525562193559572) (lf 126457663250566) (lf 126457663250566)) (node (lf 17249018073) (lf 108861583835156) (lf 17249018073) (lf 17249018073)) (lf 8412535036313332006936))))) (node (node (node (node (node (lf 155653) (lf 864774695634288664) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1117009268034928694) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 1130493676490096662) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105589) (lf 8191210134026410508308) (lf 2105589) (lf 2105589))) (node (node (lf 106507) (lf 8486313007608072929308) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 7822338327135587500096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 1103489671985922086) (lf 14295916739) (lf 14295916739)) (node (lf 3309867) (lf 999906875724562464) (lf 3309867) (lf 3309867))) (node (node (lf 10403094675) (lf 864785690750566444) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1117018065604477004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956382669815962) (lf 1130514570432561222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136349911965724) (lf 7305793463174249873470) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 972861642219094152) (lf 954862082686779444) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015575691422) (lf 134699301470216) (lf 105015575691422) (lf 105015575691422)) (node (lf 61030076801099) (lf 7453178237092054122508) (lf 61030076801099) (lf 61030076801099)) (lf 1008926169741606923))) (node (node (node (lf 1597575) (lf 918817891968155672) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 136351656525878) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982156300426) (lf 1130494776270176282) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3219847) (lf 104463671476246) (lf 3219847) (lf 3219847))) (node (node (lf 112710479093893) (lf 136349911302172) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741830492172) (lf 8486511185782886891584) (lf 24741830492172) (lf 24741830492172)) (node (lf 1098997070630109380) (lf 1130514568553513002) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293511) (lf 104464745218086) (lf 3293511) (lf 3293511))) (node (node (lf 99516071190675) (lf 954857684640268332) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557179428) (lf 1117015867118059604) (lf 3557179428) (lf 3557179428)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (lf 918833285130780683)) (node (node (lf 981870491076804746) (lf 8265123228703135580212) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5570650179) (lf 1130512367248523272) (lf 5570650179) (lf 5570650179)) (node (lf 62129856897071) (lf 7969759128750899150860) (lf 62129856897071) (lf 62129856897071)) (lf 16643866635))) (node (node (node (lf 2483200005) (lf 954846691403137048) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 954875276826345530) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 2007072) (lf 130305886822541) (lf 130305886822541)) (node (lf 3162383) (lf 855768595756744730) (lf 3162383) (lf 3162383))) (node (node (lf 1433745) (lf 8043735265026314502172) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 1026937269984591944) (lf 4228259887) (lf 4228259887)) (node (lf 5973385289) (lf 1103503966308384816) (lf 5973385289) (lf 5973385289)) (node (lf 774702701744422923) (lf 7231979454286396899370) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 7822122132367603810436) (lf 8265123224305089069100) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322647) (lf 1026940568922259546) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789635) (lf 6272631650169745866760) (lf 15369789635) (lf 15369789635)) (lf 116557561364538)) (node (node (lf 86321998758028) (lf 136351522357300) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042054213) (lf 1130500272888872972) (lf 55531042054213) (lf 55531042054213)) (node (lf 6577340466) (lf 8781505939988143390732) (lf 6577340466) (lf 6577340466)) (lf 6641602569237720039448))) (node (node (node (lf 188423) (lf 1117018062114816024) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 1035951066443415610) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 1130507971080994852) (lf 14966972615) (lf 14966972615)) (node (lf 3326235) (lf 8191246166121964421146) (lf 3326235) (lf 3326235))) (node (node (lf 2214731785) (lf 1035913683316555804) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 125351842578504) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454554264) (lf 16443621486) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 83572212711448) (lf 122058542137406) (lf 83572212711448) (lf 83572212711448))) (node (node (lf 18143619768341) (lf 7822239241346715402292) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 136354475147360) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8191246156226359771144) (lf 1892455) (lf 1892455)) (lf 105560230330375)) (node (node (lf 12819095703) (lf 8486367065097252634678) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1130493676355878932) (lf 1630279) (lf 1630279)) (node (lf 9224480056518695862450) (lf 7305604288900155785236) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8264952076524132401176)))) (node (node (node (node (lf 286739) (lf 1035911484024504344) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 981884781439172662) (lf 3422871587) (lf 3422871587)) (node (lf 58829979639883) (lf 16442900502) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449862207) (lf 7969885233938512265236) (lf 7449862207) (lf 7449862207))) (node (node (lf 1155211) (lf 7084369465202851627036) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 8412670166292385923136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981901281160872082) (lf 1103500667102363686) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244337) (lf 7969759141945038684196) (lf 3244337) (lf 3244337))) (node (node (lf 12013723795) (lf 1026915279751823404) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 112157703094348) (lf 3557187619) (lf 3557187619)) (node (lf 794719) (lf 1130534361642156102) (lf 794719) (lf 794719)) (node (lf 864785690750451723) (lf 8191246185913173721150) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 32437673631771) (lf 98963563282484) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362584096) (lf 1103473177297993736) (lf 4362584096) (lf 4362584096)) (node (lf 60480320978986) (lf 855760899175350284) (lf 60480320978986) (lf 60480320978986)) (lf 119856096428122))) (node (node (node (lf 1335443) (lf 1035911484024619032) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 981890277923356730) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 1130507970409906202) (lf 42336231399437) (lf 42336231399437)) (node (lf 3318163) (lf 118757322850326) (lf 3318163) (lf 3318163))) (node (node (lf 7526974222789667537028) (lf 8265006121918684200988) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 8486529200181396406336) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098997070629994644) (lf 1130525563669954602) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260747) (lf 118758396592166) (lf 3260747) (lf 3260747))) (node (node (lf 117110136283283) (lf 1035922479140896812) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566751396) (lf 1117018066141347924) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510329888) (lf 5534689829625983565832) (lf 6510329888) (lf 6510329888)) (lf 1026919677798285323)) (node (node (lf 18143888236557) (lf 8412724202890844700724) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1130522262853320712) (lf 14161584323) (lf 14161584323)) (node (lf 110620845065368920025317422) (lf 7969786150348663422988) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 6346382606463792283672))) (node (node (node (lf 10000343173) (lf 8486484142194890063896) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 981901273039798330) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 138001863180320) (lf 6375989323) (lf 6375989323)) (node (lf 3293455) (lf 8191102050933888303130) (lf 3293455) (lf 3293455))) (node (node (lf 1695883) (lf 1117009266290098204) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 136353669611592) (lf 7449468971) (lf 7449468971)) (node (lf 5973286937) (lf 16443228222) (lf 5973286937) (lf 5973286937)) (node (lf 83572212318232) (lf 104465416306736) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 7822230220957885309060) (lf 1117012565898772524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220161174) (lf 1035947768579670106) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1035953273856082082) (lf 6494019600652427411464) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 123154631229498)) (node (node (lf 2214846487) (lf 981884780365168694) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 1103489670241091596) (lf 117111747289283) (lf 117111747289283)) (node (lf 2007251) (lf 8191264172823892541452) (lf 2007251) (lf 2007251)) (lf 7822194189957278826520))) (node (node (node (lf 1237127) (lf 136349643259928) (lf 1237127) (lf 1237127)) (node (lf 11879637129) (lf 125351842578490) (lf 11879637129) (lf 11879637129)) (node (lf 15101173905) (lf 1103492970386636836) (lf 15101173905) (lf 15101173905)) (node (lf 3277089) (lf 11140382752) (lf 3277089) (lf 3277089))) (node (node (lf 11879456909) (lf 136349911744540) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 136354877718600) (lf 62126769446957) (lf 62126769446957)) (node (lf 50033349713947) (lf 1130512370872401982) (lf 50033349713947) (lf 50033349713947)) (node (lf 774704900767711243) (lf 118760409858116) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 48929945346057) (lf 819754095744565300) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 125351842627684) (lf 35738356211759) (lf 35738356211759)) (node (lf 60480052543526) (lf 7305577262904345001996) (lf 60480052543526) (lf 60480052543526)) (lf 136352327884864)) (node (node (lf 18144022470681) (lf 1026920777310076982) (lf 18144022470681) (lf 18144022470681)) (node (lf 6912811079) (lf 1130500273425743892) (lf 6912811079) (lf 6912811079)) (node (lf 2007221) (lf 891794094777696276) (lf 2007221) (lf 2007221)) (lf 1116991673835356184)))) (node (node (node (node (lf 1106053) (lf 864774696171208728) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 8486511180285328752694) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1130511268676403222) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7382745150) (lf 10066591766) (lf 7382745150) (lf 7382745150))) (node (node (lf 1155085) (lf 8412535038512355262492) (lf 1155085) (lf 1155085)) (node (lf 95668988559498) (lf 1117009268706017344) (lf 95668988559498) (lf 95668988559498)) (node (lf 48384216547348) (lf 1130534359494672422) (lf 48384216547348) (lf 48384216547348)) (node (lf 3277119) (lf 107763145932836) (lf 3277119) (lf 3277119))) (node (node (lf 1220629) (lf 136350985044012) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 8412697198885266473044) (lf 12282405043) (lf 12282405043)) (node (lf 123710025195727) (lf 1130534361910591562) (lf 123710025195727) (lf 123710025195727)) (node (lf 1026915279751708683) (lf 8781650082664010203198) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 85232590831888008332066826) (lf 8486421107193269551156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441922736) (lf 1103478674856214536) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906676909) (lf 7969732107153134878732) (lf 15906676909) (lf 15906676909)) (lf 125351439925259))) (node (node (node (lf 1089541) (lf 7822338305145354944536) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 105560230330426) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480331) (lf 1130514567479771162) (lf 15906480331) (lf 15906480331)) (node (lf 3260681) (lf 7969849206241004863510) (lf 3260681) (lf 3260681))) (node (node (lf 253969) (lf 981870486714122268) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 1035933474928508992) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376022087) (lf 1130507971886301232) (lf 6376022087) (lf 6376022087)) (node (lf 3285391) (lf 96768432144426) (lf 3285391) (lf 3285391))) (node (node (lf 99516071190661) (lf 8486421102795223040044) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 116555749605460) (lf 1499191) (lf 1499191)) (node (lf 17248821471) (lf 7305577260705321746440) (lf 17248821471) (lf 17248821471)) (lf 100059450884107)) (node (node (lf 17594132414484) (lf 8486529193584326639668) (lf 17594132414484) (lf 17594132414484)) (node (lf 15235342531) (lf 1130485979237498892) (lf 15235342531) (lf 15235342531)) (node (lf 131407076245678) (lf 111060070252556) (lf 131407076245678) (lf 131407076245678)) (lf 702645109585575960))) (node (node (node (lf 11074117765) (lf 8412724187497681911832) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 116555749425210) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 138004682096672) (lf 7449862223) (lf 7449862223)) (node (lf 3162391) (lf 107762474844186) (lf 3162391) (lf 3162391))) (node (node (lf 1433759) (lf 981870487788011548) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 136354072313928) (lf 11879702699) (lf 11879702699)) (node (lf 123709622493337) (lf 16443293766) (lf 123709622493337) (lf 123709622493337)) (node (lf 954846689523597323) (lf 118759067680816) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 100615582834835) (lf 1026915280557473836) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576115755) (lf 8486529217773582450784) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778798116) (lf 111059801817096) (lf 6778798116) (lf 6778798116)) (lf 7114014731)) (node (node (lf 4228112411) (lf 100062672142390) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1103500665357533196) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023635) (lf 5682272796012252938260) (lf 2023635) (lf 2023635)) (lf 8486276976612030644248))) (node (node (node (lf 9739988966106397196292) (lf 7822194192156302082076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450149) (lf 7517061178) (lf 1450149) (lf 1450149)) (node (lf 123159128408208) (lf 1130525563267301412) (lf 123159128408208) (lf 123159128408208)) (node (lf 3162407) (lf 12751192096) (lf 3162407) (lf 3162407))) (node (node (lf 1450129) (lf 1116991675177533484) (lf 1450129) (lf 1450129)) (node (lf 11216124826914795126800) (lf 8043735291414593568844) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033282596890) (lf 1130525565012131902) (lf 50033282596890) (lf 50033282596890)) (node (lf 864776894657298443) (lf 118760544075846) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 48930482233353) (lf 136351521914932) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228341815) (lf 136354877751398) (lf 4228341815) (lf 4228341815)) (node (lf 15503777959) (lf 82472767504396) (lf 15503777959) (lf 15503777959)) (lf 125353654517832)) (node (node (lf 53328528777241) (lf 136351656247350) (lf 53328528777241) (lf 53328528777241)) (node (lf 113263053914246) (lf 1103489670777962516) (lf 113263053914246) (lf 113263053914246)) (node (lf 17249018103) (lf 96766955749396) (lf 17249018103) (lf 17249018103)) (lf 7822239225953552613400)))) (node (node (node (node (lf 1597573) (lf 8412580072309605793816) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1026920778115612726) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 1130525562327777302) (lf 120410282221763) (lf 120410282221763)) (node (lf 141303889002688) (lf 91269531746326) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 81000834017446539126980612) (lf 1116992773615435804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 981890278997311552) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 1130507971483648042) (lf 119311307530437) (lf 119311307530437)) (node (lf 3342661) (lf 7231979450987862016036) (lf 3342661) (lf 3342661))) (node (node (lf 46732801155093) (lf 8412580083304722071596) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 1117012568583127124) (lf 12282388627) (lf 12282388627)) (node (lf 123160269373598) (lf 1130534363252768862) (lf 123160269373598) (lf 123160269373598)) (lf 94567328989228)) (node (node (lf 120407060603027) (lf 8412670159695316156468) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 1103486371437723656) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 93467883945996) (lf 62129856929895) (lf 62129856929895)) (lf 126450951569419))) (node (node (node (lf 4630585349) (lf 8265096191712208519192) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 125351037042746) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871693) (lf 137999715434528) (lf 130305886871693) (lf 130305886871693)) (node (lf 3244301) (lf 7969885235038023893014) (lf 3244301) (lf 3244301))) (node (node (lf 81605370723245044590002182) (lf 136349911416860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 1035940071326974024) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51682952757270) (lf 1130512369932877872) (lf 51682952757270) (lf 51682952757270)) (node (lf 83571943604235) (lf 111062083518506) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 117108525670533) (lf 8412670155297269645356) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088551858198) (lf 8486511200076538052698) (lf 34088551858198) (lf 34088551858198)) (node (lf 6913040483) (lf 82472499068936) (lf 6913040483) (lf 6913040483)) (lf 100064618414134)) (node (node (lf 86322065875085) (lf 1035926877858742324) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (node (lf 925744) (lf 7231979437793722482700) (lf 925744) (lf 925744)) (lf 8486204919017992585240))) (node (node (node (lf 13221798021) (lf 1117015863091527704) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 119853881704506) (lf 12282290339) (lf 12282290339)) (node (lf 1958095) (lf 1130500274499485732) (lf 1958095) (lf 1958095)) (node (lf 3162395) (lf 122056126218266) (lf 3162395) (lf 3162395))) (node (node (lf 1187857) (lf 1008892085552283676) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 123152819290184) (lf 11745452199) (lf 11745452199)) (node (lf 123159866671256) (lf 16443441240) (lf 123159866671256) (lf 123159866671256)) (node (lf 1008889888743620632) (lf 107764890763326) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 819738705199775878) (lf 94565517049900) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34088820293674) (lf 1035951066711900256) (lf 34088820293674) (lf 34088820293674)) (node (lf 15906676933) (lf 7231979435594699227144) (lf 15906676933) (lf 15906676933)) (lf 16644137018)) (node (node (lf 6375858207) (lf 7822284278442500816950) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 1130485979774369812) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056371) (lf 7969669061156398088212) (lf 2056371) (lf 2056371)) (lf 7084360455804573614104))) (node (node (node (lf 9731907717) (lf 7084360458003596869660) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 1026926274868215872) (lf 1400875) (lf 1400875)) (node (lf 696403) (lf 1130500274633703462) (lf 696403) (lf 696403)) (node (lf 3309863) (lf 14496235552) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 7822239236948668891180) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 1117012568046256204) (lf 12953460911) (lf 12953460911)) (node (lf 1126021967331868874) (lf 1103500669115629636) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 981870490002604060) (lf 122059347443786) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 119307280490633) (lf 8486367063997741006900) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565935550638) (lf 1130480481410842632) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892581) (lf 84671790792716) (lf 1892581) (lf 1892581)) (lf 16644104264)) (node (node (lf 87045020344130017658339344) (lf 8043735279319965663286) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 1130534358286712852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153058410315284696) (lf 111060607123476) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 8486322012608304431128))))) (node (node (node (node (node (lf 286725) (lf 83567716024344) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 8265123229802647207990) (lf 2617548835) (lf 2617548835)) (node (lf 48383411142724) (lf 1130494776001740822) (lf 48383411142724) (lf 48383411142724)) (node (lf 2105581) (lf 7305793440084505690132) (lf 2105581) (lf 2105581))) (node (node (lf 221195) (lf 810733702350274588) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8412634137495366893632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 1130511269750145062) (lf 14295916691) (lf 14295916691)) (node (lf 3326251) (lf 999907975236206624) (lf 3326251) (lf 3326251))) (node (node (lf 12013707411) (lf 94562832302124) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1035940071595622476) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1103500669249847366) (lf 1826911) (lf 1826911)) (node (lf 810742494416699403) (lf 7969876249829001691198) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 118757524684936) (lf 1008905279020531764) (lf 118757524684936) (lf 118757524684936)) (node (lf 1581121) (lf 137997836353544) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 8191048000041778364428) (lf 61030076604459) (lf 61030076604459)) (lf 1008926172627337306))) (node (node (node (lf 1204363) (lf 954846689523990552) (lf 1204363) (lf 1204363)) (node (lf 55528894275619) (lf 136351656575030) (lf 55528894275619) (lf 55528894275619)) (node (lf 981896882577490058) (lf 1130496975293464602) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3252619) (lf 107762206408726) (lf 3252619) (lf 3252619))) (node (node (lf 112711552835717) (lf 864776895194464284) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1008911876761583680) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070630109332) (lf 1103500667370799146) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162443) (lf 107763280150566) (lf 3162443) (lf 3162443))) (node (node (lf 117108257235091) (lf 981879282807144492) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557179412) (lf 8486529211176512684116) (lf 3557179412) (lf 3557179412)) (node (lf 53332690018337) (lf 6272523563778688778248) (lf 53332690018337) (lf 53332690018337)) (lf 954862086109429812)) (node (node (lf 981871590588432522) (lf 8486484157588052852788) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644392003) (lf 1103492968507588616) (lf 6644392003) (lf 6644392003)) (node (lf 7584211023) (lf 8191120057635816423436) (lf 7584211023) (lf 7584211023)) (lf 16644137066))) (node (node (node (lf 4630683653) (lf 1117009266021662744) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 1026932871938015290) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 2056224) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3211535) (lf 882790193923620890) (lf 3211535) (lf 3211535))) (node (node (lf 1695889) (lf 8412670146501176623132) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 1035944469373550664) (lf 7449485359) (lf 7449485359)) (node (lf 5973385241) (lf 1130525564072607792) (lf 5973385241) (lf 5973385241)) (node (lf 774702708119928856) (lf 7453340383171314171946) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 7822230220957885309074) (lf 8486484153190006341676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 1026940569324912730) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789603) (lf 6493992579054663139336) (lf 15369789603) (lf 15369789603)) (lf 119855827861562)) (node (node (lf 10537304204) (lf 864791188308705334) (lf 10537304204) (lf 10537304204)) (node (lf 55531042086981) (lf 16442818572) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023669) (lf 7453376395475658784780) (lf 2023669) (lf 2023669)) (lf 6715389545532692463640))) (node (node (node (lf 319495) (lf 1035911484293300248) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 123152819290170) (lf 11879637157) (lf 11879637157)) (node (lf 16040714439) (lf 1103489671851704356) (lf 16040714439) (lf 16040714439)) (node (lf 3178785) (lf 8191327230915257237530) (lf 3178785) (lf 3178785))) (node (node (lf 3288473609) (lf 1035913683719208988) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 136354743484488) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 16846274670) (lf 1794139) (lf 1794139)) (node (lf 83571944325144) (lf 130854635290686) (lf 83571944325144) (lf 83571944325144))) (node (node (lf 13745439023113) (lf 8043600170231632674868) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 1035953265735155812) (lf 35738356244535) (lf 35738356244535)) (node (lf 56631493189671) (lf 8191327221019652587528) (lf 56631493189671) (lf 56631493189671)) (lf 105560230330379)) (node (node (lf 14966579351) (lf 864791191127326774) (lf 14966579351) (lf 14966579351)) (node (lf 4899528771) (lf 1130494775867523092) (lf 4899528771) (lf 4899528771)) (node (lf 2040053) (lf 9932374036) (lf 2040053) (lf 2040053)) (lf 8412526029114077249560)))) (node (node (node (node (lf 548883) (lf 83569997725720) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 981884781841825846) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 16845553686) (lf 58829979607107) (lf 58829979607107)) (node (lf 901214) (lf 8191246162823429537812) (lf 901214) (lf 901214))) (node (node (lf 1269899) (lf 819740898920677404) (lf 1269899) (lf 1269899)) (node (lf 783720904639398026) (lf 8486457142587358347328) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 1130522264866586662) (lf 1744981) (lf 1744981)) (node (lf 3260721) (lf 96768029491236) (lf 3260721) (lf 3260721))) (node (node (lf 14161207443) (lf 1035922479140782124) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 136353132920908) (lf 3557187603) (lf 3557187603)) (node (lf 778331) (lf 1103500669518282826) (lf 778331) (lf 778331)) (node (lf 954857688331354156) (lf 7969903271426765963326) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 50031738724379) (lf 136351522029620) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362469408) (lf 1130494775062216712) (lf 4362469408) (lf 4362469408)) (node (lf 60480320782378) (lf 882782497342226444) (lf 60480320782378) (lf 60480320782378)) (lf 136354072313867))) (node (node (node (lf 1597587) (lf 83569997840408) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 1008911876090232890) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167988748) (lf 1130511268944838682) (lf 5167988748) (lf 5167988748)) (node (lf 3178761) (lf 122055857782806) (lf 3178761) (lf 3178761))) (node (node (lf 7527046280383705464964) (lf 864776897476165660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1026926275271098432) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376071239) (lf 1130534359763107882) (lf 6376071239) (lf 6376071239)) (node (lf 3342667) (lf 122056931524646) (lf 3342667) (lf 3342667))) (node (node (lf 86321931657349) (lf 94565516771372) (lf 86321931657349) (lf 86321931657349)) (node (lf 134152566751380) (lf 1035944469642133588) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510280736) (lf 5682263782215928414216) (lf 6510280736) (lf 6510280736)) (lf 1035926879670681652)) (node (node (lf 15944730714125) (lf 8486511179185817124916) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 1130525561388253192) (lf 15235326147) (lf 15235326147)) (node (lf 16040902862) (lf 104463000387596) (lf 16040902862) (lf 16040902862)) (lf 6715317487938654404632))) (node (node (node (lf 11074084997) (lf 981868288764755992) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 1008922871206674490) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731147) (lf 138001997414432) (lf 7449731147) (lf 7449731147)) (node (lf 3178773) (lf 93468823470106) (lf 3178773) (lf 3178773))) (node (node (lf 1302663) (lf 8265123215508996046876) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 1008926169741606984) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 16845881406) (lf 53332287332425) (lf 53332287332425)) (node (lf 83571943997464) (lf 107763951239216) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 1237015) (lf 8412724198492798189612) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 119854284488794) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876069) (lf 96766150443016) (lf 1876069) (lf 1876069)) (lf 125353654517818)) (node (node (lf 4228128799) (lf 1008906378532044854) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 1103490769752735756) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007219) (lf 8781559983183671934988) (lf 2007219) (lf 2007219)) (lf 8043555118842196099096))) (node (node (node (lf 1368199) (lf 136349643309080) (lf 1368199) (lf 1368199)) (node (lf 1450151) (lf 136354743484474) (lf 1450151) (lf 1450151)) (node (lf 15034073292) (lf 1130514568150859812) (lf 15034073292) (lf 15034073292)) (node (lf 3178789) (lf 792726996127137824) (lf 3178789) (lf 3178789))) (node (node (lf 1187981) (lf 810742495758942252) (lf 1187981) (lf 1187981)) (node (lf 62125695672337) (lf 7517061192) (lf 62125695672337) (lf 62125695672337)) (node (lf 51683154083914) (lf 1130514569895690302) (lf 51683154083914) (lf 51683154083914)) (node (lf 774704907143184412) (lf 122058944790596) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 18143619751945) (lf 981883680853540916) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592311) (lf 136354743533668) (lf 4362592311) (lf 4362592311)) (node (lf 16040911047) (lf 6051207673089068548108) (lf 16040911047) (lf 16040911047)) (lf 116553870278663)) (node (node (lf 35736342749213) (lf 1035927976699035702) (lf 35736342749213) (lf 35736342749213)) (node (lf 6912794691) (lf 16442884116) (lf 6912794691) (lf 6912794691)) (node (lf 16712130791) (lf 972858889278324756) (lf 16712130791) (lf 16712130791)) (lf 819738698957897752)))) (node (node (node (node (lf 1138821) (lf 7822284261949826400280) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1008906379606097974) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1103490770423824406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17249018081) (lf 6272631657866327261206) (lf 17249018081) (lf 17249018081))) (node (node (lf 42334217805837) (lf 8486322014807327686684) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 8265123235300205346880) (lf 1417261) (lf 1417261)) (node (lf 396363501956268052) (lf 1130500274902138922) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3350935) (lf 108862657576996) (lf 3350935) (lf 3350935))) (node (node (lf 29139004465171) (lf 864785691287486508) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 8486484175180238897236) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195679) (lf 1103503968992739416) (lf 123710025195679) (lf 123710025195679)) (node (lf 1026915282369413164) (lf 7969885260326791331908) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 85232590957989897477251082) (lf 1117004869854134324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17181450430) (lf 1130500272620437512) (lf 17181450430) (lf 17181450430)) (node (lf 15906480301) (lf 91268860657676) (lf 15906480301) (lf 15906480301)) (lf 125351842578443))) (node (node (node (lf 872488965) (lf 8412634115505134338072) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 105560632983610) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980237) (lf 1130525562596212762) (lf 13758980237) (lf 13758980237)) (node (lf 3293449) (lf 8191210135125922136086) (lf 3293449) (lf 3293449))) (node (node (lf 385041) (lf 1026906483658915868) (lf 385041) (lf 385041)) (node (lf 1062946280693907620) (lf 105560633327680) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376022039) (lf 1103489672657010736) (lf 6376022039) (lf 6376022039)) (node (lf 3252619) (lf 7969786166841337839658) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235077) (lf 1117004869317263404) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307680279) (lf 136353669791828) (lf 34638307680279) (lf 34638307680279)) (node (lf 17248821465) (lf 7969660047360073564168) (lf 17248821465) (lf 17248821465)) (lf 100064886734902)) (node (node (lf 17594132414476) (lf 1026919678603984948) (lf 17594132414476) (lf 17594132414476)) (node (lf 14161633475) (lf 1130488178260787212) (lf 14161633475) (lf 14161633475)) (node (lf 131407076245678) (lf 118756651761676) (lf 131407076245678) (lf 131407076245678)) (lf 7822122132363240767512))) (node (node (node (lf 13221601413) (lf 8486511163792654336024) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 136353669611578) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695947) (lf 1130494776941264932) (lf 1695947) (lf 1695947)) (node (lf 3227927) (lf 108861986488346) (lf 3227927) (lf 3227927))) (node (node (lf 1695903) (lf 981870488190664732) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1026943867054456904) (lf 11879702695) (lf 11879702695)) (node (lf 136903762026649) (lf 16845946950) (lf 136903762026649) (lf 136903762026649)) (node (lf 981868287690473483) (lf 130853695766576) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 100615985504407) (lf 1117018063456993324) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576115739) (lf 1026943867457142880) (lf 34638576115739) (lf 34638576115739)) (node (lf 55531914428452) (lf 118756383326216) (lf 55531914428452) (lf 55531914428452)) (lf 9329000506)) (node (node (lf 6375596059) (lf 100063074795574) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 1103503963892465676) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023603) (lf 82473304375316) (lf 2023603) (lf 2023603)) (lf 774702706307989528))) (node (node (node (lf 79791760533807327459983364) (lf 774704905331245084) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351817) (lf 16643866682) (lf 1351817) (lf 1351817)) (node (lf 15034073232) (lf 1130534359360454692) (lf 15034073232) (lf 15034073232)) (node (lf 3211559) (lf 13153894432) (lf 3211559) (lf 3211559))) (node (node (lf 1204243) (lf 819749694074175532) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 8486457149184428113996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245066907) (lf 1130534361105285182) (lf 122610245066907) (lf 122610245066907)) (node (lf 918820090991050763) (lf 122059079008326) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 84122774184073) (lf 864790089333997620) (lf 84122774184073) (lf 84122774184073)) (node (lf 96111964126363120197550110) (lf 136354877800550) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143297191) (lf 7453160222693544607756) (lf 131407143297191) (lf 131407143297191)) (lf 126452897726536)) (node (node (lf 35736342732817) (lf 7822338321638029361206) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035941177349128326) (lf 1130512368053829652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 141303956299993) (lf 104463537258516) (lf 141303956299993) (lf 141303956299993)) (lf 8043600154838469885976)))) (node (node (node (node (lf 1138823) (lf 8486367048604578218008) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 1117018064128081974) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 1130534358420930582) (lf 120410416439491) (lf 120410416439491)) (node (lf 3162371) (lf 6494019608349008805910) (lf 3162371) (lf 3162371))) (node (node (lf 112710479126669) (lf 864776894657544220) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 981890279399964736) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 1103489672254357546) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162439) (lf 8781505953182282924068) (lf 3162439) (lf 3162439))) (node (node (lf 46732801187861) (lf 864785693569187884) (lf 46732801187861) (lf 46732801187861)) (node (lf 819754100241744018) (lf 8486511196778003169364) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1008928926708908190) (lf 5460866824533992112136) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 94565516541963)) (node (node (lf 711654513434574986) (lf 8486457135990288580660) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 1130507969201946632) (lf 4765294659) (lf 4765294659)) (node (lf 7584211051) (lf 7010528436916257636364) (lf 7584211051) (lf 7584211051)) (lf 126451354222603))) (node (node (node (lf 1409392645) (lf 8412670144302153367576) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 7114129466) (lf 12148056197) (lf 12148056197)) (node (lf 15906480325) (lf 137999849668640) (lf 15906480325) (lf 15906480325)) (node (lf 3260685) (lf 8191246163922941165590) (lf 3260685) (lf 3260685))) (node (node (lf 1187979) (lf 7822338307344378200092) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 112157702848584) (lf 1433647) (lf 1433647)) (node (lf 51682952658966) (lf 1130514568956166192) (lf 51682952658966) (lf 51682952658966)) (node (lf 85771235328007) (lf 118758665027626) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 117110136348821) (lf 8486457131592242069548) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 1008926170815397978) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181475939) (lf 693629111553441800) (lf 7181475939) (lf 7181475939)) (lf 136351656796214)) (node (node (lf 86321998758028) (lf 1117019163505508404) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530505150531) (lf 1130494775330652172) (lf 55530505150531) (lf 55530505150531)) (node (lf 811091) (lf 7305766414088694906892) (lf 811091) (lf 811091)) (lf 702645111867277336))) (node (node (node (lf 7231862348606289805445) (lf 8486529178191163850776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 119854284357690) (lf 12282355879) (lf 12282355879)) (node (lf 13893198023) (lf 16443015204) (lf 13893198023) (lf 13893198023)) (node (lf 3195163) (lf 8191210137324945391642) (lf 3195163) (lf 3195163))) (node (node (lf 1140957193) (lf 1008892085954936860) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 136354475016264) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454554264) (lf 16846094424) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1026904286984699928) (lf 108864402407486) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 819742003801809030) (lf 136350985437228) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 34088820293658) (lf 1035951067114553440) (lf 34088820293658) (lf 34088820293658)) (node (lf 15906676901) (lf 7305766411889671651336) (lf 15906676901) (lf 15906676901)) (lf 105562176553024)) (node (node (lf 10671579287) (lf 8043645207327418089526) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878448541828) (lf 1130488178797658132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859795) (lf 84672327663636) (lf 1859795) (lf 1859795)) (lf 810731500642664472))) (node (node (node (lf 10268844169) (lf 810733699665920028) (lf 10268844169) (lf 10268844169)) (node (lf 32438747504683) (lf 105560230395968) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107603027) (lf 16443031590) (lf 6107603027) (lf 6107603027)) (node (lf 3162411) (lf 14898937888) (lf 3162411) (lf 3162411))) (node (node (lf 3422773267) (lf 819749697295401004) (lf 3422773267) (lf 3422773267)) (node (lf 12953460909) (lf 1117015866581188684) (lf 12953460909) (lf 12953460909)) (node (lf 1126021967331868826) (lf 1130525565414785092) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 85769020735499) (lf 122060286967896) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 84122707067016) (lf 864790091615698996) (lf 84122707067016) (lf 84122707067016)) (node (lf 105565935550622) (lf 1130484879457419272) (lf 105565935550622) (lf 105565935550622)) (node (lf 2040039) (lf 7010456379322219577356) (lf 2040039) (lf 2040039)) (lf 112157300195339)) (node (node (lf 87046200935750735069642768) (lf 8412670160794827784246) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964805) (lf 1130488178931875862) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056411) (lf 118757188632596) (lf 2056411) (lf 2056411)) (lf 819738702179123224))))) (node (node (node (node (node (lf 548869) (lf 954846689523875864) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 8412697182392592056374) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1130496975025029142) (lf 1663051) (lf 1663051)) (node (lf 2007277) (lf 7969876226739257507860) (lf 2007277) (lf 2007277))) (node (node (lf 352267) (lf 1116991674103791644) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1117004870659440704) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569923) (lf 1130512369261789222) (lf 14698569923) (lf 14698569923)) (node (lf 3178801) (lf 91270471270436) (lf 3178801) (lf 3178801))) (node (node (lf 14161191059) (lf 954857684640153644) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1035940071998275660) (lf 3691421747) (lf 3691421747)) (node (lf 6510338139) (lf 1130522267014070342) (lf 6510338139) (lf 6510338139)) (node (lf 819749693805658123) (lf 8191237178713918963774) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 118757524668552) (lf 1026919677798449204) (lf 118757524668552) (lf 118757524668552)) (node (lf 35738356162593) (lf 1103472077786349576) (lf 35738356162593) (lf 35738356162593)) (node (lf 58830516477995) (lf 8781343810401557757964) (lf 58830516477995) (lf 58830516477995)) (lf 1035947770391609434))) (node (node (node (lf 1335435) (lf 1008889885857742872) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 105557948629050) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 1130500273828397082) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3260675) (lf 108861718052886) (lf 3260675) (lf 3260675))) (node (node (lf 112711552966797) (lf 7822284264148849655836) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1008911877164236864) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 1130522265135022122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195211) (lf 108862791794726) (lf 3195211) (lf 3195211))) (node (node (lf 99516339626131) (lf 1008900880974020652) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557064724) (lf 1026937270387376212) (lf 3557064724) (lf 3557064724)) (node (lf 6510329944) (lf 6493884492663606050824) (lf 6510329944) (lf 6510329944)) (lf 954862082686615563)) (node (node (lf 1286173) (lf 981883682330198068) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1130514566271811592) (lf 13356277955) (lf 13356277955)) (node (lf 7449960551) (lf 8781415867995595816972) (lf 7449960551) (lf 7449960551)) (lf 16643915787))) (node (node (node (lf 4630814725) (lf 8265123213309972791320) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 1035940071326974010) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 138001460477984) (lf 1695823) (lf 1695823)) (node (lf 3244303) (lf 891797393312579610) (lf 3244303) (lf 3244303))) (node (node (lf 1302667) (lf 8486457122796149047324) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 116555346772040) (lf 3154468903) (lf 3154468903)) (node (lf 6510288969) (lf 1103512762401538096) (lf 6510288969) (lf 6510288969)) (node (lf 810731504870522904) (lf 7969849217236121141290) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 7822230218758660702340) (lf 981879283881033772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855784546461073558) (lf 1117018066544001114) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15504007363) (lf 90169080578056) (lf 15504007363) (lf 15504007363)) (lf 119852807700491)) (node (node (lf 1302559) (lf 100060390441014) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 16845471756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056437) (lf 8191246158425383026700) (lf 2056437) (lf 2056437)) (lf 774702702684110872))) (node (node (node (lf 581639) (lf 1117019161626460184) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 136354475016250) (lf 11208532105) (lf 11208532105)) (node (lf 16040845519) (lf 1103490771363348516) (lf 16040845519) (lf 16040845519)) (node (lf 3211553) (lf 8781650062872800903194) (lf 3211553) (lf 3211553))) (node (node (lf 3288604689) (lf 85769424027676) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 126450951569480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909905995) (lf 1103489673596534846) (lf 52232909905995) (lf 52232909905995)) (node (lf 136349643497496) (lf 108864805060676) (lf 136349643497496) (lf 136349643497496))) (node (node (lf 18143619768329) (lf 8412535051706494795828) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 1035953266137808996) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808136231) (lf 81373255860236) (lf 61029808136231) (lf 61029808136231)) (lf 105562445267008)) (node (node (lf 14966841503) (lf 864791191529979958) (lf 14966841503) (lf 14966841503)) (node (lf 5302198343) (lf 1130496974890811412) (lf 5302198343) (lf 5302198343)) (node (lf 2007269) (lf 855765297221861396) (lf 2007269) (lf 2007269)) (lf 8486313005409049673752)))) (node (node (node (node (lf 548899) (lf 83570400378904) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1117012566569861174) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 1103486372377247766) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 901182) (lf 8191327227616722354196) (lf 901182) (lf 901182))) (node (node (lf 1400971) (lf 7822239228152575868956) (lf 1400971) (lf 1400971)) (node (lf 95669055742090) (lf 954868681233039424) (lf 95669055742090) (lf 95669055742090)) (node (lf 48933972254741) (lf 1103503965637296166) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309873) (lf 7969786163542802956324) (lf 3309873) (lf 3309873))) (node (node (lf 12013756563) (lf 94565114003500) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 136353132970060) (lf 3959873587) (lf 3959873587)) (node (lf 778319) (lf 1103503968053215306) (lf 778319) (lf 778319)) (node (lf 981879286095626284) (lf 8191327250706466537534) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 50031738707987) (lf 7822338320538517733428) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744817) (lf 1103475376321282056) (lf 141300197744817) (lf 141300197744817)) (node (lf 58830449360938) (lf 891789696731185164) (lf 58830449360938) (lf 58830449360938)) (lf 123152416636939))) (node (node (node (lf 1597603) (lf 83570400493592) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 1026926274868150330) (lf 12148056227) (lf 12148056227)) (node (lf 5167939596) (lf 1103490770692259866) (lf 5167939596) (lf 5167939596)) (node (lf 3211529) (lf 130851950936086) (lf 3211529) (lf 3211529))) (node (node (lf 7527046286980976582794) (lf 1116998271173656604) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 1117018064799170624) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376071191) (lf 16443113520) (lf 6376071191) (lf 6376071191)) (node (lf 3318163) (lf 130853024677926) (lf 3318163) (lf 3318163))) (node (node (lf 99516339658901) (lf 136350985158700) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098977826827436180) (lf 1035944470044786772) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321433) (lf 666607513789169672) (lf 15101321433) (lf 15101321433)) (lf 98963160465419)) (node (node (lf 18143888187405) (lf 1008905280094470196) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1103512759717183496) (lf 13624729795) (lf 13624729795)) (node (lf 16040902830) (lf 107761535320076) (lf 16040902830) (lf 16040902830)) (lf 702645108646051864))) (node (node (node (lf 13221568645) (lf 981868289167409176) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 1026937269984591930) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 138002265882656) (lf 6375989319) (lf 6375989319)) (node (lf 3195157) (lf 96767358402586) (lf 3195157) (lf 3195157))) (node (node (lf 1433735) (lf 8412697168098940895260) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 1026940568519524424) (lf 7449468967) (lf 7449468967)) (node (lf 48933972287513) (lf 16443277380) (lf 48933972287513) (lf 48933972287513)) (node (lf 83567715745803) (lf 108863462883376) (lf 83567715745803) (lf 83567715745803))) (node (node (lf 3691192343) (lf 8486511174787770613804) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220062870) (lf 136354072445018) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 55531981545509) (lf 104462731952136) (lf 55531981545509) (lf 55531981545509)) (lf 126452897726522)) (node (node (lf 6375612447) (lf 1026920777309962294) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 1130512367516958732) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056439) (lf 8191327223218675843084) (lf 2056439) (lf 2056439)) (lf 8264916047727113371672))) (node (node (node (lf 1630343) (lf 6641602571436743295004) (lf 1630343) (lf 1630343)) (node (lf 1368201) (lf 126450951569466) (lf 1368201) (lf 1368201)) (node (lf 123159128408208) (lf 1103500666968145956) (lf 123159128408208) (lf 123159128408208)) (node (lf 3195173) (lf 909823886718533664) (lf 3195173) (lf 3195173))) (node (node (lf 11879456905) (lf 7822230229749414133804) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 16643866696) (lf 62126769446929) (lf 62126769446929)) (node (lf 51683154083866) (lf 1103500668712976446) (lf 51683154083866) (lf 51683154083866)) (node (lf 810733703893778460) (lf 130855037943876) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 48930482233365) (lf 1026919677798334516) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362592303) (lf 136354743582820) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 6272568601973985820684) (lf 16040911015) (lf 16040911015)) (lf 116557292929096)) (node (node (lf 35736342749209) (lf 100062672257078) (lf 35736342749209) (lf 35736342749209)) (node (lf 6912860231) (lf 16845537300) (lf 6912860231) (lf 6912860231)) (node (lf 16712130743) (lf 90169885884436) (lf 16712130743) (lf 16712130743)) (lf 7084369463003828371480)))) (node (node (node (node (lf 1204357) (lf 8043645190834743672856) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8486529194683838267446) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 1130512368188047382) (lf 113813212455107) (lf 113813212455107)) (node (lf 17249018049) (lf 6493992586751244533782) (lf 17249018049) (lf 17249018049))) (node (node (lf 80999653353768227677749252) (lf 819740901202378780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8412697187890150195264) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734747664404) (lf 16443064362) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195205) (lf 118758262374436) (lf 3195205) (lf 3195205))) (node (node (lf 29139004497941) (lf 7822284272944942678060) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 981901274113589332) (lf 12148170899) (lf 12148170899)) (node (lf 123160269373646) (lf 1103512765085892696) (lf 123160269373646) (lf 123160269373646)) (node (lf 1035922481624170540) (lf 8191246189211708604484) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 85232590957989897410068490) (lf 8043735278220454035508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140750441922736) (lf 16442785800) (lf 140750441922736) (lf 140750441922736)) (node (lf 130307430383788) (lf 7010510422517748121612) (lf 130307430383788) (lf 130307430383788)) (lf 136354743484423))) (node (node (node (lf 1409359877) (lf 1117004867975086104) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 136352327270458) (lf 12148121765) (lf 12148121765)) (node (lf 130305886871749) (lf 1130534358689366042) (lf 130305886871749) (lf 130305886871749)) (node (lf 3178765) (lf 7305793441184017317910) (lf 3178765) (lf 3178765))) (node (node (lf 385035) (lf 85769021095964) (lf 385035) (lf 385035)) (node (lf 1062946280693907596) (lf 136352327614528) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375923735) (lf 1130511270421233712) (lf 6375923735) (lf 6375923735)) (node (lf 3187075) (lf 104465013653546) (lf 3187075) (lf 3187075))) (node (node (lf 117110136316053) (lf 8043735273822407524396) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 136353669840980) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668568) (lf 8191020976244990836744) (lf 140752589668568) (lf 140752589668568)) (lf 864791188308672523)) (node (node (lf 15944663597068) (lf 1117018063993864244) (lf 15944663597068) (lf 15944663597068)) (node (lf 15235375299) (lf 137998104789004) (lf 15235375299) (lf 15235375299)) (node (lf 925806) (lf 122055186694156) (lf 925806) (lf 925806)) (lf 8043483061248158040088))) (node (node (node (lf 11074183301) (lf 1008889886529028120) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1026940568519524410) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695943) (lf 1130496975964553252) (lf 1695943) (lf 1695943)) (node (lf 3277079) (lf 111061009776666) (lf 3277079) (lf 3277079))) (node (node (lf 1695919) (lf 1117012564825030684) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1035951066443415624) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930329) (lf 16443326538) (lf 136904298930329) (lf 136904298930329)) (node (lf 981868290979348504) (lf 7453340386469849055280) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 6715326495144419672198) (lf 1035922479409578028) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 1026943867859796064) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778552356) (lf 122054918258696) (lf 6778552356) (lf 6778552356)) (lf 7516667915)) (node (node (lf 4228112407) (lf 136351656132662) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1130525561656688652) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056419) (lf 7305586274501646270484) (lf 2056419) (lf 2056419)) (lf 1116987275788779544))) (node (node (node (lf 9740205138888510980100) (lf 1116987276057215004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450121) (lf 16643915834) (lf 1450121) (lf 1450121)) (node (lf 15034056848) (lf 1130496976098770982) (lf 15034056848) (lf 15034056848)) (node (lf 3227943) (lf 13288128544) (lf 3227943) (lf 3227943))) (node (node (lf 1543675923) (lf 7084369473998944649260) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 954875278705459276) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610245001371) (lf 1103490773510832196) (lf 122610245001371) (lf 122610245001371)) (node (lf 954848891969896476) (lf 130855172161606) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 119307280507029) (lf 8043645206227906461748) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691372719) (lf 16643915882) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870067985174806694) (lf 8781325796003048243212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060565064)) (node (node (lf 53330676293661) (lf 8486421108292781178934) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457193447558) (lf 1130514567077117972) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712130777) (lf 107762072190996) (lf 16712130777) (lf 16712130777)) (lf 8264961083723387158552)))) (node (node (node (node (lf 1204359) (lf 864774698452910104) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1035927976967716918) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 137999044313114) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3187075) (lf 93468555034646) (lf 3187075) (lf 3187075))) (node (node (lf 112711552868493) (lf 981870486714007580) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309604) (lf 1117012567240949824) (lf 26391299309604) (lf 26391299309604)) (node (lf 117112149942421) (lf 1130511270018580522) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211591) (lf 93469628776486) (lf 3211591) (lf 3211591))) (node (node (lf 83417800140907063963435012) (lf 1116998272247398444) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 1008922871877861460) (lf 1482805) (lf 1482805)) (node (lf 123160269275294) (lf 5682227753418909384712) (lf 123160269275294) (lf 123160269275294)) (lf 136350985707564)) (node (node (lf 8043492070650799079562) (lf 954862084565925940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1103489669972656136) (lf 5033730115) (lf 5033730115)) (node (lf 7584211047) (lf 7305676342096147333132) (lf 7584211047) (lf 7584211047)) (lf 7517061127))) (node (node (node (lf 2483134469) (lf 8486457120597125791768) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 7516782650) (lf 15369412773) (lf 15369412773)) (node (lf 13758931085) (lf 138000118136864) (lf 13758931085) (lf 13758931085)) (node (lf 3293453) (lf 8191327228716233981974) (lf 3293453) (lf 3293453))) (node (node (lf 1187975) (lf 8412634117704157593628) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 136353132675144) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 1103500667773452336) (lf 1777753) (lf 1777753)) (node (lf 702645113813434392) (lf 122057199960106) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 117110136283269) (lf 954857686519414828) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 1117015867520712794) (lf 105015642841239) (lf 105015642841239)) (node (lf 6778806339) (lf 84671522357256) (lf 6778806339) (lf 6778806339)) (lf 105557411708939)) (node (node (lf 10537353364) (lf 98963563561012) (lf 10537353364) (lf 10537353364)) (node (lf 46734412161093) (lf 1130496974353940492) (lf 46734412161093) (lf 46734412161093)) (node (lf 811059) (lf 7453340366678639755276) (lf 811059) (lf 811059)) (lf 702645112269930520))) (node (node (node (lf 1105927) (lf 1026904285038542872) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 136354072313914) (lf 15503646887) (lf 15503646887)) (node (lf 14966972619) (lf 16845668388) (lf 14966972619) (lf 14966972619)) (node (lf 3244315) (lf 7305793443383040573466) (lf 3244315) (lf 3244315))) (node (node (lf 2214731789) (lf 1117015863359963164) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 1035953265466703944) (lf 16040452267) (lf 16040452267)) (node (lf 136354006204568) (lf 16443490398) (lf 136354006204568) (lf 136354006204568)) (node (lf 1026904287253135384) (lf 111063425695806) (lf 1026904287253135384) (lf 1026904287253135384))) (node (node (lf 819742003734659206) (lf 136350985486380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34088820228122) (lf 123152819372128) (lf 34088820228122) (lf 34088820228122)) (node (lf 15369543845) (lf 7969849198544423469064) (lf 15369543845) (lf 15369543845)) (lf 1008911876090232843)) (node (node (lf 12819095707) (lf 8265006136212335362102) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 137998641659924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859763) (lf 7010456383720266088468) (lf 1859763) (lf 1859763)) (lf 7822230218754297856024))) (node (node (node (lf 684626317392527492) (lf 8043591149838238384156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827026571307) (lf 105560633049152) (lf 58827026571307) (lf 58827026571307)) (node (lf 745555) (lf 16845684774) (lf 745555) (lf 745555)) (node (lf 3195179) (lf 15972810784) (lf 3195179) (lf 3195179))) (node (node (lf 5570256915) (lf 819749697698054188) (lf 5570256915) (lf 5570256915)) (node (lf 11879686289) (lf 8486529206778466173004) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967331803290) (lf 1103512763743715396) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 85771235967004) (lf 130856380121176) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 972861642219094152) (lf 864790092018352180) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565935485086) (lf 1130485978969063432) (lf 105565935485086) (lf 105565935485086)) (node (lf 2040037) (lf 7231817308207136849932) (lf 2040037) (lf 2040037)) (lf 112157702848523)) (node (node (lf 87046201075363972919787536) (lf 8486457137089800208438) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 40136939708425) (lf 137998775877654) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105595) (lf 122055723565076) (lf 2105595) (lf 2105595)) (lf 819738702581776408))))))
set_option maxRecDepth 524288 in
private def p31654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c47183c1014e2c127a5cc89174e405c0728f4a994f3d0c2e785d70aee329c7d450359fba3f7e0738c4e9fa3062c7a1901d0b9e175c2bb81e31f223ea465882c51fa240d47ef8087177a2ed45db901701ce07247ce503588a22f3c7efc299194f255c34ec59d1fbd062e7a1901d0b9e175c2bb81e31f223ea465882c50bfa062c8128c7719422e4422880e5194e2efc01a869d07fe327c7968ca3177e30947f685fd038230fc0d5903311c610244685033839206ac05d80992053190c35b8636994f329c0c58f43204a2e44650808b20520ffc64f80ed087e01540564ca783163d0c8128b911942078c7c886011fa20ad411d808b2052014c20083ff194e327c076843f07c202ac25081bea04b023c16e828f204a3f420c5c1e30bfe403c7a1901d0b9e175c2bb81e31f223ea465882c50c023fb463b8c2519421144078902b031609d415a8c57040a0944339861f0d0e40c45df80e1053a0bca818c08b009202a20c5c2c50c0217f413a82b518ae081412886770c4a191c817818b0b3a238a0c5c18b031a02ec1768944a05f1674537502d8bfa2d2c538818d11c940ae035902b00fe05d40df502b8092012c0e1469d806a18ac03b82510c5a003c30f869d07e13e9622a8fa49fdf039c0728b848d4711342288d028c5719cc33d861f0c5618b43518feea0533d0c812808b203a3ea465882c518ee32845c8845101ca03b481480d71f4a328c1d083f10d3a1a8c30f862b0c5a19ec03b800504a140a60f18f91184a3fb4035838301b20ccc22c8255195619dc0ea8625204f191c05d502581160b7414782a904f13fbe7f78076a04702ec1f8864720431ad4350501f8cf61abc351501d80ca019c643501b84a240661018292a02f08241284fa5811617f47d2501581c63102809c28114e140462ff85db0b9e0d341cc837aa01f0b747bc500d80560a4a805c5fd089a1144804ccbd1e9e32ea803c0d9004a05627c8c08d1f2140162fe85209e870b847a181c71fa93f7e4ac85a712b53d0e7d48fdf05c217fc1cc837b06fe0ccc1a081e703be32c40438c0d04de3d0a801cf4f1a113f7e7ef8fd11f363262800c65502a13ffe6188f4f18653ff6039800302a10bd617a80ba9ff7161466c4689812e0bc431c86b90d113fe6048845501b13fde7f880ba9feb1ad432a4ff3956a169c5594ff18caa3f8e35a86469e872e6403182c501ca31146148fe302ce03ec3248f4302a13f7e1348fde85eb192c17a868f8c561a3a7f7c00707e13fb6042808718493f7e17085ff1fbe3de27f5cc5f052e32627f4c6a708213f9e35b86529fbf317c7ef8cb09fcb018c01c80e302ce3f860398f8b81763e2c3164fdf9f520b840458fdf1932081c0ef81e303ce071c06a8601056a0a5c7f04fe3981a3384031845301753f8604585fd181a018c7f08fa519b1198635986609fc30b2c04385fd089a16144a382850cfe188c32280bb01ce307c2748c509fbf08541494fd986660e147ec4fdd8582019405d8f8f0c8e0e14312837b0cee0ccc1274faf9f5e19ca7edc1d102a13f661788f49049d3f5e35b86729fab17fc7bc4fd38d7219727e8c601056e0aec04782dd1f993f3e15d8fcd841e0a4a7e5c45f0a413f2635b869c9f8f1ae43224fc58cca07f27dcc0fb1f713f0e1bf80d9070a111c0fd80bb1f1619927e0c5fd1f7f02340d04fbd87060b5c1cc4f818bb6173c035806d069a3e027ddc61f0c5a01ca7dcc6430c8a187c31186650cba07f428381929f33077c7bb43e981ce3e6403281fb0cca19a430f86250c8619cc31880bb04a201e4039856307d200ec685851b1a013ede1278fb58cae1acc33c4fb382a201cc7d8c6531f5f1adc3164fad8cce3eae35c864e9f530d8c3074fa78852103a7cdc08f1f353e9621a84229f471964104824f1f4318ac33d4f9f8a7a16227cec67b017618ac3254f918bfa3e427cdc2dd051d3e660e385fd0392072c61b8c1d1f2f02347c84f958412093a7c9c5211a353e4608481a49f1f0bc47c6c0bb0d0e3e2e35b86429f1309cc1cc4f8780a202a27c2c5fd089e112c7c1cd0b1e9e344a7c0c0cd019e0e0a7bfc0c11efb030c1c14f7b8942051a7bcc39906fd3dde2fe8f75811a06921bec4630a410dee1be80d306f5086606a837e842f085c10c85e29ee70c041cc4321822608841904f7183e614a27b7c18d03653d9e2f58f669edb0ba41c44f6b88f6124a7b4c3eb09713d9e189832c9ecb079c1bf80d70a3d3d8e2f78f5c9ec308440184f5f829e0cea7aec6170bf717942fd4f5b8bc63d66015802d0a953d5e04e81c085170b74145447785b60a32236c46d018a11da19cc36d06713d562618f5388f612427a8c017005a0f6a79cc3af1e713d3e048845d075e109a195c5eb06553d3608081409e970bcc7a4c6730d6e1a1a7a3c0c1018a14627a2c06f07e53d0e35986569e83032c06880308423084410985e29e7f01bc22e83f29e7b119c06c4f3b88b211d279cc09108ba107a79bc5330c113cd65d384e917593cce30c86089e5b02441d48f2c8a37115c03783a707e9145e28d80d50a2d3cc622b84749e5f01a4078807e9e5b10c422a841e9e57115c1f944ed881213b2794c2df051d3c9e2ec85cb1e4b16543044f238222067a790c483090a00c278fc2eb0b753c76187836506b53c6e10a82db04c53c66283847f09d92a0655484c71501) (ReplayFast.packedGroup 6 0x19340ef837f069a0bf412f895b20ca255a188d0750bb6173c83b8c2b11fa0bf4188907a91fb41dc61590750bb6173c1b9831111f941ee1b9836913c941de7c890750bb6173c1a5907705fa41ec47e50778bb6173c1a5907520ee279483dc373199941de83a8369199941d62ed85cf121e0bf417c8a3320ea30a47c8834b20ed41d61bf81df185106862ed85cf034241d46148f910c9a0d3412f8a7320ca29ba83ac1a120ea30a283cc36d13a509961328348a0eb176c2e78f910696274c83c9075146541e62ff8394a0ef274c83ac36d199941ce80b90718ac616b27bccc291ef232c2837c50b0c2141b67f48cec8c9f33b42268cf484fb023413e464da0ce171e0ef838284fb0a44147802b01a63dda0d0c27d03410c46136834884fb30a41b9836306d23e442ed85cf0bfe0d2c1ca89e483430d741af8311061e0c2413e864f0b8e0a546158b9d1f2230448368bc920d22fc462381631f22304462381cb20d22fc403181510ca6195c35b86b30c9a19e40d08f95008632041338c62a0db0a6c14c8c6304e232ca327c5c71856311c7c88c1101c6059c3274f9183ba3e42327d06b00c20a54039862d0c5e1adc35c86730c9e3e5464081a117920a6c14c8c6304ca32ca0d0c08d0bfa41a45f8811f034e06840d180c1002e02a2834c08d0bfa41a2835c08d0bfa00d401b8bc917e241a608181bb0345171e614906703be3de42e3837ea0cf0b9416b818a8b8f077c7c8904d0b8e176c2e78cb105f60e0c196834d04be26fc4dc90658b3e3ea27bcc1df0bfe0ba40c582e51ef1418e187837306b941860b3816517bd417e172905d88b616c282dc64f0d7218ba82cc30906b9415e612858518653cd679a8b80a0ab15b42da505388b60362828c2bf058231da812c44f08964092827c0e9206141360818f989f0f03040638f8697c72f8c0b18c02a09703542d85049989e072c60c504786120c8a653cca717fa07245ff4c57838e30fc0e481cb184a3e44603467d8d6e19f25ddcc5717762efa822c5fd19463d3c6504fdd811e0b741478293052a080c7ee50438bfa108c7f48429006a0262820c0651f2a09542b38ca0a07f1ad433b503d980e2f9c5c8903b82ca054262bc29d0532315a81cc669206f1ad431850358bfa2e9c7a78ba28b5701942d5502d8b0a3222815c5fd089a1144812cc891e9e321a808c5fd096e1484648500f81aa0e0a7f9c4b719553fa62fe80911e9e108c21a8bce9f1b2ac42cf8ff2994f072c0e88c1e83173d0c0c5901097770a5c5dd45ab806e01ca0c5cf430b56062a30fcc890ace340a0c5c18b0c3d189635c86388c473e34179461f9e8631fa0c5c1e31f22062c65386251fda17f430f8f4f19b1187e7d485670412019465882c51a06403c81282850cfa19fc30f86230d0e19d47ca833306f60e1417880e11fd140962d38fa8a01f3ea42b38cb105323fa67d28bce9fc70ccc7ca4fd18bfa308c61985671e9e30c2653c62503c63e440c58f431f5217f42c28ca71846159c6188f4b186a167c2868b4c994f0d8c308818b1f5218942c285fd09d2167c5a6462583c63e447f6818b1f5232c41628f430bfa31dc61280650ace32847a78f4b194e328c655844d03aa13a405d86430c8a191c30f86230c4a1a1c35386771fa2093c199837b070a167c17b4fd18bfa159c6508f4f1946113400785a708291ac607682ed80a602a20c5c1e31f223ea465882c51e8617f40c58f4f1e960bb42d58c771956309465184530112329c03281e31e9632ac0ea86b101763e3c32383850c4a0dec33b833304a9329e0738c3e8d63078c7a58cab09d2075404480651f220a5435880bb01b603940708b91177e40ac81846b1852a022403286450c8e188c312865d0d4e19dc12a82510666002c0078f7f0706064c20780c9034e10a404a80af177d16ae04782dd051e40940f186010bfe09d480782b485db078c0c58f4b1f223ea465882c51e860bb42d58585128e308c3588c90928f021c0328209202e0a1433a87898d7219fa358cfa91e8632c40c581e305da16ac2c2844d04f6021c16286010bfa07542748789128e0ad413a8fef0176191c3128c7f0cee405a2d5c08703c63d2c2fe8f4f1f2230cc6448d1103aa0824229903485db021c7a585fd1e9e3e441628295052e0a642d582eb05da1ac46198c891a220754032901708a63e723cfcfe30ced1ac62fe844d0b0a1ac43cf80651fa21e223cfc44d0b0a1ac404385ff0bfa1e7c3128677202e308c274839915351e7e32380bb03aa073c60f46b1810e2f5c6398c910116014c03280ed015a405c214843f0cea33f4311839f1fd116ae7a58f91058a329c22685850b561ac431286770f3e32447efc065202d1e7e2fe879f169a405c7e8c4e91845329e04385fd1e9e0b146448065202e19dc3128647194d3d2e2319004994f17f47a78f9118660b1422b90051a22114c0ea8fdf0175062e7d48cb11e86175c2e785770316329c7e88f4aa03b0f042ab4fd18bfe40bc175828107322ac27a5d01316e1329e7e8818b010e3d0c80e81e31f223ea465882c5194e308c10490170cea188c33f82850b0a3e946194ca78c02062c13d8ca7056a088411d8fd1010e3d0c80e85cf0bae15dc0f18f911f5232c416280ed1f4a40dc6448209202e19d4311867f050a1674816902b1e9540de2fe858515ce29bc5a48b65031a)) (q (ReplayFast.packedGroup 6 0x3fde12985630b693ece0d580969f0b32b41528c749823059c0e380e306cf0b1c7da420d841a02dc0e0827f80c2059c0e3827f2122194c35b862d0cae1acc33c816701c6071c06a80d300c23ed403982c1058e0b3c00280391f9a094c85185630b6a32b213fc16701c602dc0e380d31f6a0b041638c2721463092106c0b70382069c0b380e3029a071c0308c23010a03ec84886570caa1acc35a86490cbe06440c9820d1f4a3222106c085038e176c2e784e91922079c1a88c811ef20d9c20580ba816f071c06a80d3018e17f42ed85cf1f22077c0f080b71822083413f8351213a32046488c3d204a41d463b827d05260a54015802f0346109c0d38c8901123e141c390c518f6430485186b3177a18f404b4f8582ce409484e81fb1fea19ac84d86b317ca18f48348097177909fe6089097217e15d47c2827e8aeb021c04484b7208909fe84b820d1822077c0e3806104fe326c61f80e302ce3ecc05d86470aea1ad400190009f67425c06a80d305a216c465645759822425c61f816701c631a213fcc1104fe059c622427f8aea083460881df038e018413f800320d605441648ff684ff15d41068c11038e031c03085fd04fe068c07a8fb28aeb03742ba507780c23f827ddc2c9057e32ca13fc1df038e0354069806104fe15d463480bb05920b2c83b4c6980c23eea31ccbb720d22f7a2bac1890342035406980e3176e3e946348c4e84ff069c0c481a1038e018406e857504fe3f822bac0dd217e30440ef81c701aa033403080970c721ae432280bb096e0b241658ceb19ea15d41fc50bf83c23382106c1e1041a3382842c5750b690dae2c28d10841b304405b81df038e035406980c700c217f4106909d190230f40b38fe5204a41d463b827d05260a54015802f0346109c0d38c8901120dac35c8639012e2ef48518c7b070e0b0c7c7436b8c8a199c05d836b03f541d605b90251fca304461e816703be320484e81c700c2021c1648fe0a04b00d401b8bbd20d22f927f2c5fd204908361068f8588a618fc7c24c6d85a232b2634c585218d0836608820d1fca09a42fe8c6d1e9e12dc6344fe59822077c1069075212e3f9464c50758bfa33b47a790749fcb021c60881c705923f94622420da12e06240d0820d20ff161464c420d8666304483f820d096e33942ba8cd4841b035406980cd04c616d41068c74a0ff022484b8c1103be071c06a80d3210a16d40449097096e15d46758c4d20fe3282842ccf518a632b483fc2c91fc941f61ff83f098233e440f08c1b03be304405b8c0520fa18fe06a80d3049715bc2da40b7a0fe01c412580b701c63fbc62040b7816e07847c881c701aa031c03085fd217e0b347da908502ce2f7c628906902062edc0d18083034e432433d86af0c7d432606980c71f2a093c80c8c3e9f6b01847fe86af0cf6093c00580051f65092e05b81e1038e034c0638061217e0b347da824b18a2059c7fe86af0cf63e54127901919553ff603086350cb23ff27dad0bf059a02dc0e380d300c2038c06e8bb720d2428c5ef8c3f02ca03dc7ca8fb502a1092e85f82cd016e071c06a80d300c2092c35986490cf2093c12a80090ac602ec2da90b588a63e12125d0bf016e092c86090b48f3f1e7c12a50b581aa034c30590c6849719ac32b90bf016e3e440ef85db0b9e092c1a880d501a6431430590b5218f16c462950bf816e077c0f081c7018e01842fe906b188e33cc071816700e618b431886b70d6a194c334815101ea142c85f50c58bfa0da44e550c3989e3d3c62650c18cd6195c0e380c700c217f40b3815101ea141c85fc1a3034e07f285ec6b30d2542ee61f82a5187542d60e380c700c217f40b3815103f603d485a40b7816e41fe7c881df1822034c83f50b98b6230727ddcfbb0c8542de8518bb2a16717f4225844f18323d3c60b40b783be034c06380610bfa0cdc8358c4701c6059c039862d0c5e1adc35c86430c7242cc05b82c1058e32cc64d827d21460a4c14a8bc90056025c85ac1a7034542ce0ef8c4701c6078467981c700c217f425b8ceb1e9e33b4044844b017542c665983371811171e16b85c6a15f3de45194fc7802202ec7e386208d071abc3414fcd98b632540478fcca15b040485450a7a14e30da152c20f054942ae06b8474a15301ac0f28158a14f0d5c65646998d6a1a62852c20f056d428e04582a7051d40ae223902b1926428616c85b0a05340a405d509f8c8a02ea84ec0e31879426e07c80f718463e446025099992a0d5c6595097811e0b6a5e3c1a703560bb45e342a5811e0a94148508582ca421284ad03903f5424e81b863aa12303ec0a8508f88fe141c277508d83be422e16b837ea113021c141508786d20e2231fc64b0c7e02ec225844f2086313a7fac06101c6072c0fd81511fea19a2830cf7702063e448308bdb210b05b45ff50838d061abc31f42ed811603ac15682ec85b7085416d8292a1031abc314507f9f2203540f085b1183641f63058c1ca0f7192c05d507998563e44608491d9f2230a2188c309064906860d08311123a30a283bc5b119e9247648e8ccca0eb12dc67550658526326a48ecf910bfe419448e85db0b9e0d2a832c5db0b9e0d2c7bcc38520f641e248ec39712b50d861848360921f243c1b4891c92b741ec51948fd986e182c61a43119ef206860d085db0b9e0c448338c291f22) (ReplayFast.packedGroup 6 0x34447a784271a120e6c1d4856720fa33f21d1c0b7186a02140e380d501a6033406380610bfa0a4c0178203084e34442268bc70ac6159c1fa8d0880f30e9400081e307460fcc03c8bcf03c6182c6784bcf88a6071c030808503c62f1c2b3860b0ac6035406980cd018e33ac64d8293005e0fea1f9c00103c602dc3058c2a874717fc00081e3179e0e5c22980b7038e021c1d18c231856307c6138209070e0fca5e7c453074a02dc0e380d5018e01842fe8bcf0342308c6088fed184a415c05d85851e9e109c3238fd118620e6c1d486b5185a1a8483e4c11816e071c06a80d3019a031c0308293214600bc1018bb501062f1c2b1856707ea30c25e7c453074a00040e380d3019a031c03080850176190c32386b70d6a18b433b83a3179e30f461f90bb0526083401590c902c20ccc0ad4bcf88a60e940e38061010a02ec1d186430d6e18dc00081e30c16021406980c719360a3c851829518222f225dbc60b19350e8e22983a5038e018404280bb0c8e1ad433b86a10c8a1ae435386430d6e18dc00081e301aa031c2fe83a31e9e108c213842907360ea47d28bb718c6304c5e781ab2085318e0428c85177a00ec0d5809898270184606c567202d2ede0308c3d189a312c2b3907c8747021422985fd0c1633b427483598b0a296c20a835907451a462c28a5a874b00040f189dd016e034c2fe80e301ca037460f8c4718a2314c6208bb721463e9461f8c4f06ae16142748a5a8003277400080b7038e034c063806117fa301460d80850d2242cc1d28c07052600bc1f48c1d059e30345e380e501ba42dc6044c0d81aa03342b1856707f6305a5e3cf9d04a10e9600080d501a642e40008c05058e277460d90b3016e2ff404281c700c217f45e38c1909d2161452d835917fe038c05d86450d721a9c20a83a387460e942e14bc7816e2ff404281c701aa031c03085fd1e9e109c60b839b0752159c60983ff07e21a8435a86470176038c5ff49dd80020794606469181a6031c10182090526301a346c60b1959194e2fe844d08a2430a318c295051d16862c28c9a87e70b3c03080e50176190c32386b70d6a1a1c33b82f704a2166c2b18f8c87d3035406985b0800300046224367852630fa13fc36d218907a62fe89dd06e628aa03cc60b1901000603c81e918fe079c0b380e300c209fc1f983670cd219ac35a86b30c6219dc324868d00e6059c06a80d3019a01840008fcd198a0b1c80b84b70ac60fe465d4001806a0014000803301c6071c06a80d300c20b0432982f7017609440d385a10b620fa2329c1c701aa030406980c705820bc417b80bb04a20a542d080a90b622f621b3c1c701c6059c0fd81a703fe0fcc13f81e7016e030406380610ca606ac1b3868b0a161ad45eb8c730c62014c0558073007610fc67e46538a1630d21f9c27f02ce038c05b81c701a6031c10686310d6a19a434581ff03f60d9c61382c105e20a5414b828f18490d9e0d381e7035206ac2858cc517ae2fe416082f1052a3e1a13fc1e702ce038c05b80d5019a01846148ce1010a03ec13f8c5f00720814106862d0d6e1874008839b096e0fcc66a427f816e30a4042816701c6071c06a80c700c20a945e38c9903f63ee4163866b01761acc225844f0c7a410c66c420d80c23fda0f4c07902ce038c05b81c700c208340f4900104fe30ac65980fb21223fd432981a703561adc1b38bc90c5a01d4176803918c509fe0e3820d03d2059c07182cd1f6907a6106814d016e07a403c816701c6071c06980611846320407d909104fe3fd432a8bbd034e06a435a8be50d223e1c7d98c77059240ae1ab8374841b083463f4fb3852a018485182a918f63154161803905e201cc81b868a84ff02dc611808500f2059c07181c701a6031c0d581fb04fe19ac1ab86b318ee18f41478295006a025a13fc0fb010a3ecc0c8420d866e333203cc385041a0ccc1bd827f066e01e46788367016e30ac07d8085029a07a40b380e301aa031c03085fd205601d431686b70c3a00441cd84270a2e33b42919050a05703040638033006a00ec5e4902b19d1414605b8c2b010a038c0e3806100ea18b431886b70d6a1874334801103fa0e7c8288ce899e3034c0638203041241921b3c14d016e07a42fe836719d2100c678852f0a2d0d9e05b814d06ce07a2828c0c1018e06a40d58bf117920144815c43f01550d9e06a80cd0bfa145c2978cf1096240ac6754079816e0ccc1bd8337029a07a40b380e3038e035406685fd034e0d9c0fe86690d6a18c403c85170a5e33c4258840319d633a4815c3a707e50d9e05b833306f605340f485fd06cd01e60b380e300c201e27d9c5fd0cba1ae433381fd06cf148c28b427f870a0834199837b06da3202106c16701c602dc0e38061041a09fc61180852122194c32b86b70d6618b4324836701763ecc62a8ff7807201ca7d9c0e30182031c0308073006600d45de82ed015231ec1549050982300d47d943679fca32440f38c81070e40ac63d427f82ce038c05b81c7200209fc6138c1118420a941b38c249823059c07180b7038e03540698061040a3ed47fe82cf0d5e30dc33d8ff684ff071c800827f02ce038c03090910ca61adc3168c11178600d4039500182ce038c1608fb4982301840b381c72122195c35986790ca61adc31680e301aa034c6088fb500e60b3c00280391f0a))) (q (q (ReplayFast.packedGroup 6 0x111c000851d1ef606243518fa51e5a14bc0e08cf918e6341c20188b290eb17f480c90b51a361144226887521dd406622390a0831f43540c745658aee43ea0c7d019214243c40e9808500c2406485083a301763dec2fe856507c63d3c0c790ff06ae0dac52d50ff80de00043058cab21fb03cc87a418f83a6021403080bb0c8a1ae4353867f0cba3dec2fe8f8518da03cc1ab8209031e103c3a48195050610a404a81a7052a02bc5ec45659ef617f42eb85cf0aee43bc2b290fb8ace2d242ce8b4a8acb191435c865d03a63dec04285fd1f0a0d5c0cb8a5901fe03f42b285c2a033116c1d1901908ae43ba80cc5d70b9e0f8c2bb90f103a6021403080bb0c8e1ad433b80d701963dec2fe90fb0ace29641ab83730c1632ac80c8256a1f7074c04280610176191435c865d1ef617f468d8f8508aa42dc1ab90f994b6065c2c380ff01fa170a87bc6b90d4d43d604782d301b1108e0488422a1e7018405d86430d6e18b403b8005178d43c6648860b192543be684860b1a1543b60e98f7b010a00341d0819706ae3eca875ccf51fab0b940008fd4a1d306240e48ca7188e0d041c150e785ae4242872c5fd21c702442134a718b3e29c2870c5050c21437e16282cf18f529c68178a70a1bb0cdc4e9c58513a542161719084a0a30e1c51949dd80c2414230fc61f13b9436e23390d985c6092a86bc4670b61229604885fd08be109c1d4840706c606242ff9045193e11441ff8cad1f4a41f45df81c105b230fc1cb81ab192a0e1c4525005800240127bdd0d52185323600085fd06fa321a642c08f0c8a1ae431086430d6e19b4316808500c20a3c1498295003200ac101820f18aa00e40088073045601dc07c8161063e10041ff8be5191a3dec642474f80c21d3a86ac0010bfa434e22c8520a1a31164297851c9f0b191c35a86770c861adc3168cad011e0b6c6498363074600040308f8505a608141068293049e0584010802b06660cdc0ab8c1ca19f43348018ca0a19b11247d950cb85860b3463d50c785be415280dc061190e328404782df203543162fe800119f93ece8018ca299fb119c290474f8ace2f1a350c74f010a074c1ab86a08e9f03747d946a19a360b2c2fe8f4f1a12114404880610176190c35b86370d4233147d28455016e2f5a350c5fd1e9e33f468d8d0908a20b2c03080bb0c861adc31686470d6a1a8433b826d1a360b2c6848451000201842eb85cf192215dc104856704ae1d3c1f88333066e001c60d807502c2057267ec5fd1e9e34241ff8f2d19f929be2b38a6ea1470b4c85150c38a1a3382860c1c918a142fe2c185c2816f0a6405b90baa12302442fe845501e642442134cf59f5233d2144c0611a160a2468050bb806a026a85cc0e3189d42de3058d128d0340dc34050b380c2429e8388bc6a0db023c14980210c02023c147829301b2083c836509d80ea426e0b08158a123008c06c507d88c216c283ac2e50b6141b607682baa0cb023c16f8293005e17f42308426a0a3158c5e35043857a16c2801c45b1fff0b7c2d84ff78ae60fe27e6cd1b096e30727dccc9b0d1b1a346554fb39f4a2f5a7cecfa5194500060008f8781c631127c1cc1d19ea03ec1ab819698e7313435181ab1fd10dae305836a989718fc6254c6d8bfa3e0a625cc9b059633d205bc42908450006000826d016d169603085a49823068482b8c36956b2f445ec84e9082b161420a465386aa170a31fc2c918d9169605d86430d6e18b4030828980760ffc03b418f85920d5c006800f032e103414440b79962000431f818f00023d0c62385a50002425c7a18bcf031e02dc7f681c700c217fc62986530176191c60f8c3f072e1ad41ab8a330d42161455a45a5831e314c03080b70002063c7a19097179e311c7f681c70b4a30fc2c286530176191c35a86a1156b194c06a80c700c217f42d38c4f1e9e109c626839b07520fc41ff8c4a866b0cd42e145a59fda068461f81c706ae169433f86b90c8a194c05d48759e9e34422d2c28705d629ca0c7c0011e8631cc00080d501a616c47a185ff072e063c43a9097179e02dc7f681c700c217f43008ab50b4a30dc65690a7182228ac51982b71f1e102c7d28d128b4b02dc00090971fda071c03085a4956b02dc00090971fda071c0308cf50b4b16947c74875999a0bac06a80d30b62000484b80b710ea28cc4ad90a704be3e3243ac0d501a616c42ce8ce4831f17fc00080d501a616c47a18397212e02dc2fe887518e62a7451a8ab5050232b46128c9b0c16063c0c68373195607946038cf182ce3fd2639c387199921d6000909701aa034c2d88f43179e17fc1cb80b7038e01843008cf1070e31cc61580930356070415b887499e33fb417a8a35156a16a48538cf498e703541c38cf518e61134228906c98e702dc00090971fda071c030862298c7059c84846a38d46342c2248d129827190c05d4c11870e0d5c4814bcf9f760b0c64d400181aa034c2d8800093bb08245e343f38bfa112c2278ffe86cf034c063820304120d9a1d2c5fd0896113c67680799e9e33aa000c00103c601e41d1c3a3059e0b4464043a399260b3467a407999ca0e9400081e313ba02dc2fe8079192233cc61a83a319560d5c1f9844d08a20fd68018d1087e70e8c6558209016e30d404281c701aa031c03085fd0176191432386b90d6a19fc35082890b0a) (ReplayFast.packedGroup 6 0x41fa5a5c28918aa021403086b1074602ec32186b70d0e32dc7bd8c0d16962ef406780d70ac6312c17bc5fd0b4e167c17b8a5a98970fe46854c0d85121ac47bd8cad21aa312a5dec08f0176190c35b86870aca2f1c199820304fe0a4414a82f09697023c5de8cb68513315404280610d620e8c05d86470d6a19dc32286b90cfe197432186b70c5a32dc1f18b4b05120d5c6408c0d19e90a262e785d70aee3dec04285fd14b61d240cb819514b2002c07c81a70b4e0a0c5fd8289052a0a6402c8bd9190b03b40544b4b8b9e1ac42eb83e30aee0e8c62a8cb71ef6021403085fd1696320464d8cf5011e159c5a48bc7040616745dbc291052a188a5a5c6b118aa021403083a301762d2c6498c77176e401483f4bb781ae115464283a119112d2e7bd80790d62173c2eb83e30aee31540428061074602ec32386b50cee00045db8cbb20da030c2e785d707c615dc7bd85fd1a02159c7fa8b4a9a033dec1f1808500c202ec32286b90d4e190c35b862d0bfa0a247968d130742341a65dc3e30bfa32b4820856706e629625dbc6b118aa021403083a30176191435c86a7196e032c06b8459176e2ef61498cbb051d2ede6568bb70d411ac662a8079010a116c5de8fbb0d62406c64046b1810a018405d86450d7219fc32e845b196e3dec2fe83570e92065c0ca800b034e0a0c14a8299052e42cc3584bbd98aa2ef422d8d0119d6431c64d4d0198aa2ef422d8cb7010a018416180bb0c8e1ad433b9019208a31dc04280610176191435c86a708b63dec2d885ad0186277464fc471001e3e9a62ac1d30392311a5decc9f00f23eec65b8f7b010a01842fe80bb0c8a1ae432e867f1a0232041ab8749032e065400581a705060a5414c82970d632ef43588c549a03191c35a867708b601848394c9f9ef6021403085fd08b6400c8218c9b03a602ec680864507fe1ae464f865d0d4e3cb487685b11f66030c683c40f198310a42384cbb84060a548384cb780f232dc0c5905f196f01e465b90d51f0132de22d90d900f2116c65981d31ef6021403085fd219602ec32286b90cba32dc65d9009218e325484c90f8996f01e465981d31ef602148018c952132341c0cb819508020ffc07a80f901f6069c6608cb717d630240bb80590942050a804c5fd20110bde1b482f6a0ff182c6485071810a018405d86470d6a19dc7bd8f8f049e0ccc13f501b841242ca80cc2df218e16d42b1901a9feb16745a44f81996633243058cc49a0f021403080791f7602ec32286b90cba190c35b862d04f63dec00085fd21321d140cb80f5000603ec03a909b181134060428c7720e243ca67cccc5096e30225a5c5fd169a169c5a545a58746437c7d440fd8a82162a03ccf7b000217f403c806d212e0b5407e84470b4a16c467c8cf501e603642d4878a99f342d47bd80010d2231367a588b28b4b111c16a83e32122428435140fd80f20b540008f8100f20b5484b806d1ef6062400085fd01fa16941bf8383070a0ccc1a08c4d1f5233e4079909101b2022c3c581c10b0a1bec62781ab17a133e60008c3f180e03cc0b380fb01b23fd404581ab177d3136042806101fe0d6416580bb0c8e1ad432a84571899169607e807905aa425c0368f7b000231cc2d88d0719f216946804d0799ea03cc8488d0701b116962fe85a49a032edc6564c7388b2116c1ac88751897182c348487588ae33aa1acc45b08ae342a07fc457194103f600085fd01fa0d647d480ff096e1484670435981fa3ea407f84b708b2338207fc0fd00f2000416a83830682425c7bd808500c2301c84882cb183202ec3c390f70c8903f603c82d5212e3dec042800100c203f42d88c4b0176191435c86a701fe31cc042806100f2425c16a80fd0b62312c05d806d1ef600042fe83590b4b0d5c3a4887481fb01e484b808500c203f422d8c4b0176169422c8cf28b4b191435c86a708b601e484b84590d4103f603c82d5212e3dec042800100c2116c62580bb0c8a1ae435380fd01ff326c67a90910f0e33b207ec08500c202ec32286b90cba3dec2fe835906ae296c2d281970c16340407f80fd1e5a42dc2c385c29f0b0d5485f4f8183a643a2683c5a119d933e684b8f7b000217f429086918bfa34246558d1b1e9e0d5c3488d1098e7191435c86a700f2425c00085fd18c71484350cf7b010a346c65586a10f0e3442626cc1718c631323c3c3a108290d663058f8480f3000403c8359088e428416b8fa9216a113484886a31e9634421acc07905ae00047c08f7b0bfa0d643c380f3212203646448fa9011e1e2c2c28c768f0f01e47bd83591f520b5c0008f810bfa1e1c66a8f4f01e6336406c808f20fe1e2a3c3c35900f20b5c0008f811ef617f42eb85cf07c642847d485770ace1e1c43ac0f301b11e7e2ce8fa886b31e7c22c83588f3f1e7c22b8cd48f3f01e47d48c7f000201e416b83830666021403082cf0ace15963cf80ba86b30754860418f858e3e5203ccf7b0bfa063c1ac84472142193c2b2807886b3063c00085fd06b2434c6794359831e03cc7bd8085000201842fe81d510ea42841d18cf50176191435c86a70aca33ac0378f4f19da168406c82d306b2326a2d0c5fd011e16843c5456599ea32042fe85d70b9e0f8c2b24875831e32047bd85fd0bae173c22b845b19d615dc87d8cf4831f00042fe818f088e148443a48b38bfa)) (q (ReplayFast.packedGroup 6 0x1592125c9dd011a3e4403c85fd0002069401580f502060e941f186a300c2092c34688b3010e187a1d2c0d705260e924eec00318510fce22d90d908b6191422d80010bfa148407f845b16960fcc0468f91000201e42fe81a502062fd416f90cb00c2277463b9025180a2f94648808702ca3f947f049dd81fe116c5a583f3011a3e4400080790bfa069400f810317ea0b7c01690cb18962f241fd8bdb0412021c030856313ba405c225867b18362fe4357833702ca3ff25fad0cb0b6a15b464386451793305c5e48bf498972f9c5e48c0687e7432c00180010bfa30cc6118521000630c48638c250412022461380e5016e30d41f990b289cf139c2e14b4b88b6436422d8b4b1f22191407f80790bfa023400081a50206432c2d882df049630366448bdb98322fdc5e4c33702ca3ed2322c003000217f429080b684970e842248089219600047c880610176190c32286470d6e1ae435a862d0c4219dc1258bc9179f40446024bc98bfa023400081a5020603d47c880610412004401b8bdb066e3e52125c5fd011a00040d281031f222f9c603824b18ed2d2e22d80031866436407f8003184e00042fe85210006308c2d882df184a082422480890586039403080b7214d23f67dd8bcf1929092e0b285aa81ff000c0d080010bfa193c07f8c2b19ea02340d2802d049616141b5cced06b31154213424b81fe092c1698c9a81ff193c00080ff06d6425c16a867f06b10dae07f8003000217f41b588fd01223d3c2138c31005a069247ec36b0c9e0e8c07f80010bfa23f433f852116952ef60308c1d195a324c0eb83371f4621d25a5c2d3000602dc459865705c7182c17146578bfa023400081a5020603d47c8800303420184044844d0b0a31dc5f38c0702ca0cdc0a886570d66192405d80e3187d22ce00180b70bfa023400081a5020603d47c88061195a346c43a8087216a195c3598649116602ea47ec003000230c4452806f21f90dae07f80010bfa148432780ff000600042fe836b0122109c0168f7711f90dae32780ff0006068400086a70cfe0b4c346836b156b3e447e648b381c6314a33fc5fd0cfd22960018c1081ff09b407f474f980e33c461f4359800606840008c372122415a07fc00308b2035c06581a1000217f43a78359114a0694015829301fe161484884571a05229622b8c308e9f035c0009091000602dc32783a301ae032c0d080010bfa1d3c7c881a5005603d40818293074a038c3468c530b0a313a3a7c44701ae032c00181a1186e308c61990570112428c1498bb5040603743a743a5888e000c0d08061074a021c05d86470d6a195443a8585191230643588bf690eb018460e8bfb0d62324a1d2c44701ae032c0308071074a31dc6038089066e02ec7f8903c8f0f075c60e8c190e8b161460346b1866e40ea353c00311f919fe0468fc1034a007c081867f01b11a8601b869182ca01ca33fc0eb038919767e4862c8c9f116c850424b800600042fe8c2b1936023412543a5800600042fe8c331946092e80681a4816f075c0ed8c1b1f2230d2001cf87000501e60729014800701e405b818b000602dc2239074816f000c03c8f7b0bfa17fc05b824b05060e941ab8a5b0b520e5c6298413870e28aa1d2c003049642d42fe864f19ea33cc7a784511165092e1258003088e00042fe8413074a16862908cf288273dec03c83f58bfe0fd41c981e887eb176c2e7834883d309fc0f440b7800601e47bd8001016e42d4141828908a2113462682e285ef0e1c0f442e38bfa0fd2144c5db0b9e17fc67a8cad011e0b6c1cb8c53070e0d240f44283a016332205bc003001a326c05b90450896431465540b7889e43344528caa801b111c83290c7219d000e03c80030316000c03c8fd4800732dc03c8f7b010a000403085fd18aa000c84b8bcf0176191435c865d0cfe1a9c14482e3016e0a0c67a8ceb1e9e33b42d08585082a104c006800f0852064c14281a7052a0a645e480ed015d0a0e6398bcf18aa02142fe835714b61d240cb8195001603e40d38283052a0a6414b8fe90d42182c2c286911e96340a05bc2e3051231540428061196e01e40019097179e02ec32286b90d4e190c35b86371ef617f417b8cf50f0e33b40488fa508aa02dc5e442f785c60a2462a808500c232dc03c8003212e2f3c05d86450d721a9c33f865d1ef600042fe83570e92065c0ca800d001603e40d38283052a0a6414b82f70d42182c63146a197f62f6463a805719090bde2fe8f7b06ae1d2404280c508b211543508ab50c1602a45fd805718e90b8e00190971ef60b8c6398ca100da3fda171c2e300060a2400090970bfa14847dc42e38006425c64d8289195a31540428061196e01e45e780bb0c8a1ae435384590c161a82144c00304970b8c22d824a8007315465b8f7b010a01842fe86b1074602ec32186450c8e1adc35c86b50c5a1a1c32e867f0d4e19dc1448875000633ac6408cf51e9e33b480b84150ac60e7c28d8ce880073dec13d8c730746315404285fd06ae296c0cb800b05060a647f48003205a324a001cc55010a3dec1ab8197000603d42fe8745000201847ca901700e60ccc17b816102ae3e0a43ac28918aa021403086b1074601e47bd80010bfa2d2c67588751902326c0378f4f20da33b406183f90176191435c86a70ac6327c5e34b4b85121ac45a58c93191a) (q (ReplayFast.packedGroup 6 0xa26079845701b10a0e23f84ec800b001404782d3052600843278277049609fe079845901b1092e0008bb10407182c5d640ffa052026a05cc88906da227205bc001171a2dfc86e8bb081670d5427590be80f30d4c27340059932193c0028c1080130bec06c400584ee00042fe85d70b9e2e345ce8ba717620d5c2c28a5b1e6a3d2c2bb8a6f1745000e13b8b9c80030004002807900120b841bf8383070a0ccc1a080030166329c05b845f0cfd02ce05c8003800a002400082e107060d0484b80031f51002600480b3017300140c5800505ca41f2059c0b30012001405c818a800701e400181a118ae161482440b9800a00042fe82e506fe0e0c1c2833319fa02de2fe808d0002069407a8fc1034e3e4403c80b719e2076462840b797fe073c60d40b3801201e405980b9000a000c00080611846309c05b808f1f360b74149829506fe0e0c1018fd8816f001482f88a480f3001405b807901fe3d0c00280b700f203fc00082e107060d04199837f070a425c04885fd13ba3f040d28283034e03d41794079800a0004873807881ff02dc04880010bfa002412581a5005a109c06b844708c2169407f424b816e002400280031846309c160824b031502de0028003034200042fe80b7212e0b841bf8383070a0ccc1a08289217209fc0468fc1034a069c07a874f0b0a3ea2144c005016e000417083830682425c14485fd05c6023400081a501ea3f040d3800507060ccc1bf838505e71d3c1658fa885c7000c45285b117fa119c2328c35096e30c2144c005016e0004170837f0bfe27741cc82838bfa023400081a501ea3f040d38005209a0b841c1834106660dfc1c2909700da018433f90610e9e031422380871f8602ec5ef803718d102de00285db0b9e02dc13f8f9100f20d342e3427f81c6000c60f40b7800a00042ed85cf016e0af41c189dd1f220d3205bc009000a062c05b844720ea001205bc005016e419c07fc5fd011a00040d280f500563f040d38f91000a01841bf838305260e1419990610e9e021c05d86430c8e1adc35a86650caa07ec0a88bfe816f002400283630006309c6198c23016e113487540b7800630cc04480050002018405d8fdd0c8e229461286b505ca19dc7f183828013001400180010bb6173c16b8383123a0d32002c003000217f40028c2b011a0694016836b0006001483c8c2b0bfa023400081a502062fc40b280ff00f241ac0d080890012320484b8c9b11fa161467a80b720ee076486d8cf2816f111c224908519d50026001800520f200240e58c46801303fc0028cb3000641e461585fd011a00040d2810317e2059403c85ab0c5a1adc32182c10112018405d844708961682002c0ff000600042fe8005001201b484b88fd051202dc2fe8f4f0122101c001800104fe31b461881a5005a109c22f82e284ff17f4048800105e60a0c00180010bfa2ff413f84b70a4230d2179c003000201847c88c271fda30dc07284510176190c35b862d04fe439401683a9185a00ec1ff909c8513118486c40098bfa00140018001001202de7e580b6801303fc86585fd000a3d3c04884070006000400490091862321c0728f91034a040c5e4400981fe00142fe809100020024141c1a5005a0d62004d0cb0496101c0018061186e309c6118fd108a2039413f90e5075230b41ff90f30c560024128427f88be1a9a125c5fd1e9e000c000806108c24194872802d07523ddc6168c271862308c612803b07fe039403b862d0d6e19cc8394005800606841f98005212e22947c8878707e6001484b88a50bfa023400081a5020603fc03c8f910c7e01841258c1917ee328c01b8165010e31a405d8447216a1484688424b87e6001484b88a50bfa023400081a5020603fc03c8f910c7e0184044824b0176111c225844d1f25092e00181a1212e187c03086430d6e18b412585850d422f9a125c6430d6e18b403086a117f5001612583f301fe000c00085fd0746188c7c8800503ae02dc1be8c16800b03fc1f9824b0746188c2fe808d0002069408180791f2230341f983a301fe092c3118f910bb6173c1a880030342195c13d8005050611342058288800b09f404485fd011a00040d2810301ea01e47c880610176190c32386b70d6a18b432a88750d1a00148128c050d222f92002c08900c202ec32386b50cee190c35b86870c6e0a5400181a105e63e3c2cd827f178e09542048005040a0cdc04d8c0305522eca346c06118122fac3588c7a8caf17f40468001034a040c07a8f910cae2ef2311c003000230dc4528c27186630c46118089089a188c7a580b68c47039404780030342018405d86430c8e1adc35a862d0cee188c5fe83370aca093c2cd8203176d188e07280030c4604045ee85ab02da307a311c06f011e000c0308623041a01cc61080330076083c01883a71859188e000806f2135092e1f9824b212e43543114645870e07ea311c8a51f22000c0d086230c3e3fcc2c28fcc8c3f1d1460e43a5997a32542c28cc88497000c12580b708b21912125c0ff07e60e8c4ee85fd011a00040d2810301ea00ac7c88079074a14841f983a301fe27740468f9100f217f400081a5005603d408183a5179e0fcc07f83a313ba3e44346807907c61a8c1258cf904fa0a5430f468d8112188e60c84b71a21187e1f185cf0bae15dc0308ab51f1e188c2b3902f06ca) (ReplayFast.packedGroup 6 0x140a1fbc06f07ed0fe603783f88b0f000481a4583875e3cfa276c06d1e3513ae0008bac89cf00045d5442780022e9a209c001174510360008b90881700045c243fb80022dfa1fac00116f90fce0008b7a874b00045c043a380022e721b5c2e520a50d9e2c8860886b305cc0fe435182c20bda19ad09500e5064604280f90352064217bc10102b701ac0ad42f3887e11c20aec06b02b90b6e2ca82b4854b0b0c073838705e1092e30c8f2483d301bc1fd41a59d520cdc71440f58d2a1ab203cc2770405001635b865a8007336466680050006080c04481890bb6173c7c8834b034217fc1c981e9081601e484b826711fa03d447e8cb1188a075c03180e7070e3fac7c740f581123e445ff8c0905b60e1c1794079800a000c101827500f102ee04180e1053a00fc04b40798bfe0e5c7c8824b0bb6173c1a88079011206240d090cb03d2102c206840905b6075c07a80d3018206946208c3d18760cdc1b390c90cf61abc32586290176038431c80f7066906960eb90cb1f22092c0d2906905ee039c1c380bb1f1e190c14a86b704fa40c433281a706b10696152836b034a0e1c5dd8f8e834b2f0c62d8c95053600fc07f40f59f22092c86582db011a17f40d280f502060e8c61e8c3b17be0cdc1028043049e0044840867a874717f404681a502063f040d381d721963e4412582f701ce0e1c05d8f8f0c860a5435b827d0cca0d660fd816317c60a5c5f342f7849631ec5f58c5b216208147db835485b73e445ff8c091806073407383871f1e0a5414b827d180d01e6044818903423e4404680010bb6173c2ff8b9d172a2dfc161806303ae0e5c7f78b8500f20e1c13e82db052a0d447c7840b05ed0bce84b80670ec6305c179861e80f302247c88001172a3fbc5bf8b8500c6075c1c3807916fa03dc0b1835903c22eb422580bb0c86191c35b86b50cca19540ff81510666141c0f4435980023e445bf8063011217f47e081a703f619ac35986490176111c2258521175901e60008b91172a17f4300906902062dec15b8f770532243c48c81e11206161c03c8bac86ab03dc0b1815086a702340f0827e866b010c00842f5805a005c1ef420380022e62001c0010006001413b820285ab3fec672424b80c601946024203831206840468001174e193c5d8858517220b4c149802b1eee07841014005800a30a203fc3090b85001666685ff00fe0e5c0029097049632f46278ca3070e0d5c519835921b60e8c68942a581ce037c5e1424b800a01fc2ff839704de425c0008b95054a436c1a9407f800a000419a800500020bd4125800504d600045d88001212e2e441ab85850bfe29cc538825f072a01fa125c00505aa435c002800104960cd61358b9c85eb09ac5d3424b800a193c135824a85e7119484242e3811e3ca2002c005185102de0278f2e800b001466640b385be16d203fc35706a9003614e80e11f1d001600680052196074c04285db0b9e17fc1cb807f018e034c0598c89197a344c6278065070e039c85b8d1103ca0d4460c895b066e27141ab85a90b3a328c31882f4816701fc06980c70bfe00141cb800d05e60794059828f188a0a542ed85cf06a207a427590cb03a60214171838701ce256c20583f30b060e946028335016d0fce64983a580ca3e3a171c5db0b9e0d4463d8cc9216202dc7bc83690b3a275205bc1e909d60fcc4ad40b38bb6173c1a885ff072e432c05980b7187a30fc6298bff066e0b8a05bc1e909d6074c042838701ce256c205861f00c602ec32486b30d260e942c2858318ee0cdc05b43a583a6324c6568337205502ce1d29099215d01fe002800d2196074c04285fd00fe322465e8c4f070e039c1fa90b71a22148422380b287eb32f462783871a2617fc1cb8ca306ae28cc1d1c59d146901fe002800d0bfa0e8c869807e87e7160c05bc653138902ce032808f01ae0a3c14a8f8e80ff001400680b3049602dc03f90f0816f02dc628407f81d201241f983f503a6021407380652196113405d86430d6e19942ff83970c160e1c034841300fe05840ff85231e61104e27585d70b9e15dc684856714623e1455843f3816e346a059c5ff072e07040598c530c163142059c5fd070e0fcc30580b317ad0fce2fe8d1b17b213a40d588a8874717f4664860b21a63312128c06504a10dae04786011f9e0a3a059c1ab1152227405988ac86a700045d88b91170a16141ab9050801b00141a982df2096180404782df051e0a4c10782bb00420a5413d800d2196074c04283a306d600045c68b851fde01941c38f8e874700045ca836b81d2414a1a9c3e9000a0d4c1b5437d80d201fa1b5cca306ae32f42fe85ff072e313c1c38cfd06b317f4515850d1a210d4e22d85fd0a420bca1a0c64901750bce00283f509d23382152c0010bfa2e445ca8b851e6a0d5c20940b789d20fd2002c005018e034c06080d5038e02dc6158c331846022403282cd07d2304461b82a521460a3c2268c21176a0a5401f8cc101fe037c60f40b785e633641a083a30bb6173c1a98351016e0a9485181c104ee021400085fd171a2dfc5d88b8517122dec0328337089a00fc0d580df112e40cc2048890816f176c2e7835306a20d0405b43558b0a42ba1a9c341000a079413b824a86830fa400242f38002000a05bc277016d0b8e1ab89d2816f00045c88357016d001600080050005))))) (q (q (q (ReplayFast.packedGroup 6 0x147c1b98ee29a17143428587849a13032c05e84749a0f1324294473d8e7a185c06480c707060e52681c373183534061e2855099fb16643074cf99bca37740d58d6699e7046c1924cf1860e3362676c307064933a6045808d0385336608b8324999b089c8234cb3812202346594cc988f613142494cc5823a0c9265ec14f098a12ea65dc1130649163e29e82810812163a65bc221208d32ce240850099630bf4159473986e60da439c4c95861e3252653c53d0aa5328611b82b8991b022c0468c89991a32246f381ad1b1532366468e42993f09c41cc4c9b8bd6182264ac18d06b9324e045808d0381324601280c702bd32366ef81af1af932260d481ab1ad1321e2848748990b3ec40a84c8180aa02b263dc5a70c1d31de140835a98eb086c10e85e283b70b340ed902698e704cc1984c6d80a231a607582a70159318e0ef819c886f10dc3044c5b88ca0fe262bc45708e131560168c211e42050a629c04d06f931461e18556989f14f42aa4c4d85d60e22625c4e9081d311e02b8146988b16142084c418cc218f404c4c3f8d0e18ea61ed093012d1a5e02286969877023c16e80d8986b03940394c2d8806123c03a905b024130ae0878f749853016c0184c27840e0a6c8444c218a8e17c42f14c1f857e081c14b828497ef0774084815e88bb11745fb442f8bde17ea04ac095085d0abe1578c1d81d602b260dc2810b3a3b2260cc27f0731305e13b8184982711ec2608492982314ec2a94c0d89ae14da604c2fd07313016097832c980708dc1954bff826e0cb25fec6170c11052e081819c828b052c00b814497f7167430744f1810a02242784bf98902128a3cec4d117bd1e6e04480870f3616343ce4bf7875e07a25fac537073209fc1ca4bf187863d525f5c5fd0c110f8604180870547089c15143d987b2006c1f04be7886a11b25f2c0ed01592f8e2ef856097bf12042524bdd890212a21afc36906bd2f6e041808705412f6605381c497af08fc1974bcf8a0a183219dc30706da0cea5e4c3d10ac116362ce858c89e314242784b91810a02245c84bc785ba0dfa5e1c3bb0aa12ef609d84a8977715142a18030976f120427d4bb58b8a18225d9c13d065d2ec609884a485430bac1504bad823a06da5d5c23f06552e9e2f486089747083c146442d8112020c2164b9d8112021c5ca4b9985fa0e4a0dac085010607dc0da4b958a7a163a5c8c47d09e52e36044844d0c612e267ab80d9011607025c2c0550155018e01e806301be2e041aa8fe70c6d2e060d780968cbb00ec1ff83f10cba01d25bfc04901552df60ee810903392dee2ca84448b4313d42d04b4b818a030c2d84889812e22240fe4ab5821e0672339c0e5058e08243394a7381ae11c2538c1e302b11466272851894df116428f4a5b88fe12e2519c4e50a41277616b830287670ecc1d885e2834b069476f468d855e1a320e9d0bd03a5274e28381fc938b08141068faf049d256e189832a928f01ac0f180d8923b424c04c491981ba00d4039490f8596409a47ec0d708dd09fe16b81e704fd22ce0f38762914b050c0a5810506552276080815e86d7078c035836a912f05640168f44912307f404c88898c4a199a43ac3ad07bd1e1e01a81ab06691d8e1728f3c8e9f118c1fc47458c7218ea35cc1e30cad1ade81c81fc8d6b0e9c359c4631e8919c607381af007a19c2358c4570d4919c614c86708d5f115c23746ad86120d6a353c0c301820dfa352c3a71e891a8e01783dc8d430c3c1ae469b8c623f1234bc48f02411a5617285b28ce70a6401a86728d27078c0ae46918422092208fd047023d1a3622080ac8d1300ac085832d04911a1e81b80728d0307240d48037066919fe076843f015919ee2af8677874e0f7a339c2850d0201ca338c09721060a121d6c3ad0756178a2d5c0731f6216aa337c307064519ae160865b81c200fc14e86528caf04040ac434fa07e063a1a3c3470baa0d3a32ac255203e0fc2329c0830d110036041800c81ff020c07f465180ca2f1a2b2c0650ac9192e06f9032882b022420a435583960d52144c06f051119260e590008c8f020c85d4643858e251a03bc06100ed01ce030807280eb018403a424f80ca093a04dc08301350a160438284832702140c94197810a065a1f8c06707e1025e0418096882302242084195810a0652129c06504a5095e032825684ab019412a415180c60542207c089081d02660418098850f021c143463f8d6a19c231cc6b50ca118c635b8c1286eb1adc1ba462b8d6e1a92314c6950d35189e359866a8c3b1ae430e46238d721a5a310c6b90cdd004631480108c3f189c008461d8c4200421bac61d00210cd607180610669074e1ab81d305920dd20c7c065031d16ae07d80631fb506460e4819088ef023c23b428b811e0a2a2d4c06f1e5516960788f30883f024420f40b1811602c2056c08b01590cbe2f5832e88430244210442581221092131c06d04c50a4e0478292851b023c146428f811e0a3a148c08f052112962f484a489fb17f427e44ff8bfa13fa280c5fd0a0113ee2fe84fa82af01ac0ab415f80d6057a055c08b015502a604580a8815f022c057415980d605622b0c5e70ac112ae2f484aa894f17a425344a38bd2128a254c5e909510cb62f5832c866317ac19845a1811a3c8a0cfc08d033d0676046819c834702340d145038bfa) (ReplayFast.packedGroup 6 0x5fe35b81cb00d601bc0e78e3d182a1b9c010816d00d2104c0898f291e6e14bc2e5817f0a66071435f46b781a202fc23a86e7004205b407180370d6e1a1e34386688d6f148c373802102da038c0fe85cb80de008437385cb035e36c22e5c1a9034e05b403780690826033405f806b003e004c055843f088230bc0cf85cb19ee38dc79b86b71e2e12bc78a45cb817e004c055843500de01a420984030d8e172c682852f09f51b1e05f80130156110421a843f0152044c03580691e6e1adc27d817f0956178436386d1065e0f0c12186dc985f01bc0348413185e397c35b84031cc13c8e0d780df01313a0e31c865e9a6f11ec25c4d35835e22423a2c03d01be1d12373c06900de35421fac5dd0951008601083f500d201bc6a8806b0dcd1ade29a86090a67034405f844108e10fee0358069096e0fea010c06f00da3a0c7538e83000214cc03780211e5214d46698608819f059c35b8072804334dc01d8e8307ea034406780bf00de01ac02f80211c4e34d40ec84711de23cf473b85950112112c071828d1d720b1c7f04f1d853a026a69bce831a6e01bc7734e8387ea34dc1ff84b700d6389271cc205049d383e1408f1c9c1b167c2b44e058b3e37b61b6860e9a6f375c03482031bb614cc6998f288dcf12dc69d46e187fe3baa299c3f500de01ac0348ded00de01ac2998ef3095e389a299c06b080212dc71543f59e520fd470286e107fe10043738533000234dc7754e0984121942703c227064d1b9e6ed8cfa8dcb0b1c7ef46e19e520fd4702853301a2033c037806b00d2061479e86e50dce17ec2f685b30dc2167c77b4dd781a202fc6eb45ab806a16aa299ce07080214cc77e4e0780de14cc77a4e0587ea01bc03580691bdb354469d84b11aa9376e01180130bd2179c1ef4dd7887a11c21facf2900d20fd4695c52f1aad0fd67948d2b07e934d606880bf086611c2695c3ff00de14bc77a43f59e520fd42978d2b0a6a34d426984d10dcd34d677680010046004c1ef83db06cf179c1b34d2b8002008c0098d2b09420f7c1ed85e70b2234ce29a86089a5701ac2978e3902ce3a0a5f9c52f1dd90fd6034806f07ea34cc706806b1bae034405f8f290a5e382c0bf816b0806381426186e70da21e7470482f300de378c6f581bd1a6a35aa1facf291a560ffc20083f501a2033403580690a5e381c6ed8ded02fe059c79a8bf317be1482704c0d1019a02fc00f819f05e607125f9c023002615ec1ef43f597e601a41fa8e0f1c1214d469bcd37087a182269bc0d1017e11c269ac1ab0d7d34ae0348d371e5201a40358d2b096214bc69a464b810a192a723c4c70a4d2fce01180130bd2179c1ef8bf29b1f00d47f04d819c4a059c73a4c3f987e02623a2c1af0e8934f669e8e47035a363a69ec1af03523602697c4f70a3934b61028f229a430e842074d1f88fa124268ecd1f1a5e34740d58d2c9a3f347c69081ad1a79347e0d781a91a3d3e8e11385568e8b02643a281209f2b0d8c8374f9388f612527c7c06b02f93d2e03580691e953e1e1b186109f0b164c3044f838236126232ec39d0cb93e062cf860c9ef735540b48d3a9e973d0c7a58d3100d601a47bcc1631a753d2e0358f4300d235027a1cf4302ce05b46ea4f439bca05947094f3f82ce39f2377c36d0c211b1e37786c69e7b01bc03580691c4e35440b38e769e6b1b841f586cc9e5f164c1218f2b97c60caa36cc5270db13ca606880bf08e93c8e16086509e3717742f0821e9d6f081416782509c870124074837c894f006c0118029005e3c842534e299e8207a26f3c46503d116d606280c30b69377e16280e1204d376627a8f74832f13a40cb4dd3876e178a6cdc0bf017a0ea402c80309b1713dc79c4257858e095a462c10d02bd1c960e081c502063dd237bc6f70e4a1ee408d88c48e4b045c08e883c8def1f94440811913351b1e35f86d1023a1b1a377c7250dde046c37b47258232045c3924d1b80d6401a277c18d09dd342e255848307b932f61e18cb18a7a154260bc1c1037e0144056478b8a7615423c0c59d1f3d1d5618b812b065d1d462ca80a7056d1d361c9874985d216e23a1ceef1ab20ffc77b473d9a923a941ff8ea68e6b3a7c75485851d5d1c5e23c8717044208ec3a68ca70ea91c5e23c808b011e32c237fc6ff08f11c3e045808f0b26090c15c46ff8116023c17e86f1846e0aca376c23706611b1630b84d50bf511e623c875b08f21b1468446e38b4e38ba362c735192202440128015011a324c37886c509a2135c3a181430d9611ec08c814f197a374c6ec850509d213fc3a446c58c2e1cd464880cb0192031c2fd85ed0ea216d41c187550b4e38bc0a786cb182e0e4223ccc910e7a342c30c8c931a3611e436285fb0dc61c6a362c6ed0122009400a808d09a2135c0a1870d0d8a11ec08c814f197a374c6ec850509d213fc38746e38196032406385ed0e2e16d41c185a706e63b9223ccc930192031c04784790dfe0a041c183731d6d11e606580c7011a11e4272818d0a42143472d44798c320dcc6c58281012202343c58cb309fe14043c0850508f2174c65e85fb09ae1b8a6c5c30f06b535a608c8cc89a371cf406580c9018e023c38f87a9070616c468187a49a270c3c1b98c769a230a746cd4d0b9a2214146858091011a13fa688cd110e791e1e0e487869a23032c06480c70706)) (q (ReplayFast.packedGroup 6 0xbc2454d1f8786347a879c3b303d143c60898fe6a1df06fc876c1c121d701440a350e9898e132441250e78986131441350c5a18a140286fc10d02b511ce06a8472a1bb16746f650db8c0a0e6286cc11b1061435e1e68560a1ab26344d884cd1341433601086cca197432c86650cf80d20612363d0cd09821b1c42250cd9646130c56e50cb8982131c56550c982b20d1a863c5410b36162a83fd07f0945431622f851ea183131c26487dca17f02b40e25009a012111285ec44501da11d285dc2d305193eb60908fad03f942e61d48420a16f142c72350b58b3a183277dcefb1dda10ac6db503582620712204c409206940f62f8903ca167167485150b18b3a16da857c59f0b6d429e14b85b8a0a3167482850a38a1a1832850c0c32155420626a9080a13b044c0df509b85d616e284cc227182142561e8846ca12311542115089880e3c62842c59f20a1420e02880a8a10304c42554945844e251283fc4a90262138283ecdd3129541e62f885490bc541d61dd84a8836f045c0db50738902128c5ef9071875241b602c83dca0d7044c6765069897e4062832c0e71a59418602d80570951416e1b68388a0af169c306447d88fa133424950518a161832825c5410b4e3f0a824c36d20dd41162858526a08717c41a6504182361eca81ec25f069140ee02980b09ba7089c33743b5876a374a81ac5410b4e162239dc0210e7540ce2d3897aa06304742e0502f81da02aa680c53d1a0140b61db854aa057115421050258442155a2e0c5c1092d407e2608b58a03711ec1e28490a033142c2944d859afa361c3058d84a02f21ac2658aeea02b15dc2c0501188aa11d2806c50d0c21402e2fc8608a0131154871452d83e614b2803c1f70f792ef61e98bbca00b040c0a050038bd22faa3bdc0210ef51d76010875ca0030aa415382789ffb3dd40e04ffb805600b414980d721c53f7e06980d51fbd3fde16e8ff583be0dfa7f9c11306213fc6016801b028d3fbe2d38b4086b70da41ad4fed8226124a35bc5e50d6d3fae1dd8cb09fd306240e04fe7897e124a7f2c11d06213f8e23082df1fbf0a4c01790e29fbb0774084819e9fb72ccc2cf8b2c95d316742d38ae89fb316742d38b5c9fab16742d38b2e9fa316742d389ba9f9f047408d87b09f9b016c1ef4fcb8a1218427e4cddb03093f160ef81c097fb17945fe4fc387d615a27e0c36914d93eee1b4906e9f733d142bb4fb79a5e2bb27dac11d19d93ece08e849287ab0f547d8c2450ac13ebe6fa8e010c1637fa7d3c5bf06493d2e475811d166d3cf62cf860e9e470fac40e4f1da08e29d2730c11d0931377e1b49058986f0bfc15d4c33892617062e083249113037c4444c3183ca057a344c1010d11194e07086528c7f039c31f435581be0d52612c0831bbd308e1e0878a83b701940ed435981c60d62338c2bf0ce11d8e0458762970300fc78e419783aa065a3bfc0f318ad1b7601e8b808d0305b43404415889a1052346c1e10db909360f0824c8c8f00f479144eb81da1a32209c0dd0c8d0fee04285fd011230cc7a78c31010e309484b8c2320ca30dc2eb85cf0efd03462fe81a3005a3efc06a90e303be000a037c0cd00d201bc20985fd01a20fec29084ea822307840884e37825e3d9a2d0c1e10b410aae21d82ab1c6e39840564f3580a6092278bc423084212041d484a89cc3006400d828d01ae108272fc085010e0d8271bc0c3018a0a3401784208f27119c16f80d88eff159c2bb879a87c31c8c2168089010e0f842c8877d8efa16343bf43e187c21e543c987198112021c2c643e187c21c642ca8e369993046c6644719973a1c6271bcb9d0ef91c8e21687228e5f13442fd472b8946174c2fd47238e4616443978b9d0e55379e2f0834c9bb7057444e8186815f03b40574257852e0a92104c20904ad37667a18d5482d33d0c69d8f4302d235026ebcc110aa614f45824d358a1a0a0a697c59f0b3a2b9a695cb31078a2c225f9c03517e504460888dd88ec701a407487629a0b05e47214b7f81d22dfa61ec04b020205d40a14c35890213f2617c1e1029530562a4803088ef15b46f34215842a11da5f9c0dd187a01ca373c11109f23dd236ec45f1a5d1b6601b8c348b5f078c1c045ad8b5a035c2d746d180aa02a2363c4c509922c8a35dc04f06f9170e18385c28d6f1854304463f835e1ada1f2c63b0c7e08b21aac03d1a69093627b819e82ff17a42f284d8817f34cc23a40238a5e11d2010c02102263d2c06880bf08ea01a403580231a7605fc2588d55096e34aa011c02301c603740bf83ff01a202fc2388d89087e39d2011c021006e01cc01186c680bf3c0477d85851d7d008e3168fe70c5e008401b817f0802044c036806b00d2017c0be86bb07ca39ec7158eab00460d540e580f71df211241d0824d0c390f960348021022601ac0be8ddb0c5e18940bf80370802034405f8dd70da211bc214843f0dba0f9428286d88dbb384c7918d728da301a41018d3287cb01a4010811300d605f435d817f07ca12dc73e43e5804203dc3168fe70c5e00dc0bf806d00be0d540e583e5096e0f9c30e8ead049b093431846c782fe0ffc200806b1dd6389479484b717e5008e01180130d7f10c47968bdf07b51ade14e809682a307640a845cb85d60e32299c3c309863c520bfc06f02fe39da0f6c1ed05e1033e0e580e3019d) (ReplayFast.packedGroup 6 0x94a906c43501da1154238520b84ee0e62904c205240f0b041285205887e0f62901c43f170943563128098a03f180c0f3853691bf237c08e8b22925f17ac2f285e921aa179c4978227203e2caa900c5e70bd219da4dec7eb044e218a443c8cb0236221a433c867023626f28ffc3730c1d3eb61a4834d03c645cc0ac4c2f8a0230bc27d46a380321a8a106c0e5041939161e884a286170c2c192434180c2039415f83408cb70e1c161865a9c83134c2554de981ee072c7d640e9809203a229fc05317c90ef602c84a2845b16742c5400f9bd239048ff4007853a003c00386750c4a18845c0822d0a7e0ef42a84deb8206041c27e4de9835e47fa518c2cd04a9278e518837313c5378e16f82929b1b115c1fc4d7f9afe06b40d48d8c9aff35fc0d78e449ad7378c6b54de19bc206ac6f44de39bd606ac6f151ff9b1206a46bd4e41835a39021f2c03f053a0f945c051fd807201d27bdcf7b02e6059c71551fb80560502343c035012d08063438200a3f300d406751f78a5e0794252848502b147d614c82bf05e147ce30c8396a3e31a1c0ff43a581a20e928f7c03500e947b606080d508e147964318cb110d5244600b91e491e323c41888910a3d707840ce51e983ca05728f3c087010a35e28f2c02d07b90c76017802d063a0eb2320c45908e118a631486409d9704247654f4d80963d328f1c04b028d47860ae815b0182477e00b837ca3bb390c13c51db826e0cc224ac11b0929476602d8248a3af45a401881230659475608c8498a37704f47b34e8f8bd63a3a46ec8dd17f52366287834091572364455474d8b3e1d3479e48dd86c646ea46cc8dd11be15f446c859f0e9247523a6c3630e99475646f857d0c2e23641c983631e7a23728e9c05b1b4547462748e488c3f0e7c023861ea39f00dc07c81a901c6064c8c68074a39b03e40e4819286b314940e78358849b04241264c2d806e30b28e5c0f10a5e458a8e4ceab066e3b828e3c18920b116ae06e85aaa19f01ac8674f3f9c5a3cfc6ab51c5831a423a8e1cea7238312dc75651bf8bbe17441a651bd9a92159c6a851bb85d20e4a8dcc59307ea15828dbc617072918fe01e863e96f7029c5bd43d58b2a0f525e4c59117911d8e0f38762970303845c04c0d8c2a303236ec0df0db946d62f791a78c2a469a62ac02f18a92fd630c8bf4a36701347b051b180b23d440a151af8bd246b626f8cdaa357012c1be51a985d216ea8d3c4d70bf50f6e02c83daa34b0c5c19651a389a6129266cc30919b1468608c8492a33f134c29b519d80aa01640de519b9da63a5c6da866b1d5546661b4860ea32f022c0488444a32b02340488500a327112c2748d20a323054c1a640e981d202b28c7c5df0ba20d2a8c6cfd30c5d462e063851ea303148429b47ed86d21fb2819c1e706fd3f161eb90329ef312042428f749e873f145e34eb580b2051a759c31b1ee936ae0e281c1024e36aa747c31318410a7e140829e9d173d0c6a08f791a613a2614b83889b5702340184d119d6634447444da3812246026c9cd931d6a36ac14d8e8e9b27364c14b829d1b45364e6c982991d1523d61b6836911e90d761b4835ca283066c8a0518985a60a3a27fc51f09fd11ce0608472a30f3a5c6da829d1da53b2e0ee81589d233b2c6d6829d1d2146161078290a30707740848156a09b0a041b0406f80de07040e2808d1f32040c8268059000646061d48030a2ff0b74149516da2da23ca142c58505093e66017802b0bfa3dd47cc80d522fb4394001517b869a29c41a451798a1a142c59f517786d20e2a8bac19909f919267158d551da63aac3248e7aa2c317c48b285e2a2a345448b049c786d2271a8b9c34d22e304342f1516f9da63a5c14b8ebca2db25cc14089c0a2d7049c0185169862a0c5c0185033879e40ca8b2c31922c919fe02a867e925f24bc4a884cd1281459e0f28184a2cb0c6c018516388b211ba819c13d2065458651b837313d12c462858b10a2bf0da430850338eaa0cbc18a803092fb40cc4be515d827a0cc27b4c47f0a1a3da28adcf21006204a42524bf39aaa2fcc6da5159825e0cc2525c3691495455e7708ed3070e39ea588c50d16214556285850d108d43a626090e8a2a728a41b989daa2a30db41b489d6a29f06642804a4b8a1a292a8a6c5ef2299041608281070bc5453618d8348a297040c0e0514986d23cf28a0c48909f944fe89f9140a28f08841dd8556a28b10cc30451438bc2128a89fc4c5098620b289ed13f098a44f28a0c84109962b1a89fc84509962b2a89ec4c3106127964f2814f103d44ee5fb81bea27303b464051378c2a10ba7e1c5351f8544d622181c4a267053c7155131a2320caa892c3c522493f0e22086088b37166c7e1512fa0362c32896c59d166d44ae2cb86b69c1b0fac29d8e0ca25315f458a51278afa2822892c3c3157d448e29e85c2a243166c88a511f88d611a406c4cbb9976129260ac5471829447683c8030a2370f2c2545107844e0c9c19181130b7e441c2545119845e08f401851178c5618da88acca70b720a5c87d5113847a0cba84ec18921392af61e283c3157944461b68a048147028c0e2510f8d8a174c882510d9f2a0e52885c5071a0d4426134834ca20f0eec2aa51058262440e26a84a4a20310ec0e050ff844e43f619185bf0aa543ee29e858aa1f3006401581468917))) (q (q (ReplayFast.packedGroup 6 0x47d607091f48683021c1a04d218892348293fc0f30c39467e30c919ea1cf185c873527d8c3214da93dc17b235547be0798c809e9b05d47a64fff81ba47ba230c4611ffd47360d491cca3cf020c8f34f9783ba3e5a901c0ed240533ae67585fd1e9e000a62ac02918a946ce03491b2a2e70c6c8b94fb98bda3ee25fac4d317e91a2600b8688a0f30c6483c4f49874e3d22566c50b15993d8602b8f60a317037c8c552798282051402c8bf8a4ef00b40ad468785321a1a93ac2771da548ce22a9232a4e7077c61d4ba3871e182216fc2df1745195616786549bcf174c6f352718c2e14a2803d00703e607e44565007a00e207a937c20f1bc549b679d926b88b2030428f526986e641ba933c4d1094949960ac91b502bd442e462889d0949306630c8c1924792ec62698bb0a1e3058448a49c184be0d1a4dfc369201926e64e0857d137242bc4df50e9a3520e62873c5ed0bf53e162f38f849fcf11ec8d04f6f8b2a2e9a2b4c53b0ad138567608db905323b526c7cd8f16ea169c5bb4d8f8b3a167c5b94d3d9a7a353a6a5ce7f1c5e059c6ac4d078b22106c1e684449867020c03080dd1b1d187622d8474800f0814032829d007e020c33a80070c4a188430e80bb022a08aa32ac4510ace19525e1d1d7158304cc7b3492b8a920a4a493c619193520ee87490e71582132c41d491589423872476c0591a9521be70a886f1add06ce48a88f9036641ac4764915836624ac48a8f630c2e2f0c268910d124d2f0e476811312463d8c25f8c32925706cc4958bc3124623b466487c8978724ac3e485ef1786249c397c6150e5d2f0e0fc850b1a0d24ae49691b5124e15f4842892a924b39ac70d81671a91241674f83571d4521c613c82e104c506ce0d9811310e2248c262847b0926248a438c92d10e224540d989230f922414492836920de249c30a91b50bf623e42f68e051255249623d90f090e306cc491847b0226185c7f38528836704f409b88710f9206cc3028529097e134429689268a530cac2ea85fa836704dc3e4813d10e206cc2ec8481124a1adc49381f3221506ce2bf8929026e1f2409e8871022624142be892b0a7606cc49384d11786128a0d9c1f30f163dbc1dd892517f206cc25f81890a52141461a526381d205f257bc3bb0f1518a602083c70c52026255ecabd15920f0457b5261839607f20b7c16f0d2d473e0b691ce914f045c08d88a6a4bf06740d181e109f531162268c449c3b01647f883de9c2b024c4378e15053a387292ec0930532344292dc3b31e89496600c802b0285495e02c88749107220c92b8119023a1f9a92bc83f022e267281cc40306b240e49174c2d81f230b2625c44b189549560e08051037d494e03082c11fc1431e14090c6a43f04dc25285e10906121490f511d86263a3c88e419f8206067a817c051205d494602880aaa2eb14548ba424b8b8a173c125524f805e0a42620c04101be06ac62081929fdf05ec9104b439fde2d0a926d169065d492e1e984a8a493256c02b8f66a48f08dc4ad52458b2a0aea132c31312b609941c948c9805a006c0a048859192046408d88849193232408b899ea487115421a8422a483142c59d4dd98a162cf20b4c1691bb148fe2e985e106953ae614083eb1d7148f630c83949adb165423842c7858e35b2516cf7b14590c862df853907a22f2419084a8a0cf419c1bf523b8b26158289dc3bb080e2dea738d13b02f939be0f3851e9cdb07c41758e6f1ce21614736523980623c8488d52378c0a111407680a8a46b45e4306523182c20514745480381ce48c23f6c7ed06da0dcc4014c8185b20c0a622c39f188910e621c8c8098b715b462d5233886211c2918c2c5204d11de1d38476a0a703cc16c9052a45f038c0b98074850b0b2c142522d80360df2915c0d507f145c663a82929e930ec42544e1783c6057a704c10b22e135c60e682c30c6133e622d8cf898530eb46144d6d810e382267cc52f0a3d09567a482548c870a5c32149e3855a19fa4f0c32b1ece015c0a149d1861e31da007c00f19f1273e7e08aae9207240c4f08373145d240e1b68369139d23de4f1836d06d2274247ac8f511ee0dcc4814a2d9cf635040b58e1293bf277c1b98a2c90df21bc14d82971ae121be6b682991c2d1f0e54988af023a26023d5c7ab0f8621cc08d886e8f87045c08c88ee8f571f2c3d5811d0f8548a608d89909a5734ac5b4522780a20522912c0590291274e0e886610c4e274c0c9520180aa4802441c7bb118e046c44147ed8fda1fba911c3c1012927361b4836d1399488607891aa938f0db44e3521fa2320cba6d5c019005e0f7a6b5c13d19d132ce2c88cb29943022c0478ca099670f448cb401d996600740458029004a005401381431b56051a27fc0cb018e024404684fe9a8b022c0478605057134f673981671c45349e0b28df49a4b34f46b54d239a4a351469182971a4d351614c829b1a894876048808d0ba614028c5c1ab03f9352e25083de9a87032c8c54d259a4a350c14e8d4a87eb0f441fa8bc8a43700b424391eb8a0247ac27d52198832144c27d4fb18b260f5c7d852178572485607580aaa42715141198bc8861b08dc15a4115861a045419250938bce17242e285e50b0209b42bb4413a126104a908c59d23fd483e3ec87f3023a1eb2191c5e70bca097c2c0420b840a082c1914253840a) (ReplayFast.packedGroup 6 0x164c7994241944e4b52118c241046200c271ace33072a09fc29b4dcf8b2638d22a1c5430a8a4b0a6b2cb4b0c3916ae51691551b9e359471f85ab1cc90f5e1eb8bbaa5df35546fe816d1cf54bb67ac8104a5d7005c05652e990be21242048834a5cf143459c52e5986a117c971c481185d4b8696d834ca5bf17a42fe84810bc54b7602584a892570b744954c558036315296dc31302b2040419652c3827e4b0a96cd2d9094a128c1e591d6a5b3120c79091d707a612aa1dec3bd09494b5e8988348a5ab05146fe52d383ce0362968c2811d794b3e833917ca57b04ac95e52c3825600c2277c47f0a1a13ba90cc5f104be46442f58ac12239464618d9190a057144c27d9219083a40aa960c1010699054e0a98030a57b44644ad529b8206050a6f4c1631bd132de65b889a9f970dcc7e5527da3d238aa566c50d159943868708536a3e7029c0e04c19861e0dcc7af4a4185fa47ca4f9caf113e629041b98bfb15dd289e6498c1924f927660df8f970301271e4e389d9138e0dcc5134c7598ea0a428e4c4d32391016e09b805a9c33492c0184a73818629ca17fc2f905fe036202ac055055d35ce6b98e190536387a1eec31d07b94a5e898834ca5073b2c0df4e7184ea39c2939c5dd0bc24a5a931ce43038949360ef91ed08820702820c1df037d127e892904080130c0400440138026127a91cc01325851e4e0098792a447004c95e44898026122290fc0132535475e0099282a3a7004c9394bc380262f0a60cc01318314726009921ea367004c9264c158026305288ec01322393fe60098ff89853004c614516b8026474a829c01320a545a60099238a2c3004c8b04bbb80262eea004c0130011459600991d69b47004c6d1515b8026456a8a3c01322d13f160098fc4a23f004c88f51318026459288cc013223143d600990f498ab004c62a4c3b802630ea5fac01317e92e260098b889167004c459427f802609fa1a9c01306a5036600980d88063004c0184f2180263c82892c11d02321f72411c3c51045433e140858aa19b004c8298e32a03b427482c4f298bd63c92704c595014e0ae2245c02b09151dee2f285808edf03ac18146cd95964494572406d802644c2034c3cb09450086009813922d5007e704815880270084036877b002640741988f2924e2134425f81131ed61dba009c0131e521dec00f80692199004e0108f290ef6134400f80130d9941d61b190e08b3715042cd501d80da1dec035c6171f1101a6034806b14593e3e15781c49edb09cc4ad4f61873a0f1a71ac2430575242e485832c9c6718641cc4bb3827a2eca39dc50b1df9007e26b90ce8027058400f8013028e1cea5ffc4e503252ece5d985e1095127e609e84aa92034b0471a489b814e49123bcc1131ed51dd68e48e2a8ee304f43aec4a90bc20cb2036c06d0ef51cee035806902fa3a2c866406d8eba1cec035806d00420d1c1b180690afe15f43b88775182208847b682788eef14ec1e185508e771cec3ae80210ef237b42ce8776812b4b04719405b8bd22ffc1988f610bc2176c2ea831700b644648d98f8e80b71bb45ff85e12236498c52284d500b62c0c4aa88e120ea025202dcbff0bc2446c3769263148a13547b3805b120227e444d922313e5016e02d8a4509aa0cc45ff85e12236134c1109147203a49a457e5147948a1354269805b24d22b727b0c1371ece1bfa522c13717fe242e2f084a4914309a480a474185ba4a1a38bc0d70705016e5ff85e1026e12a409b86ed026e0cc402d8f670e2e2ffc18b8f61228e228401880210e81228609b83bb17fe178488d83cf148a498c485809511411d063a08030a28f04dc8a38330a4c704dc7b381bf038a2fdc9314f61862a2ffa24fc5e9020a127c7b052cd8a1a2332965c3bf1321268e285850d134536463018398852f0a5c6c852c989862a4a6c1c0830112360a963d0f7188936de73e8db70356396a962c0c706fd4b0e79084a8946b0dcc51a52c1a58212dc2578f08a5833c2c2588f0ea047019c2289022a57f388c1c38e20a57b17f42f184898912121c01852bb944a2ae41b28a76a573167478852b790da29dc9478ab8a56b2d8c2608b36a5670fac69252b18c6a1a3c152518da39a46349504d279a4e353a957cfd916bd4ab60b28c32a55708547cd83488f27023c3c952a983be2ad27f0c0e500c20b142288fe095eb2aec57a83c315fd4a9e06080d508e94a9644287bf023a1fa2951c04b04ea2292066cab5021e033490d9168a54300dc071816d00e50afe04382bf204d4a7e0798474a53b2b7426488309b3f021c0418d9ea5371784241848522322eca718c4ad095e38c2872c1e108be3ddc01690e4a013029c2ca9008a53301f413c5297a4b615da94ace450bba2f22949c18d20c5323664687029bcf00940a0488b805a006c0a44887a47e0b846f3467b80b619ea05cc0b906d20dcc44547c18f82221c08c811713411f0642287c1023a1faa679c30919e54a4655a8f5b03394a3e0f89176a00f0f0c73048db81ee1d12166c26d212e0aca164c2cd05923a7a42bd007154a236c0f88856a51b216441081f70f7d4a2e0d49176a51307dc8bb52878baa17342ed85e122e14a160858e16821f043c0d144b988fe143425c5283824a04d4018518b8392462a940c4c32089473e0e491cea07300ec81c4cf983ce33e290dc41b2435)) (q (ReplayFast.packedGroup 6 0x32f490888088b3715f42d6857f103e425c2cd8ac70afe11ec45c8cbd2342224a45cc14f0b3a38ba2cdc57d103e425c45c89ef029e166a563ccbd1829166e2cd89fe9173201c2be8a7d107e431c3e546e38dc620bc45c8d6915911b8e40f8ac7212e2b4456c8899029e15f42d686e311c92b6640f8ac71ad22b462bf8cbd10c12b1e42190971402053c2be89ef8b5a3f5471746e18dc220ec26d8ad08dc31b8443688eb1ad22cda370c83b09b6185c2fd85290baa17b419685ad0dc22ba477f48bb91762b2c7f3883085db27bc91e8363158e0bb45fd8af085db48f43cf923d1c662b1c4758b3705da11ec2618fec958f38cc30c91b509ae14a4138930493df27bc56384d921962b466b2859d1dfd2b1e5788b6325022cda51ec40308023bbc28d8ef693df185c3bc8f8912b527862868dd891cf28fc4f88fcb15a11de68db87170c2e1d9e94f83988e2f035c807470f83ce1c5c737467383e626e2249cd8f224907ce3b381f300b6124c3398aef09862cd2339c4bf00b6185c7b19271193e4c143398ac709822b62339c4c3098e2c7a249c7790ce6239c59a847b092638cc91e92d504ee4b9a249c46d0b22124424983bb02261c3a3bcc67311d22cd426c8e33247a1de4176c33126060bb400748e78ce62db459a8bf115dd19ce33984d5148919ce473867291db35541ff8ef28ce73d742ea832d026649c430b81611ee6300c139826904ea08bc0548ed3072e3aac6aa8db50ce60a2c75e48e789ae239c56c8ac71ed6044c7b38a3d24d227ba473c57f0c2e15f41cc82e90b762dc45b58777166507ce3b381f3202e12fc30b85fb227e21a62e789d283e71d9c43481f291a70164476802d028507ce3d288d319ba07cc4f089270aba3f1460e8597094a128c1e592bd11cd15762ae855b154b450c19549e191d221ac7f38b3491cf21ac5119097226507ce474886b16c207cc73d48d38f4a137c47388d312b63d9c9248275093a04ac10189e1124e15742c048e7944621ac60c8a7491a72d84474852d10d521a645b88e711a62d7c2968868951f17bc189895b0c2e09941bc826925c1090e797824321b60cc253ec2fd0dda08dc37888a493cb0f0c24885bd0aa1234e30b88d324e233742fd85d50bda0cb42d68eff13a61b847db49d38c2e17ec2ea832d0ba649c47b184a30256326c2af86ff061a08bc98683cb0b2d1b8602b8143005a0fdc779857f04ea0f7c37048d389a222dc59993191ed522de30b90e8915b11ec4568fe709220f0c41648ad916e347c469481f92b63d9c18985ef13a604048844767956e22b453e881f0ece131c55247678ece130c8e48a8e903f132c40f48ad9a16185445684d70bf617b47c69124915b22b4685857f103e29f455689e5151e0f0c8ea49e58c2a134421789e5260e38aa685d04515492ec60988bb0982b21842cd885c97c728ec8258a6897af30548b04bc9833600c24edcddf25160c420c6c9db111e27244fd818d06b904d665983f51792049409a8bba8e1f08fc5f18bd687ab0f5438782431e5e0cac0998d0aa36715442de8496a1af0fd41e89213048a48e215cc08f01160ae21eac2430b2a0cbc1ea85df21ad0f56121870f065e46cc2ef83d4a6032ad498048c7918e0fac4584d0b879a451a5d8c1c501422f645d884d31a154c8e97c832ca6431e447e7c1b50e01229e7e788a710294c7e0ad8e8aa63b04ec0948bbaa63746a444d531990d20464473531796d638145b252a59666381459651dda5da050a442d2a5110a210a892c5ad1dfd127e892849f10f908d611f823489db0ad415d84ed23b9150e5e48cb30a860fd298aca1b142e166c50c530b87ee0ec425152f98bc24c2a61bc4d3144d1a1e06e8686846b30dc6b58234a50b185c5cc4d83810a360a929c33f2509446e241911aa23b039492949e18bd644724e9c31313c103ee07d89d28403038c100525d85d24972616c171185935c60738d708c3f022430f46e18dc2355202dd2f900b546961398e32a1b70164452509785ee46940ad4fc585fa1bb411b86f1061a229261bcd6b1f89027e2ca809f186d1bc6028804b059a09e2186c2fd0dda04fc378909721b60c32989c2bb25cb495c15c52879c12226c92bc2f905251bc6601823704f2390c1be86f101864a1a210d2e3084203540a592e490670f0c1e08832a43f116c2385113a43e446c0104a4387860f0452148758bd6495c8898874848f091c50052c581924b1296dc25f06920d340f192da897b182c25e5311825601b278dcf1b00614c3e11e805906614c36961911906614c2e18a92c32496451a984c2eb210d23762ce88dd0b710ab68a382ac983b17842428bb3890601b2156d165005601b2123cb33127e344c5294235827a2ecc25482470469014e02982ad18394c1e0ad82f7090a1292982d23d25cf3f240f1818482d7388c0b58d4ea31b142c9734b2789d24632527ca4f13fa2c9c49d8e0f151549062869240a6074aa40ef930182960cb2010ca29047a08bc0104a2986560cc409c9146804300848a3832c922f245c5148d13151d08d611a8f20a5ff4b8c5ef52fd847e456297dc3cf062a4b0a97cc23f23b528be0f0851e9237246c5568d13145d41360c4904c94d7344c53552f7879e456a97ac0c50605014e029805703894bce069801e8463121411852f1891213ea96ac23f12b5399617e8e329c7f) (q (ReplayFast.packedGroup 6 0x3cf4576470f9a4e388a2e3c5c712a51bfe5088a6116aa340c4a645c7943629ac5b544e791c22d1c536929314390f3e64a8a22855f15cc13c427195b2288a132c0c10705094657790b115e104e643083c3108501ee25091b080b7250426787d680a7014c02d806b84ee29f202dc05300f6016c5138e3304e245748ac84de80b7016c035805300f63d9c198832d04e20c5c1c881c51c2e0604721406b80a601ec097813906fa030c0608301072209d44ad838280a701ec03583cf0c2e094402982af09b638cc91e84e71ece0992273c07b00d60f3c029861704a20abc26d8139234a48f4719895b0656176c35b85c709d60702157cd6b12b21dc2029c07b09ce0abc719833100a60712157c4e71c663db403d8139079e139c8d2923d1c660cac2ed86b7055e171c0e044e780f60f3c30b825100d6136c30b813d065a176c64d8771261e3e3c53e43cf80d601ec02d86191c6648f412884df027a46ec132c5c7037d016e26c805b09c101ae132806b24e10e3e6b5813d11f109961e7807b144e09941c7855f079a3424514438f84ca01ec2738581071e425c37f88bb09ce27cc516886b10c632f4422456f82b628b22aec28f043d0f3e03d8a27079e11b42c8823f1e550f3e03d83cf09cf04bc0c343cf879e160403d838f0dfe00842a3909713f2186486584e704d2342c3ba8a03143a2fc44f944e78c3211b4302832b0bc211e422283b9013a3cc223cd2a708da00b420d920d1ff90f3e03d8a2700f609944fc8251227a139c64d8f290b020e3c23c80210b02151c3b389ef08ae116c2e985e111420caa132c07b144e11b2128c12f158d07ce75b825105823b6203dc26500b607cc43480bd06021c3c60e8a7d09c21294095807b005e0c54036407b84ca016c0f9886901820c0405e839100f6030c370838304ca016c0f9886906020e6405e8c1d0e1e29f427084a3079e12942ff85eb062631542c0430d8aae218a176c56f04f107ce132830d03e60bb44ad832b066211e42ed8315027e249c370855d07964bec2cb455d85da07cc132832b0bb6249c2f084a309a212fc186895b0eaa18644e983950b060d8c8f58aa513e6157456cc8e914ea4a4c5a749d590da275479f4aa5944a2fec511438f84be2b62176d1a503e709940f9832b062a0cc409f830d12b611e437082910bb6016c84b82ed09420ea497d83cb24e24b8c2cb80b110b6326c5528d93071e09b43ba8a2d10012a964a5891312a2471443b42ed83e60bb4552826493df11b43b3843308ae0ee20f9c9ef03e63762737cd8d08660ee256ed0032436165a3e4c7c9105927be132805b05da439c42d826915b2425c4f7883115ba3dec80c49ef84ca016c17690e713de216e42d929c861b099402d830c85db099402d84e103e709941c282ed03e52ba65748fb68dc3451c37049ef870a27bc0f94e1fa2f23bf26ecc23f0b0120ae417882b0b3e20148ff87f09b9f01641ef4ac7958e0e526b9c0dd01c636226b2ce871b2a0a6c74f4ad19d9e3b341ff8d4c915b3b8c71683371d59210689f8841115a217a339c59315a109961c2831f04ca19ca64ac8e914ea32545a74d1f805a006c0a14d0b8e2e4a9c7be847499bb16441e68f2a993f34cc88f859696bf17c41a44b1f88ae4a7a56cc3130be20d241bc83130be24b82568c331026617ac1ea8dcf056a02ac061917091cf239c56d4ac7865a494c0be4a8f806e00d46b347c98f9220ba0ffc0e303fd21c6438839294fb185c1cc4a3d88b214da4f7c26505da15724eac50d16a121a6629837d027e0cc2387c6191ee5157643486192416016c18688690bd6080c2ae8d8d0b521ac42b884831d1e3d241d989d50e1e425c19490b110da257c512814f1ae5157630c82031936274c2ae8d551de6165c1ff843d1dd5274e30c89d30a5e0e641ca82730eaa0cac4ad85e10bbe0c5495486ff261a30d41dc84332121275630c808b183a12a409f8f730151274e250855b1ece165c23c8959894223e61e5932290d3016c434885b898e132c42d48bb983a128c25283cb025622de97c806c90d3016c27084930ac6016c4348ef3116e3554721827504de09dc6da8e971d563b4c45cc205000e481a45bc3ff1dd611b468483cb183a4be498884a490d3016c1868cdd0b0615b42b88ef91dfe161475e870f811e17ac60e8c7485db016c30b82ed097e21a42fd42ed916e0bb445b857d0b5a016c54788b91a5e425c71791b70e1e1c5c78083f9096e3bda45ccadb13e249a451f48b780b6134466e89d285db22dc176459b8a163bd2176d1b700b60c342be8a8f1f364c0c02d90970e1e1c5c61a83f90b360bb442c880f1f96213a371c5df077115262ef85470a921b86961832c85db166c0a78e1f1c4e0fac176459b93aa288475c88fe85db404c4ac426585da1b8430c8265097e44f42179271212e17ec2ea85ed065a16b402b8143005a0fdc13a859b15d238bc2588ef68b37166c51e8d588b37130c7ea42658b3622ec37186e10b36137c30c84930af622e418985f104ca0de412f92e09173425c71588b911f2053c50148b99172211247cc14f197a2872476c8ed1dd51b8e2cd84df166e21b447581191bfa49647e2895f14ee0a44968459b8afa166c371881f212e16b46978e2f1a5e15fc53e87c9029e23e488a89ea8f9320ac3e491211051166e2cd86e2917322e465e87f89173) (ReplayFast.packedGroup 6 0x6b21e7c9f9243600948b243659822313c5b9432980a60d9411f89f3021e08f41178221003a45442368329065a048c4fc89d3079d0ca68a88305062e0ca4066440b877e0f0c58143a587820f0c57c436586560c54182801d066204cc091810f00a60dec8a88365052211b44fc857b19ba0f3c6c785ad22ca3b2438f82810eb50d96029915113e60334236832993f20f3c65e84e6861b344c5b641ad94da31dc4aa40cd819a2502087c05306f6007409b91db065a08bc2f0831722064544646930d22360c3481d810f22f2145c72e8e031b8206b480688d6861b446c8f5841d1e2d05ae0b58ee0834718442a9853b2481055e3638ee0803b209c00e40b184ea0caa036c7ff1e7a1fea00ec15700a60dec0368015004a031c06581a3003a050c05884d10c2a4602058c06d017a032c0588d6d194102c60368053017a0324048808f06061e9482e86e90ed61c7c3818e6d0f5101b6036815701620cb42ea830d0c2a17ea058c06d0162014c1bd83290afe15ec2d691511b1e44f478843298162347c029806d02ae373c18686150afa0fdc87087ed138e132c476430d80a602c4036837b04c744f42a442439e1a3b1c2c28f10819b2cd463b8a5480db02c403686ed1806176c2f08243097e014c1bd815709be18542be82f71e5214a429791ed260213f41b28d3d0a3a4ba442e406d80a612fc058837b02ae17ac0368331065a0884117823f047a176c18b8031061a18540ad857d1d161fb42948263065203341dd86b70aae110c64487b88653056c74587ed0c2a177c2ed85e1097e0dec1318e6f0d6d098e81d82630b2e2faa131c10f093a32244f287b480db02c4186857f11a60c342be82f70afe014c1bd806d138e34f43e4406d8bd6055c18686150a8615f417b857f097e02c4029837b0a5e3634235806d074634f4304843304c6486c6178deb0749098e420851d182901b62bf925905220bdc02984bf0fda240c79f85f704c6005c00d8051047a01b420589e50bc21ec4194930109f90ca6525915284c717ac452814301520ca40838f5904c6178a2a1c30d02ae15f417b857f00a602c41bd85eb0a52165c1b283a31a6514a61bd87ee8a3b2794403883909de1ed224ec7b9101213bc424436592060d9447b43a58bc201b21b2c53b0aa2308c1e18a4313ea0d94541430d89be02c60ab80b1046e0c341d284178c2a14a21d2c0b1061a1bb460185e109464c1c5168a2907764792186c0b102ae014c26886ed05ee0dec8a88d3d027f1f3c43540b1861a242c0ab830d02561274251813f082e14741d28053260e28b405882632256163a28ed2fb175512762f08bb2882f0f2c45b430d82ae014c268841706620cb43ae8221047e0c5c1dd815b06f64544387830c882f055c250849d027e04ac20b823f0a8615ec5dd832b228e13b429791ed260230d2276cd8d1405105e0ab82f70256134420b91190a5e14d456e82712162275220bc15709a2128424e813f0bd60cac2ed91470b02105c90d85971a65105e19585db0bd6177c17b852f1a6627542cb8433077246a4157440b86f634f447a8d2310de059c6c083f387fe39da0abc05302ae02f496288690346007464880cb018e14741f98d3d1e7e1ce4643874a87e71b2436d86cb1f961b5a0d1cc910116023474587ed19121b020abc05302ae300c11b86ed0baa0c540d188a500a20fcc2fa85fb0de2181497243f389b6068e0ab8c03062a1bb496181a30bc221421d2d07325c5068e0ab86ed18060c5496184a11806176c11b85e10baa20ac2ef846d082e165443184ec82af068c1f9840b06620cb413a823d062e1784029837b04e609a42b7815710761efa0abd1831862055c27e80c101520e92205d2a3081517d6363837b0a934544770440b80a60dec17b8a2d0fda102c2be85ad10763a0478888570b3a4a32205c7d7102220044e8886a87e7068c26d43a586f61fb43e38c890f7a1ebc68987ac84c70dec1d183a508160fcc0d580b88347098c13a8263045e08f437081a3045e08f479088508347098c117823d0dc200b479080530eaa152488d8e8b0162068c5ee8da323d51526131823f045e08f43708f210bd612842a485cf0ba21fc42c085f50c1239bc2cb47f18bda13822a4c4a104c60ca4029823f045e08f43aa87f10dc23c84110837b0bd6152453583a31a7a0ecc1da92e3254e29bc8aa8d611e0e0ffc7854a6b92061f3660888f68a9317ac2a487cc8eab49dc370426386561d542f08315261a098c4284a298bc24bec251485189460f2c236426384c6209e078886884c70cac18a875504c64c323f8c37b138e34f440987f12092209a131c3310656128418a885104f2218c850826290c70cac2ef85db0bc2014c2f582af0afa0ee430d914508d921462f084a10bbe105a41bc0d725e9105e2368b1f082e4a7a415c5eb10d2390c07780c310891fbe4e38d3d10551a26344815a8f7f455c3ba87ee8f63034c060830283471fb41bd81a30f8e32243d88f1f0f7d163e43588511022218c41b858f0fad280e84883b893f3486c27f803093df329c2ab8dd718220f1459649d3994e139a4acc1d91cb5254e0b48800929b145c70f49278b5a09cc0c548bb8a2e22ea47cd0c509f922ee4f08efc8f9f42c443647cd8406178a20bc41707711f1e3e287c70f9e3f2c3e6486998a60df40258330908b45c4159476795ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb40e282210bc2176c72192670d6e09a42cb826b0876110c1d583f90e9e03547ba870f00da39440d288ad09d22124608884a826710f473740cd803a02c40ab816b00a60dec2bf8113027a04cc016815b180615fc91083a30d6e165c29181a7088203320b5c0b102ae00842ed86b702d610f42ef85e11cdd05ae0ab801d0bbe178409e857f00420f642764157804206b2099c1231206271c1e18270819b353c7398e2323f236b2010c01d00420cb409e8c03065615ec602868900a60dec2be827504d244f426f877506f645440b588008043178400e80530af615f40ab81330042005405e80c9019635ac8ca83df08e240242d880cc82af04bc7389158826715f418b805306f600740ad8133074e15cc2b68771227a137c3ba837b22a2288c95c8a2482670c5c0ad801b005215f42bd85df0baa014c1bd801d02661bb4198827504d222845a590bf222644f426f877512a504ce00e857d00a604f41bd84df04c502c600e80b105590336047837b0f4a1c7c3ad87a922a2306a058c46d003a00bc115813300a603341e68157016211b400e80cd02660e3c1dd824300a60dec7728ae9056a155c4f282210749033600e846d005e02c4115813300a608d42bf80cd02af171c2db859d155a4c5c50c40cd8486014c1bd8edb019a0ec400e82f9016204cc3b8824300a60dec3a784fb02ae0f0c123415782ae0ad67ea8fda819b014c1bd801d0ee2090c099802d056a0eac1958c0504ea09a40ad84db1076033215ac4790039090e099805322a215fc12183bb0569090e029801d22a2271c2bf890302661dc41948122845708dc943413388da15ec00e805301620dec2be89f322a204cc17c83a716f61dc486584d9249e08ac1218f0507862cd2099c053003a11b42be91510c360dec09983a9000610f464d41338afa151c00d8029005e1dc41ea83b9091204ca1eac57d083604ca138c1230fda131413843ab8bc21b8a11ac05306f645442c08d8f046a4bf427186c71e210e968ac883a8163007405882ad99260082058c0b1055a11942be83f8855b007405883a70ee20ec417c805306f645441568132861b15b42c042f981220ebc010422b94da28741868954816308ac05841579622184a058c05306f602c4001846d0c36326c1f4915102ae110c00e80b1192600840e0802d07560ab47ba4157803a055c602812f0bc2177c67483b90041055e00e877109ba055a058c46d003a0244010841b005a16b41f482f90afa014c1bd91510c3602c464d42f99eea4402058c5db01620e8a156c4fb0a02119c51742719f26048a115c57d0b5906362ab83ce819b1dd40b5806c803b0074066822b0a8608dc1ea8593031a300c18a85d50bb6178492b8672845700740668237045609c4156809f05f2300c18a8237074a09dc16d90ab05250e969538fc886530f0c15a42f9819a300c11582ad0bb617e479442b592061e2c47b42ad803a033411b822b08da09c626b841684d7240c09189c70eee23da115c01d019a08dc8ed8c030bb608ac79485431a8a0ab490d805309ce4544376811306f627cc13582711dca1524896426ba2a233f2115c0cd003a08dc8ed805306f60f644f99151021e160460183150baa176c2f086ed046e150c0b085eb063e158c135822b1d3509ae15a826b205e2112135c0c301ae35b2115c29505f248541498dbb1d8600fc103822b0cda18847eb862f0dca2464758826b1ab50ad681782ba831b485c15a413389b2432c28b91791e1d043e1d2840b1655033600e80530a860634066857f047e33748a8832b055a0c143d2875b18ee1c7a066c01d021e04cc02980cd035a135c20b82210652293c24e8adf15c228ec49490c715c5127648185ad06f64c5448d931717c6383c261869d1e210ca63e68ca70aae154c3b383c30a762cb20d6c053065103362be8053003a043c8a881ad026645444f980cd0442329c5f88b34819b0cc41958113060a1524066418d80a606342bf9151034715ec6c7860e831b0074087818d0346014c48186110a0a303223ec6150a6d0f3e5368b6f155e45245b441a380a6063448181ac831b0074087813300a606340d18329082e08844f743299b1e454430741a3803a043c09980530afa45444f983a5204a0cc41958113060a46cc066418d803a043c09984bf09ae27cc1d28cb1093904ce2698a448247454c1b4836d1391043e02983290afe15f40c689030a52043c194857f031a171c0298903003a150c23681330afa16b41bd8123045e46141e786ff149e133478885270a122d0a091c37b0bd60cc41958113024617842ed85d5062a27e463a86ff0b6e293c23e8b42831b0ca400e854300a611b42be85ad06f606344e38ae90346088428e41a399ea17ac198832b03663a7409185e10baa0c544fc8c7511ce429c764418d803a150c0878053065211b42be818d044208bc0d1418d86620cac0898123060a0c544fc818d0a930f0c8d94543847a31ca294cadf18f62b82099c3290afe14a42e38053003a11b42be85ad097e0dec099822f047a46141e786ff231a149a294c01d0652014c236857d02660884117823d03470f3c0d14247959a2ba478941a3982223dc0d141338652014c00e810f08da15f425f83310656044c0918133060a0c544fc8f6b031b091c0c6891721ba4a9228ecca70ecd12768978b34835b29b450e8b6d061e) (ReplayFast.packedGroup 6 0x3d8c26d82711f7e145c1c28a7d060209dc39c8113210605040198335064a268a19ac1d11aae39f46db8f3f06691d2e1be86bb25b91ce628b8e8b22aa355c73e8e5b0d0237fa397c26d14f915be240856e856f2f1c84582b68e4b273c806470f8b264c4a2a2c5930a8a08cc2b045dd8bba3ec47904529910e14a2381c50b20ad0d961e883648dff04c41e88e408de31d3c22e83f7076213ea376c5ef0e5d0fce91e857f0dd906b651381ad07e6137a376cd8f1f51104e01d8334846301a494a82311c890f5e1eb841284cf099c41446e9856a183a2a9c5f10aa51b964f287b28dc732c489d85888dc3279440a40b1816211b2336cbeb0cda165a36dc65703891b5e32b928287e73d8c2f283f28d2321dc08b87d687e71a441f946cb9ec6134425f857d003a3dac3658e07127e248c706893c8d9b43644c646cb9372267c4ce912111dd1a2600f8f5902b115be21d856e84e31a2413846c99192446a363c3b508491b062648f708d3b453486443f38c3238cc7b9861305fa002423483f28d2317f430c8e330c260bf417d8c9e8d1317748df8ecb11f119ce88d924b1e8106b630c8e330c260bf417d911f035919b62408613177a04a447c83cb179118862688f628c270de41ca41ad8c3238cc91e8f7305f60de40d683f28bc317bc2f283d58bba17847d6423d9d960f542b7412997ba12045de8129047a00c22fac06922b60f4c09d84aa8aab0c6c08085548b8f005c1de85e122f516f62668f528b63160c35884448b57089c1758974898b16d464043c58a9a2bd41e284c48b1f13547b145579962155c3c589b9044e255a2b7c48111f1155612f904280af015c1244553a08604048bd434b9fa226e2130c8851e7a220a0a9c5f122620d241a5826102a5029605292388813176c2e68f248143028420442f184c245ea12ac25505e1154600a802907be465a0aac15502f915262fe85e90902486c83c91d71c31150e65389b88a530dfc91f451d80560c6412d917a89cf029c5ec84e7038113b606f889083ab3ef41ca41d183a2256470841d183a2075471644e782063ad21f4c3e920a5138e2e78bb4814704b405144dda03a0c420d6c48103590fce60b83f31ee913161e08ac4893b20d441e83bf1051055e4198156892f4b2c4c3448981e211c223cc4a5077a128c488814080d3120c034443b81a24a42210c01d0d21107664990cc859b09a41664397839231020d6cc93205606b2132c0c304ca0e5a20dc59d1609105e6d192f080ff11ec03f421981ae0862209c5dd263a12a2205c4a5077a4012138c48104e24b7a204c13b03890fce9758724834b17c410a828f05c6069463a43d583ca30d21d5cfb125ed0e9617e818a86cb48ec98e91b881df03bc15d432b8c3214dc1c881e70a4109c655a88f884d7104c48c4263938e0fac47b4235965e0fac564422f87d624820c6c61917d504ae264852c824f130c7b5401d824e014c2f5812b003a0c4c2f8825f20862d7c0aa92c520ce0dfc90c80d705ca49ca095c127003a0c4c2f892da824f098c095801d062617bc71b8f6712b6049c138412b803a0f5411a826b031a098c2f78ac10626491c2bf812b00a617ac4ad834d069208bc0bb92c5124e2f0c43a842f076a48da135c01d07aa08d440f8262846b098c2f7823484cf1ee4959885c84c7007496a8580847b122420d84fb229e29ba115c26706560df209bc0bd06f904ae09b812b00a6007418992d51c6e3d9c4ad8113024e08841d585ef04e10636134895a826f04ac8dd801c8257007409585ef0afe08ac2fe83130bd60f541d2826b045e08f48ee91b509fe12241319222825704ac00e813725aa014c1358221031908fe1f58568826f04dc1ea412b825644f426f823f07b20f3c1ea81131a3e0fdc78a8499062f2cc41f58aca825708ac029801d07aa04ac135826909020c5c069814b219241d427e423fa5aa0072115c23f003a08ac2bf85ef0626207c8da826b044209a44f78349231a3e1a11fc01d045617bc1ea8235862604ac09b917b04d209aa115c26b047e08841b2823504560f04584904b161908ae11583f2879f043c366436586ca08d21d5c3ab079d06360c68d2b18220f3a1f9d0a315a50f567b3801c87570eac2aa85bd0a76125c59840cd819a2db21d5cc111a550e9621083b525c50e3e6bf8de11acd0cc64ae8cb112a90cae35383488653145c2d5431785f243241a381e516fa30d217ccff5206613f2173c0f104f10ab694c80d884e309a48bd426b92b60072131d02d185d091e2cf909a848727344ef4237a2222a5211acb6d16062da42048b4684572bbc2d38aea835b45d406c41a581ae49ca0b5c86b0b3a21b20abc825104620a209ec4cb1de504ce8b38fc8825f190429b40cd94da0a044aa40b1a0221112036c15f02f900866a083f31ce9007600e82ad004202c400e85eb02ae15fc30a806d090e2fac0b580cd0dda0cb42cb841b226a0eaa066c02102ae15fc058806d003a04bc09e848702d645d42fe802f019a300c11b822b0baa0f64415813282d70be43a784fa826700a41d5841d05fe09e490682cc819b014c0108157016217ac30a806d17d600742439175005e0dec148857f0b2e00a42d680cd065609cc13482e7223d03362ef813280db055c058801d00da04bc26b89d880db02c40ab857f005a014c1bd8021003a056c06686ed0662)) (q (ReplayFast.packedGroup 6 0x15fc57182c713e20db453f805313160be46e9892c85f30b1c4f8836d05f10b1e1638a3e85f30d8c9428a7e858f091456d8fbb14fe0afe30b910c848b09143768ac8848b00744c591b5199220ba09bc015026d08ce12282330061054607b81508563019c0448449204d0a2e1608e3884cf06b40e2425d9aa6355c2748d3e84ab083c00e824884a724540e241318262390211ec53f05623cda0d9c0e1057d05c60b88918834b38c4480418f86f6000c20383a304c6161a09dc0c311f904a61fc83f7018a48b2052c06100ce3542021c45308a23bd2003c2c1000d00860108261066604a402185630be215f428e885b1d56253466d8209014a155493c81a7027638740a38c4721d63bac0198e971b6a0f3c214818f23c635520c7c25301ba435433a413b877a063c83f40a58afa216c4a68dfd17be1f04931857d10b625342f8851d1bfa355401b857d17be1f040d38cdb1d560ccc236861b08523c940528f351b6a037404c81a50c760d3c75e40a59d2e4bbc12a40438252008413080430b0204a401082610bde147409d8145014a390c0d6d14b23c5029605285ef0a3a04ec41d8ef31c3a3bac1ce8eab066623b432a9124827717bc2e3813b0bea11b20c7c23d082e3d941a3413b9192050489892c0808704ec42d894d00861bc4779413b8bde17842fd8605094a20ec6fe813b1c8609dc13a81c5230e0aec3d5413b894a20ec6fe813b035a4a0c0c783471da60b5c17c41ad907637f42099124825313842be802109c2098409481b324c6012c0d641b3825213842f7802104c206cc7a6804b11924a5a0d9c4e109b61784254804f035b0df406086a70d3904a6130802109c2136c094825d036606b212ec5ef0a3a17842f284a925060d1c8df834d208245cc0df8f6521163acc5db916b04f104a6130802109c204a40d684db09c206ce2fc8f6f08d906b62f7851d00ae09e43d8908b0d3904a601084e10bc217bc28e85e509b611b4364924b025102961fc80d701aa0dfc34e404397be37f418b86cd07d6219a010c021008611b202ec16d1cf9010e12f85810bde179412d826d04d2226c0218145248a014479082670281010e1368269113609bc14a825f00ba136c41d8e7b1bfa4bbc74b8d551da6220c442804301ca01cc9588f3c80bb09a4137825b035a029402e41ad84be09b4134889b0d9216042f785e504b60f4c790812984ce00c2010c25f0b020984137826d04d2008426d883b1d2e3b4c0948d8d031e387447681b3042a45ba0c7d2831c5606b40e58e7a825305149778dfd1cf64a3437b87ab0b560bac3704021804209842f4825f254e063c294405f88b616ca010c46d04ba096c12f85810bde09b413785e904c2017c5de8267006245a41e58129022617bc2f4828b0bc60c1419e8335079616b46c6874315a20084192851712fa268c1c38ee285174a9c32b837f231d099e18d8f5a80bf097412d828d04be16042f785e90d92152c2f1830522620ef492585f902262e9c2d685e9254e29bc219856f064a26e44d1805e84c30434133857f04c2137c89e8a27028a1f046fe42678afe138442d857b0925098608682610af60fca130c57f09c208c4236405d80ba48e2003c0071c7104ee28b813b1df909564de87d68413174c1ea41ad9c56355419981691bfa1b6407b8c84827745544d1811b1621043608682771c6604ea086c20904aa17c409d825f06f20ddc719810d237e41741448576821b08241bc8377035a056432b810d04c2129482e913d1dfe4bbc0b5426184120de409d861918120ddc0d684df0bd2327a12ac1ad0b01082691e813a83a73a9c2278eac831f0d14344413b835a0e14270885b031e069c0e983790b02158c2f8825f0a3a082472186db20860c6c0e291e302760df418082752335082673d82551d56355410480e305fa42ec0048ebd088e0b1a12ac1cb039238ac7658e5884130ccc36b8648831f06b442d84e1070a0ccc0c78e431b6a09841bb8e7b01be16042b185f104be14747558209052a0bf476982c104a908261c28333051a3af4104903f0d1647d493a400d85820032130c85b09c2074e0e98580831f06b442d84e10b02336c19985f104be14740e98379031e3af4145892b05fa007c324418f83a60de412f8eab1aaa0ccc0c78fd70c5a39ec9508dfd0aaa195c0a5814124f2014419441d384be3aac2f8851d0ac60e141998ee113820e445188ecb05fa42ec33c8e5903a63af20d6c617181217bc2f2857d236e0de428e917f0b5a07440d686ed028a0e141308e4304ee09d413785e10876099c6f98df11bba37bc6b38de5035619aa133c7ab08263852130c1d1035a17bc2f2857d236e0de434483630dda05147b184bf0a3a1cbc2f0843b1d161f24133866d07f20fdc062801b0152003c13087b884cf05148ec83d90a3609e45d1844304ce003c37287b48cdb15f42d686ed1ec612fc3a182b508263daa130c6ed0afa0982209c8850b3e220a138c885215e220a130c2610d9507462f7857d0c2e3d8c2f284db236e0ddc1bc872f0bc209c45d38f7301b21a2460481d0866b145c2d68ae9159a3c020e8c5ef069a0c6c2be85ad1ec6136c30b8f730e96069c28e85e5070a19b42cb8517185619cc0e88915066a455492089e10b3e352a19acd571dda39f479f841284e3185c604872f0bde46dc1bc85e50afa1a241a6831b060a) (ReplayFast.packedGroup 6 0x1d4566862d09ca18ac20784290d5d06560ca883b02ea12bc70d428d851a3a9c1898eab067e0d462568eac867f004c79d431388da10f40ca84d918fa31fc80542df82f61aea14ccae90b5a3aba146c19500b219dc1d3857b07ed095625786b31d5907b6753839f01750656236819503da3a9c03485a883db065475581ed095a0ed4756420f82ea02da0f6c1951d56078e2588e1a832b10a42508ea51fde352424680131cd606540d9cf310e790656071803b003e01d431786231ec20f1c753839b0b51007e00f8e6a81b70074130815c80ef0404194401f82c2004c00f8d4900ee386c0b191ab1be101de0b08ecb003e35240b0801300ee036a084c01301b7477c6f880131c9206a46298e431d0e365413b8ea10cb629c4751407782c2007c6a4804b00260df200fc16100e205b44928df10202007c03b815b02b2154c915407780e205cc75581b31d5a05b46f889250202038c0b08ea701b639240848077032a12342508c351d4a1cf401d839d003a050446480511b2a06ac19e86291d5210a42124195803a051203bc01d020201c41948ea50e7a43b472481d31d5a070424681a703c63a8c0698ea7039e038c0308071032a09541ce803b03c63a8c04281cf01c601840f683f1041e18bc03b420f841e3a1c1ce8ea30c460f242a7860b0ad507b634f90210c46409c7b082c3085231b4750410980e207b206dc0710212249200fc07102e63aac0d98ead02da37c4492810101c6058463e8c7f0baa177c00f8d95006a0a6419f831906260ca475282df03a64bcc06d8ead039e038c0d58ea3006a3ab4030819501060a346f182951d5e025c168902885bf3b2c72481ab067a02ea14cc07102da37c41a88924828f00740a3401f80e206cc0b68df1124a038c0308161003e0bdc0ee8e4903c63a8c06980511d5a073c0808319062605040d38255032b3a7c164850d06ae02140ca866111b10956800828c803f177c2ea801e8467473c724401f98fa31fc0b0801f1249084e62d8eae836739ac1d68d488213058476540db9d96392205dc5831d51026e0bc8e1a802703b40788d951a92042448c80131d5e03c46a48e6b01da36540798ea101b60314061862d0c5e40dc3128233042611dc75582df1be20a6482a8d4900c200d4041873d03a6128402c8d7103663a8c74f809b1d0e2e0405d8429034e06ac7a88c631c91026e0d2855f0852095414a809a8533352423b8eab006a14bc62d873d00b211b42148b8101363a1c14a82990abe095474f44778806100475284771d4d084e0e782131d5a3aac20184011d4a122e35a8ea68467004c11942df8c5e18940d7863f0dba1a1c743829505be3a7a109c1cf039a3ab467c8ea2842305dc32b410981e2352473580c103d9004e0788d4901da365401a8e6b01b6004c1088ead04261cf40848075075b0584492816d215a37c2084c2131d4e11441088ead01e63a8416280f11a9201840768d95010639ac06d862d021218c40e48e488427084475680131d4a03cc75082c501e2352403080ed1b2a00d473582130b063aa4226842b0c96392408489188423004c0798ea1058a03c46a4806101da365401a80831cd6036c0608453039e309481b82110e7a41dc109c0f1018a03040b08897124908466a48e6b1ffe07b60b0892502da127a084c62f0c4a18b40098ea501e63a8416280f11a9201840768d95006a020c73580db03da35c43188ea30396386c084821108563aa427b8f96842302640d38c6283db030406180bd08a211347538ea91b1613dc88f8f46802703cc75082c501e2352403080ed1b2a00d40418e6b01b631f463f86b11d4e11442498eab080248bc316862f0c6a35c431886250d1e3a8c0e781c903963ab47248e1b00263a1c05d829d03d9004e0788013030e3b2a009c10901e2030405e8ddb24a60d0c61483ad0426084400984f50915124e3588ea708a203cc75082c501e2352403080ed1b2a00d40418e6b01b603042498c25206e41dc9508161124a127e32b8df0892739ac0e78ead0a5e49aa21dc53d0dc510262be8b1c87d30a3c06b917c874b15f494285ad07490f562f78348876b0794537436587d2226c937875086a7127c41288b1022e260a1a2c36917f508ce2db824480df164c2f380a704663c94793840909c6175c037823b068908ce1ea83530bfe2f648f98103011a029c2f3836504660f346838b7b076a3f7c615436597b247cc081808d11360d9421d8277092510ee44d82d323e602341b280a7034e0a540cc8277223e00742bf843b09b2432c0b08bf286a747cc04685d307aa08ec44d82d309ce06641a9841905fd0d4e1a984fa89cf47cc0468bd9020608ec44d827706ca124e7ba8f970182035400e8475087614d40c244479fbe3dda21dc0a709ce151438744178c1614aa1f9cff317b10f5611d8e0887a7421c1748cb6877b2dd41d1cd8f0b6d0de67d3858a869f10c4796923308da1a8c1ec89111b361e721a6c0e30d350d162f385610c02178a0d2c55f07b102560d28094867b0e7c2158c4b222e026219ac45925a50ca62508eb4862f00648fd430f810e243a180c301061e48f479d430f992609fa182c2771ab2159c1368d48855b139428b400980120ab217cce991daa0a746dc42c783ce30ea122caf1058e09148378ada848b185416390e1147e09144f8830f058e135c7af882e858f))) (q (q (ReplayFast.packedGroup 6 0x1046f881dd046639aa04cceab095a02620d9c457095a3a9a0d5c6b11d4d067e743829d1d4201046f8803d003e09dc2368d490852037461f4195825a39aa0c9c0411be2007c70d81cb032610a432383550c6e148c315908f1a42169475341939c36072c0208df1003e064c752842b06aa148c0c841939c36010405b86b103023a9c8e591c08323004c35791632385052e2148407086210d40a58ea51b2a18f431381931c92160c0c84193808237c400f80f923163c641cb41918322078427b90d083233a9c0288eac82eb1154189412d803e148c29781fd039e3ab2027c0411be206a407c801f1d5604b434b8d49009e3a920a5c0411be210a421a86471b2904ee0098ff908aa01046f8865f032204ec75090f505ae241209dc0411be203e40e4865f032613940098ff902763abc0a58f4f1d4d052e0e4808500ce1144401413b803e0b641728ea100f63a8a027c3a9009e1afa096c0411be2038c1ac8c2d1d5a3a9435a8f2d1d4e139420091ce8137386c25880998b063a9a03dc0e70c89014625b804b1d96386a025c4ad096e026c755404180963a9c22b8f4500963a9c04c805100820ec4251807a820f00ec917404b80a23aac0f1813b0096026402884a3020e2fe42468ea51d560ff40208523003e004c7ee8e6b1c9212b475690a902ea352401d80e300ea18bc31986230c4e3d848c584290329012e020812d1b2a012c0d98e1a825b014475581e3013201447558ea507fa010400f8c3d025a352475480dd089219742b18298825b014475580991d4a010461e8d49095a3ab4126812c80970144025409980a23aac020813b0a46007c3588ea7240636540cf80991a923ffc31984ad0962189c7568e1b03ca39ac8c5814b1c91026635880991d4d067e3588ea700a23aac2008d49041e078a0a1c013246501ee00e888a80a3014403d81431d4a016425083a70cee0f6c2c885b08287050c009813b24f6352403d8d95006a0374291801f0a5e39ac75681cf03a63aa4225839f085606ac724823d03fe067c10486a8833f0e147548041081e13940cf81df1d460e1c3d88ea0847b007c3348209a06e24620d5c1ab0679074e2c1805082870a54009813b008249ec6a4807b1b2a00d40288523003e14bc7358ead039e22240d58e490b0616a408180bb8762497a03dc0130276010463e8c7f210649442ca8d3280a33a9c09d852f1d5a0144752807b02ee12dc70d407b8082480c6ca84a100b204ec2978ead1cd6007c03d929b028610c47248deb1d5206ac27487b680a304ec735852f1d5a073c009927b1a92038c0e98ea700ce148c00f83ff007601d43199037096e189c70d81ff02ee1ae43678ea306de409a020c0bb1d4a01046ca8e6b037639240e4813b034e148c00f801318fa31fc0288d490076038c0fe8669206e01d4201873d1d56115c7e1847080a301046ca80510276004c7f78eab047a115c1be81751c3611c463e8c7f08823cdc104423d9fde3aac0208d95027631f463f8ea7047a110412a423d9fde08f475542559e6e0d4211ec013095a190475640bb8082365473581bb1c92072402881a70276004c21f86b10176352416f820f1d5611c470d8459041312bc75640bb9d4e148c00f8c7d18fe038c0fe86690c4e40dc05d8e8723fa08342008ea11d5604462758d32817719fc21f8c7d18fe278c154823d1d423a7c0e98340808304447248e6b017635240208ea5027631f463f82091d561284699843d0ab60f62104c08d01ba069c291801f00261ac475384011ffe18bc31986250c4e07f41ac81cd1d5a3a8c22c91d304fe3a7c3438ea08223024c7f440bb80823a9400982df1d56083c70d80bb1d4e0e9c12a40bb80823a9404cc20f1c36004c16f804b89623aaa020c04101be39aa020c13b0026012c75580bb1c3649ec02083bb034e148c00f80131a9239ac04c92608177012c7558041077604ec0d38523003e004c080817721523ab493d8d491cd6073c0fe80998cd2199c81b86251ffe026439e842918ad012e1dd8c7d18fe12fc05d8e1b022204b46a4804b02ea4c1c10484a2825b392409d8523003e100c7ff86330c4e462c73541118176386c0d38e6b02223a9c1fe839d025a10a42158ea9051a352481c8ead09ee4242146c1751d9504b6020801f03da18a46a4848d00950446735808d0176386c0808041034e04ec291801f18fa31fc19f8429013218f431381fd039e07347568ea308c62fdc35c9253068604b487983b302222f5a05dc4b11d4e04ec02081a70a46007c05d8099051a18f205dc42b01750cfe22b8313802611c2146c62724c239aa0f6cfff01ba24720d9c101003a489a0a3c2bd01b1012e080804b02ea051a0cad2511b2904ee7358013032a49ec189813b036607b209dc28d1d4a004c2149251027636520f6c28d1d4a0cfc1ce81ec867f065400f801324f635241468ea50076038c03a862f0c4612fc0898f6b078d0c4e0ca80131fde352407183131c920cfc1ab862d0c563cec236847517ce3ab422b8ea91d4e10a48c94357851a3a940ca8fef1a9200ec00f81b300e90cfe0e08313851a3a940ca8fef1a9200ec0d3801f0376365409d80990c7640dc0d98ffe8277004c214842b08e604ec7fc8ea883670a3400981b2832b004c79d8ead1d5639ac1468ea5003e004c2568ea70b063aa41cf844b032a352401d840301c6) (ReplayFast.packedGroup 6 0x14140278c7d18fe12b45fb8ea708ae16a41fc83b1184213ec759409981f206a4274816f012f3a0c8e6400580f63a940058505009e3aa40208df100260af404b8d4900963a9c22b85a907f200a41d880d9000a3aac01184a70afa123c0ee8e490a0613a458d4005812e3524009804b1d4e16a400d837d057a115c01480d9009e3aa463e8c7f02f20014724819303be365475182c305a23a84757811124fd001604b8d490016004c0258ea70b52006c1be81791c3602d40278ea900f63a941cf80411be2007c0d484e901f64734355800518961994214812d0321012e025800a812f01c403d8c7d18fe025c39e845707f215b42b88eaf24b60b441658ea30e823a7a04bc07b00e2025c05a82bd008237c475280450016007c00980750c66189c08f8ea708ae16a401483b101b202640be813b032a12a40d3801d06a504ee237911b09b5047e00f80b5057a013c754844b0cba158c02f8eaf0b46091204cc04f1d5207748e881d2812f352475280411be2007c7558187091e100c255882480f7002c03d8e1b096e06aa03dc07b012e352404c8e49011a077409d8eab023e13947cb413b80c2013c754800b0896073c044801f002614940d981470699047e3588ea7012e352407180411be201ec0278ea9254218b4319862b0c4e34840968109885211b204ccd49008237c40278ea9164e002a04bc00b016e05e475584ad035501ee0208df1034e06bc9018d948017013c754800b08923a9c2268212804701046f88eab091e013c754801f1c36060407b8e4302763652005c00b1d5e008c755807b08ee352408480971d460734756804f1d520224020801301323a9405b818103ca1ad43c98ea71d3e0b24033907b0d1e09d413b8e8704ae3a8204cc00b1d5e008c755807b07fa316c753407b80163abc04b8ea3039a008c7558ead009e3aa404480411be2004c03d8d49006e038c91781430c5e18cc16182c90c4a189c7508793023e07846ca8e49054e06a4616867f1d4901ee04b8ea30212052c03d82c30131052e0118ead00ce3a9c75580411be21ad42d48ea5094e123c3b6407b9d5a002c7578467012e3a8c0e6804f1d5202240208df10026427c83d86310c4a1a3c332811f1b2a022c024807b034e06a40548e49052a078406c82d9054a3a8203dc1cd009e3aa404486310cca007c03d8098823f07340208df1003e06bc36e807b03f60a54750838523dd002e04b8ea3039a008c7558ead009e3aa404480411be2007c2cc82d100163a9408f8d95007a037c0d7814b02861ad475380670742408c5c683050cca01ec750414380c2050a0a5c00b1d4a008c7558ead02963524200848a8297047c6ca80411be206bc06f800b1d4a025c75182d1039a3ab40278ea90112007c35a8ea700ce427c34d86250a4609d40cf86dc82873e2c917411f80163a94756801318fa31fc22c867f087e35b479b846e8017025c75182d1039a008c755804f1d5202240208df10776123c0838d490016019c753811f09561db208fc3bb023d04ee21587448017013c754808900463aac04b8ea3039a0b440838d490776002c1fe8ea7023f3a8c0118eab1d5a010413b84ab1d420e443a783870afa4b22005c04f1d5202240118eab012e3a8c0e682d1020e3524005810981ce0262005c04f1d5202240e682d1020e35241cf80411be2123c022801f204e427c5c686390d321e2433283c7085210ac6ca804916fe03a40d3829500f61a5c750800b18d20a1474f410780c2100c0718f8b020d025e0118eab1d5a013c75480411be2004c0f3845918763a7c04b8ea5008a123c1cf81091a92018420180e3020e18b431790370c56188c1e3842b1b2a022c4598eaf061e10540e481cb09ca39247cb8e1a821301046f880231d56025c752848f1d5a013c754801f00260424757876311663654046842b0e8a03e47244109808237c404b8ea5008a3ab40f3801308b230ec74f804f1d520b2c084827f011a022c72481bd001e365435e842b0c9504260278ea91d3e161475280131d4209d47438c1f0d0a03d46608c44812f3ab404b8d4903ce004c22c8c3b1d3e09d413b8e871d42042482f8eae8213081c0278ea9008237c400985850ce20bcc6ca409780463aac04b84010355025e07180411be200dc75681e70026116461d8e9f00463aac917862f0c4a04246ca81af012e1a1c6b282731d4104263178fab0c5a19f40208df1006e079c009845918763a7c0278ea9003e022c33f920311660cd413f8295034e3abc39a82bd1d420a141438c1f0016047a011cead00261164011404f8b0604246ca8e6b008237c40d781431d4a0114027801f02ea10a40a58d490e7a07b2084c43502e9012e0208051009612dc0848e1a81571394871409b9a92026613b8ea0809f02640278d95086a01046f881ff1d4a117c0f18e49009e3654755809b0036012420f8d4909ca100c8e78e6a813707fc752804f1b2a004c05581a71cd601046f88eab03c6392407c801f0d2e18e409d81e5013507fe0f1804f1b2a010400981bf1709078e0278d9503c6026604c8eac83c713dc921404f9d5601046f88093007a39ac06f81af01323ab40278e4909ee3cb4752848f03c6386c6f485230d19078e0e2824c809f39ac04c8ead008237c40d78eab01f2072404d81e5027618e40b7804f1d4a199c7968fd317fd04ee334813a83a7)) (q (ReplayFast.packedGroup 6 0x4e42de41838082185c2fd85d502260cb47b1813b0982142c0c180b5029e49f477e41838a16130423d80410226060c25d4231a09e003a0c1c14d0306184419b826f1d55084e30b85fb0baa044c1968213210a04ea109c11b045615fc0e88bf1210a214a020cf63049a08c412a811d0c2e439c020823d0bf61754089832d04ae15fc1094257847e223212ac23d046608c47b18a0104aa095c84c8e6511f5095e2bf89fc849b08f41198f63144e09345008255a10a007a126ca27045608c47b1811b057e1fda11ec2330462439c7b189ff023608ac3fd42338c2e17ec2e98113094908c630b85fb0226174c2528f630c2e17ec2ea8113065a258c7b186170bf61754196896117e215fc4b3422b8c2e3d8c8db920b25cd084e4b3811d1125083e00e89c282d704c421f903482a70c44090412b8236170200bc523021241440a9812b002e13bc03d8b1682a7005c82884ef169d04ae8288017042617b4285812b0d8a1b04277884c82573eec2778a9a802f084c10781a70a16148c90d84ff0c22183493483630b3a04ac115857d02d6288c2a4801702a508ae285860d0b3a08ac03d8b34845715f4109cfbb042642141de850b0c1a49a42ce8a1f02563e342c788648427142c306807b056906a682c81a90621083e107857d0a16391c55f420fa16e421455d4209803a26720ffcfd916b507ee015802525b20bd20f9c02f217507b62f7857f004217fc2fd41e3901a42c440741e1803a00820e9c1d30b2a07840f183a517f9078e2be81d103c60dea0f0c1d3250a07442be8d8d03c2078e3768e0d101620fc1848cc507e61eea0f0c7ed03a23b747918f3d0ff61e6c0a541d383a21f542be8e0d0fa50746416883103a2185c46e824483a3204c122859d0c1e0da440241c98dee0f041e18157117a045c4c7414b86da416c1c582ef029506ce2fe8446835732cc86b419f996608c20cac1df18550136026822a83274adc4754175840a07ca0b7c16f14f6014c4c38a3b06120c940b78a7b00a6261c0ba89eb15ca064c561811b105246d403d8ad483272b940c985fd02ea27ac0b78a7b00a61dcc2c7862103a1064e0ba89eb02de29ec56781930a2e1884572419395ca05d44f5816f14f6014c3b9858f0c422b54284819199c200820bac19102ea1414572816f14f6014c4c383070a162b546068f5f105106460ba816f14f60d8c285923d15a905d60b78a7b00a6261c1838175116a06446628ac2832305d40b78a7b00a6261c45a8ae5048a1dcc678882909aa439c5fa8adf210a2b520bac17515aa05bc53d80490c2105d60b78a7b15ca149c2608ac3221e1324414416f803a261c51d830913b60d74188909d1169052e1838ded0dde19bc19c8453039e34b20a3ca1306da2a8a09dc9b10afe261409d89ad135638344d7414397e2007a09dc57d136104b64f2801e8243299c2bf8a670afa298451c8a651c1a298a08fccc9003d04460cc81d4820f0da455c40fb9192134c44540f9914e21ea07ac4070b1102fe67680b5816a1f8c8609044816b1fac05f84d1016a1f942be87e701ea174c57b84a281eb1fac05f84d10c2a15f421787d90fce1fa47ae8e050fb502d605f87eb016a1fa205fc7eb0fba02fc3f28bf10fbd02fe3ef87dd098615e43f380bf1ed21f8205fc7dd0de21f9c1f587e90b3e02ee2d68ef6816b185426880b50af21f9a05acf810a0a14da04dc35307d6220a03bc17700ed02662ce843a812f00744b5407b8982411203ac119022e258a028c1c124aa03b405a404f9c86099a025c5e71c7d01261b1923c808b00bc00d8248808322642cf8894804746f46ac401f9646007c0118a88803f0e14020801f163901062be8b2280472c8430b874d0811007e5908a8922922932009cb1d1642007c49c80131645007e00e90991331004e58e859f1f524a12005d0fd0a850016735807b1d4a002c0e7804f1d5201046f8801f009200146ca850701f5001604b807b0016004c75380510009004e0098022800b00140208df100f63a94022800b039e013c754801f01320ac481b804a809301240118005009e3aa403d8ea5073e01046f880450016112c0e7801f017e36540098ea701320ac404d903721ee103c1df804b80ea012c6a44013802631f463f80ba817f0e7c2158647222e103a05dc5a90036115c05f80b5888235b45f2409b800a013c754800b0896073c04480670132427a04bc049009e3aa403d8ea5073e002c0208df11c9213a48e6866301ea312c214842b077e36548e78d49037e2dfa024c0411be201ec75280450016013c754801f0092392407c81a909d2025c0904049804601ec752800b039e013c75480411be2007c63e8c7f0136148c07d8d95016a038c0738d491d42012408840b5803e01046f8804f1d52002c0e7807b1d4a026c29180fb1b2a008c05a8e1b1a0a02ea07dc42b06a902ee2918005008237c403d8ea5008a013c754800b0896073c2828089003e3524030834d204e069c81b8fdd00ea13ec39e84870b5102d604d8523008237c403d8ea5008a013c0058de9034e12dc75385a9005a02ea04dc005009e3aa403d8ea5073e01046f880450016112c0e78089002611b423a842908ae3a9c0338099204e1a641e3805180a21cf204cc0e301ce026a011c005009e3aa403d8ea50016112c0e78089008237c475581071a920264724802303ba) (q (ReplayFast.packedGroup 6 0x3932040c19504aa02046c180830112021c6d080b31b7e1a9c8e940b38112020404182550166373413f82328167095404180890102360c0ca81991f2e35d413f8dcb096e37142b680830112021c0598da0832b066412a808104fe020c04480d71b063e5c6ba8dcb1fea36fc0ca8465096e37120cac089010608fa040c27f03320954146819501020d94043808323ce3e5c6b78da51e7212dc6cf419584aa479c0418087177e06642f28267211a0dec0ca87510bde1b1a133c08304aa021c6d3827f04cd0a360cc8fe3051a2f1c120827f04aa02140418d84851b06647ef42859b9212dc6bb427f8332145a133cda50c16367211fcdcd0467182c6e54199803a08fc12a859504fe066415b80810112020c1b28287046636fc1428dcc846708fc143823304aa09fc3468266850f0214043875306c226e2133c08106ca1654037827f03320adc0448083010e099c6e1859d172a1e52133c08106ca020c133859d0a16374213fc0850106021c6c18d7908c23d0c6c38d7d0c1609fc142c59d04cf099c3b4427f8ea6457c3b2426786d21d5a126c75f010a021c1264257810a021c1af4255814e08fa126c35f024108fe2168089010e1df2119c233024106ce11f81b30461092e6cc8dd10ace371a120cfdf1ff63dd20d9c0890106021c2fe83fb04822efc0d98bd084830fec7cc85fd014e09048bf82930006035c211424187f63e440448087180e328c2ba90e5195508fe0448083010e08c41fd827d1f3a2efa118c01d046108f68c28291062a0cba0e4c083010e1c4c3b082a10f2906de2bf8794831b07240c6800f09ae134402981b7009e022404382310bfa0fec206842703673fec0d941b78392063402981b701a208f43918bfc847b003c02984d70c3208f2068c0d107f508f62f283e117d633245c886d4836f07240c6800f09ae1344029808501061c9c36981b70df108c61f086b68233046405a418d847a1e642f3823103920214044818d0f1a11fc279423d973a1e8a0e4c23d0392007427887291cbe1d1a11ec1c90f0611fc042808909e507260e4822a8467397c09d4231803a0f82115c7a303f71c643d341c9803a0f842fe8bfc830b3dfc1c8416f84c2054e00a8de6829f054c09d4141a14a0aea026c04d040503be72180ef06f904f67678edd070e39da09ccbed17de1822097c69111e504462d0840a80eb12048694059a08e078a020d20f00ea223c08d8878801f08ac007401382c2053c088400f803a01040098059001e439c7b1896b016a053c122811187d6132c6c68e3b05ee382a020c01d002615fc4da89b900b2091465e8703027605044cf401382720444115805921ce15fc12280130462130c15a823e802708ac09c86170afe010459480590222439c097801324160722020c059045609141f587771de608ac2bf805921ce1d3c020823c827304f430b872a822304f430b85fb0ba6128c115857f027a0c7c00781111076289c0a28df7048a132c09c4111863e003c120822b0c2e0c7c00785fb0ba63d8c45d926d1bfa051408884fc827b0614115831f00b2003c873857f0a3605bc1f5813d10c207ec1188e0b046608f65ab870316d508ce5138141244908c626384c316ae050459441858456003c7b1818500fe381c47f422b845601642cf8748845701642cf8fa90c2e0e4a109c43d08d907ee0fd891083933d8c0998040830f16d490f4185801e33b202cc57f0c2e439c0c38059030a3d8c00781c9042642dc67689ec84272d4c4a78ad717320d8c8068b3b17e22fe400f41c98392381c5a941c99c0e07420c2c07f077601640c390e70afe06140e481d196ce142c85a8b6483933e8c6588956830b2d4c7d1894e80ff185c604405980fe01640a0c1c90c2e17ec2e984a3144e06142bf8a3d069e09dc97f832a80b3185c2fd85d300fe499c0c3831f144e128c02c8141004a38d203fd0e700fe2cbc03f847b21ce3d8c510818716e215fc8918b6680ff15fc5138187001e185c2fd90e71ec60744109807f049608ac50f8fb511c508ae680859d13ee47fc5234213942e29a49088b6480ff0c7c2ab83271c0e153c03f890c83a327fc52883730dd1061e00e81868393185c2fd85d324ce3d8c44e81e50081061e873857f136607240c3899d0c2e17ec2e984a30776289c3968bf508f2092c2ab41c9803a185c886813a830f0074873857f13122fc44d940418c2e14da007c6170bf61754089832d001e439c0208989001e185c2fd85d502260cb4873823300822674261857f13ca26ca020c22b0081060e2638efc808308cc00780410c2e17ec2ea8113065a439c4418a2703062154934880a8307046c00f926914a1003e30b8183022617ec2e9800f094a007c097d0850e062cca007c6170afe17ec2ea8113065a174c51384a5001e04bc1a986f703921e2a007c1130c2e17ec2e984a5144e15fc0c185d5065a439c007841306a608fc37b400f8c2e17ec12585d3094a289c8738f630302061c51e853717ee01f413b904f065614541c8800f243a30ec1b58873056a3852097c617030e01f4097418383a2060c51386170bf61754089832d1ec615fc1098119016a061c0c08e6517ee08c2109c87d0eee22020e8c183144e123430b85fb0baa044c19690e7023a046c2bf81d10f72104c04d856883a3061c13b8e328307084c0c1811b045612340e8857f10b2) (ReplayFast.packedGroup 6 0x32d20aac2450076158c00d85e70bd205545c98cc718f2100c75b8cb51fae10fc1d38dcf0c5a2f040b88be882ab10a401d860702aa16c20d2c1a508062e2c45c8b78834b320c45c8bca82ab0914906920102aa320c2018b8a82ab158c10292070cea3f5c87b862d02122e7c5d78ba5073e113420885e50bd2130c89641098bca17a4201820d19fe133c080d12d166902a600d803b0ada15cc2b18ba9197e33bc68b8c8b00c203941618eb7117219d481f8bd321ee03b4906920118ae343467d8429073e113420781db043a139468a81c721a5027e00d847508da027c076892f197e322c45c8bd28077179c3bd403584d200ec6678b9700c2006c65780e50bce17a42f58005058219ec0d28fcd19a610a421881dd008a335c01a8295089209ac07f8c4303d607bc329403b972e00ec0548ce3003632bc2f285e904d2001408082450806336c2c184d909be335c2978161089a337c62181cf048104062f385c90b8a179445040a9811e2e5c669809387fe0912047c5e70bca0c3200dc109048a07cc20180930c0e04042d892010b0602a45bd85eb05fa023c22b82ff0b5200b42f4801b029201c42f2817d02aa0dec15340a9812616a42f385eb008a02a20f9c0930c0e04042d89201199d04063bf809399a609141ff80710126023c849905323da10a4080826b03bb333c21f8bc482fb17948d7410182c20402049c273052a024c13b817d0b52160c3588d8d0036158c0548b79170e2e7c5d28be5085209b462d8b8b175e07cc75b8b8f258e19d2054c17d0d6207742d4801b005a03cc2f285e90c0e09b43bf8b1f0b6202a41248161227a46b2124c1a70a46310c07985c50b9a179410080cf070a1ec44ee834922a2057c60741dd807600e4632417d8c9e424a049c1dd052a024c13b817d05a6023c30385b123da0a220bec2d3011e179c30185e50bd2181c07983032126414c22d927f23da118471a8395088a137c4a3817d249e373a0eecc5d0536325a047c5e70bd217ac013808f002a00a404583df03ba092415b82c905722f2a164c5e90bce181c2a885e5079d0ae6632829b19390ade0ee85e90bce091438a871b197a1c320eec60704e60ae209cccdf096e302a080c101056d042613b8b9682032e5c62186030bd2181c2f5816702da077409c810102110ade62186030c0e2e5c0b3816d0cae04e2158ca770b3a29d20b3cc0b172e059c62142a98b4e0aa2155cb650b3a2d9a154c59f16d50a9e8a88cca854b007413042518a76170c19d84b50ddd091612882450afa34bc2db40819c0a0202151c309009231da150c2271d290a5e4af92bb1d210636688818d052e36a214cc30107310a4e6b18e3d02ce3a12146c16106524c7a143c50b259904d626c813509c10a162668b1a84ff105c2db42319bda1bbc229836d060e0e241c5866f0672039c0e7823084fb2a4c133c2670afa2a32133ca9304ce29e47068a9084cf15fc5454257962e167458c404d8bb6013462f414b8b92179c80a40818102052a12ac0810d3509360408fe08497020483242418102447211fc081100508f60409076846702047e34231810234b20edc08103b508ae0408374843b020481340118102004210dc0810ca107f6040856483f73a2c0be813e83932ae48a88a37123e306c55b41bb89aa003a0dbc945134906d62bf8848836713344f241b189a2003a0cac57d13490636688925d05363a32084d0ef0289040e1d783b70aed03460b681cf035e037c95086330c4e07f4291862f0c4a042432340b394ee083c0448113037e0624024905881130c4453b408791d616744744085999a078a041c443038207140818328810306340ca8089010e020400e87048103021c0448081010606d43884083810e022438e808701020224042808301a21b0c0f880b281a3021c044822b236a1c1c2be8e050f3502ce08b81b0810f02cc1158083010e2f6c15181b6816700745ed87308103063404086f301121bac5ed8700811308ac04080d1016606cc04481bb0e3208c43c741bb885a06d437a408983661e840dd822b039202040688089010e2e547c28794839318543c841bb81023f3a0d9c18d032b1d9438c876881670634044808701661d942c68768816708ac04080d10b2a1adc05987190dfa06d43c740b3a642020604087a303f602060c681b30102065405980850112020c6d98e5703763d9c10e4081832a17bc05980810112021c0e483631d76085473c8349070e086c85d8ed0839302140448e570112021c0e48ff71d7507260448ede832b02cc04080890106021c1bd819503921c24399836d1d8a36fc3ab82eb1dae0b4c3b741c984ae065604281c881670214059819503931cfc8318736832b065428280b304ae1bbc39940b3832a1414040801d043a02cc0e4421d8e7e397c39040b3810202cc10a81950d1a021412b875705d60e241b183d51c9e086c85d40b3832a1a3405941998a0a457a0cac199010e065475f41c98e16457c3844195832a02042f2808304fa08541718ff7051e0904069819b09f231d42f785ed02be11743cd81c904960a143058d970ace36f20e4c081051e0a4410e80c3230a022404382ab037610e411e856103922e541434195810206541718081032a0854042828f0522035c017821d1f721e6c22e81991cce392c2b38e628333142c126419597ce479a059c087010a))))) (q (q (q (ReplayFast.packedGroup 6 0xf04122408f81c22d4201dcb51002600ec5a3806f011e0f342c883d107762d3c2ce894b14be0a04054857b0b5a3ea41f48cac8153091400d859d01523ccc8cc8a9e811f2d3c2ce801300762d1c037894b011e14e48678a5e811f297c01d8b470b22023a070c57b0745023e2b08221011d02a658d8b3f050a124429384b3080900ee009803b0151023e00e9047135100ee04c8b4e806b0efc1224013802600d446b808f13b6297a009c035002600ec8da80e1141a15f450491491395038601d8013011e0c1c07088d5198a2c64676811324ce174c8d340e1806a0204047c01d002600ec4d491b5011d027e2618244806b00d40708a9e8027004c09f81b50026213c00e8035002602d440b809f01021fd204fc013007604fc376801310721edc00e80b52062022e1e182448027004c122405b95f60f046588b4e8027004c02d808b003a004c4d4405b91ae004e04f8013099615f46c688d107d63bca009c03b013e016c2be9137022e15fc0098cf1141238345064013940e004c5a040e18afa00d454c90af153903461f281b8813f00ec04f84d101a207c4461857f17e2233a068c0350afe15f454e8a971c1a2a6204fc05b0076134404f8161003a05146f2405b803a00ec43f80d109a2016a068c0d1226e00ea068c01d011f259401a8977134e15f470289a480ef0944118403b807601dc52e8035153a4a2446a4077806a01dc01d8a2b002e22a203bc03b00ee227c1b48035050e145c77182190d4e11d203bc1f704fe0e2a01dc01d027600d40908a9513b6233201ac08f003a01dc0688077006a06ec122800f097e038401d82bf119a3f94090403b837600ec00f40e193ca04b45888526806b00d40708077001e12fc2bf80e50a2e043c37d82870211043e00e81170a5a053a084cce103c10396427884703c6005c3db40e180ee0074068c87f12da04ec00b89a680ef003c01a84d1236a01dc01a800f097e13448da82450afe03442be85ad003a051404f8bef1c0209845a18257200e1bea068c01d016a212441c90070f6d027e08b811b1185023e04f8e65011d027e46b8a5f167e005c5a8408f96a2252c00e89a9011e2d1c5a7857b077a431c52f408f844e411c52f4035803a00d44d48a0f013e2d1c83e8035011e2d3c2ce8e65246902a600e89a921fe252a04fc0350af60ef4857808f806a2d42045ccd914bd00d6007803509ae134403b808b118627ec6788838811700d423d800f097e135c268807719923ecc3db4077803a21fc05a805b9ad2265a01dc1bb162615e458c9085162900d601a8039a16e091201ac0350376007409d88cd140a3ed400f4035857e007409d88cd140a33c4423401b80b600d400d8caf0076338c12280770bce17942f4803908ae333c13a826f18ba00146c685831e8a432c2b18cd707364824226810f0cea10a487b840f09ca006c6578077097e180c62185370496071c2904077806a01dc66d817902f901de03b8cda80b700ec02d407780ee14bc0bf40778bce17942c08563006a09d401d801b04de31746718c0b19be32bc002845303b2092c621405b806a17142f2826f029500ee01d803501e2187201dc45b006a03c400d8caf0bce1794122847104ea023c2c08c5d19a609bc2b1800511722f140ee8e4307fa336c2978179027100e62f485e707b2181c90085b0806b00ec01a801b0bce180c2f28245007216042b1805b17262ea45c38077173e0ff45d084570ada15cc5d78b8b2412027c45c867516f243dc04580ed241a11c45d28429188a2e3c16e83350a6d01de5c38ba900362e4c2f385e90c0e0f6421f84290aa20aec5bc892f170211a4235863b203e40fc06c920905c22e2a02dc0350072091402d845702aa00d401c805b08ae1a94122803b0072179c2f280350b02158c02d856d0ae601dc2018171190648247eb862d021101de22b8061003632fc68b8c8b01ca0b140ba88b90cea40fc5e990f701da483490084711a1a33ec2148c45089a329410e81c71875016e12281a500b6336a01cc5e70bca160405480770a0a00ec5cb80350036364413c8c5d188632bc1578ce306460b8401c80e3039e0b1402185af02ce08f2054d05f007501de01d80a900ee00ec01a801b0bce179406180d705ca0b7417084750a5e16046388cc3191e346465485631172190c5ea8585241a343a054c03500360c8c13c40778036364466f803f83ce0e0201dcb970bca00fc2f484df048a01dc01c803b006a006c2e68161207a09e415782ed0152334c1ff8ce7196a33fc62481cd049902a6301801b0726179401a85e70bd2181c1dd83d9087e0aec10a829706623c7c0e44077807e00ec01a801b0bce17a42f58c5918c20b0c12280a918ce0ffc63283d905ea10c421f8c6b177211240708c0100ee2f8406881611866073461c40d1a15231c40688c3881c3006c62c82c30bce17ac0eb92ad186643c45f040a980360aba01fc0a9006a09140d28cdb048a00d400d85e70bd2016c5c98b9b17420b0c03383fd173e0f64218843f08522e945bc8449007e038414e80ff039a2e0a02dc2450036179c2f285e90c0e100c2008cf719720f6421f842905762f3414e826b02c2016a0d2cb8718ce100463740a9806a115c12280a9170e055663784030d4a3192054c03b0bce09142b9856d08ae158c2f480a902aa11c41ec80ed034a05c600d8b930806) (ReplayFast.packedGroup 6 0xac430741018066040208fc033062215ec0668e071225012e0dd81cd044e012a080c1e1064903a66ac80ad9dde024c77b404f82ae1272006c57f036200740068e65009e38cc91e8203029e06942cb403b9a62024c6fc400d801e06c42be801d006618641c28145007637dc2978d8d1bfe30246f28df9089e073c03380931a62413c13b827504de359c6f98def001a001201dc1b105ea0f64019801d028a2fbc00783850a4614bc05b9203087a37fc6f28d311ace154406f81cf151e0a9414691f0806700cc01d8619015a15f403a801d072a104c7d440af81163e8a056c03b1c6648f41b181010c1d01d626b800e8067044c0e28e65037e00cc0c485cf03423e94001864d06ee060c82e82d48067044c0e2861901da399464981a700760e14291811f088203a4056803300ea184c1528e33083a05848da81011cfe08046ac4075822606fc91e81df1c660bec1c1404b81c2073414f82b0807706c401d919f027e044c0e9804b03f60534765816b08fe143425d404b8096044c15581b1003a00ec8cf81f90c3211ac6298c0907ea075c097404b8076044c15581b1003a467c09f8a7323da01d402580af02b202dc07884a91ff206dc2868efa82b3044c101815903f501d603a899482b3056401280da80771864089803b054d01d608b88c08077468c01d8074855706c40e28c371c8606fc76581fa8553167458742a7836204fc29784ab0a6e02dc8fb8168809706c40708d35042e06dc02584a91fd60332151cb5320922aaa14dc1b709490a5e22c851883b7142c0ed40fd837603f2144c1b703650a1e47989c30376426a122c40504890a161f3824484ff1004122426788060912131c3fd048909861f5824484af131c1224255899a0912128c4e51f7d09362728f74802713f4009424b8a02004a124c4190025090627c8012847b144c00942378a2a004a118c4870025085e2fe8012841b1bfc5d841578a9a055a0fcc9c303e742c407041e5807204ea07ed16d01c203f4070916d0af6079207ec1bb01fa0ef20f7c3ab094507ae8d1813e8247091413181230a66240a0f2d0fb01990786184830713ad077665880e08337066c00941c987e628da070c01d137203840e488e881c3038455b89db14e9076e0fb852a8393038455b8a7506d207220ebd0ff0199038612280e11cca42dc5b040e1803a26e44ae80e1019a089c78e41d389960912070c0e116ed072626e8a74820300740dd82fd039a072406682270202314412241cd92be16744ae41c98af6363a0e3c9e5048906ee04789c283730aa415541b78902004a0dacbdd002506ce27d801282d730d40094131826240d40b59138834b324c91e8e33249a0b5c88f41818bfe30220bfc01b23c503360bf8181019a004c1c28724824f049c12241958a1614aa066ca6d019a238400e89db136d03360ca8a6d019a2abc1b486110a22143c0668aaf06d2148c00e89b7034e1e5c1c583890c1e039c162825502c241642829141003a062461a90ee832b03345578b591f8241ba066c01d032a06940668b6d14da26dc1848b5912aa31dc1b18391060246242858ebe834b0e140c04195832a05fe0bf8b58832b2db45b7879f148106065578e650301060e2ed92ab19310606557801d12aa26dc5b682a314d905fe5b7905116d905f67768ee909d2394a0bac7d103a61f5200dc01b25d905c600d83dc82cf006c8a24155803610820a7c01b1745052e00d831c8287006c79241058036041209cc01b20f104b600d8d32823f006c799410f8036085a077c01b086d039600d8f368143006c304407f8036178a03cc65702b21214254404d80364184210403ba33e07942698180802700ec2bf8013009a2a74009804d152e00ec024857d153101267068244802701fc01d80130092006c30b8e33247a075492680791e6501fe01d8779009300ec00e857d0afe01245a089a514b201fc0db904680ff028403f803a809300ec050857f0c2e00740248b45134e302484c89488093028401d857f0afa0074122801307d642140248621221e1e140108d8d19a901260508245210a167c0728f3d0092050a072c03b014215fc59c8fa92479028601d8245009a039454c80a104ce15fc3bb8a968143013401d8a9d01ca2a6437690851529013600e804d0076065402689a71e7a01341b4896c811f16744dc404d809a01dc087404d8076013404791b50142043c122803b167a145c4f084c71dfa13540d98b1881430134047810f014216ec17590fd0442091485780ef1eaa44a401d40ef80260f041e18af3263624da050c03b236a004c26a90810a2e0eec2be82450f162cec9208182811f0134506803b224e023c8428a04811f00ec606857d0a0a28347c08a08809b043c87f812d009a07e4834814a809b053c09683850272023c0a7801302aa324c096804d0442047c0f0860104060284077404d807617bc0a783850026324c047804d03c1052e0a7831f0026324c01d81ed029504e65028237027105560a789431f7624220a7c03b0afa052c087814f048a00ec30a842f169a134465e8b18829f091401d8615085e13448578b49197a2c520a5c14b06da053a0a5c14b029f28348588a0a829704b409cc3071ebd04b642690b1109d043e047801314ae04261b484dc81cb15f401d408f8afe00ea02dcef71fe20fda01dc245011e2d1c01d805a8153)) (q (ReplayFast.packedGroup 6 0x2a1c51b8d35036e012c0d088ae809700440018031001601ec0708a871a6a06dc10b801700d228dc04381890336418c1eb804b13d203f425181390175021e00880310006005c2c98217029a05ac2988ba680f701ec53b82b10b6d01ee0018369034501a6005876b0eb606fc3d440318016004401880910ed6350c3ad89bf051100c62368017000600c4008404b8006005c10b8593025900c690985dd1c8a08ec09a4017803a002c00b8031150e2ae448f800300220f444c08087036e06d419080e1022608b42ce90a7064d00c607080170016247c55c8011130242d469a850502d6413451b40178062005c14340318206244a00bc0171bbe00440c4819902d5005e00b850d2146038414182a8802f000c2bd801100060ef4130819f097e12e2001c0170006033407a807a802f00740258031019a02240348369002e05bc08a887681130a1c0184017809600c40018069002e24d49848b0e802f03340548011026204fc00b808880d3000c0668913149202a47d1404b8006005c066801103f2012c5d8813f00d20264524406983f20424018404b806206940188003019a276c0f54031801628dc00e89810062012c4574031801600440188069176204fc0668003150e005c04cc0a90113074c12240698016029a018c0cd0016060c48f400380620224034800306d2228a001c0690112000c1b481db024101a600180690a1a005c0058a8114b502260188069000602241c589bf047901a60058031002206dc10b8003019a186c0708ba719620eec0da84a309c2049421982a680070404001803100d2021e85980e08007004400e81f9000600c406681b7051203842038f9f056206840434089801622bc2778a3680070264001859501c901a600580110326044c04440038062004400b8217023e000c67580692236065c18f80fa823f002c10c81e71465000e001845f22f9026600e81f903ae23cc005891f006221dc4ed891280630404097809900620da40e6811e825f02644898031020729dc158909a81330fcc04c80cc8063002c51b80cd0062333448f40318016072200bc00b0062005c053caa915024112018c0310016033400b80f5150d005e0ee801702120402018c12f03ba005c0ab8101001600442ca820d07a604fc3b58c1904c227a430883bd06c606a42fa80310bb204b2018c011002e0f8c0ab80a7041a06a42f88bbd03e600c4166810283e70c6c81e412f802214140ee800b020203342868289080e04bc55c878101c104be1b4812e83bb03340ee81eb81ea29220eec017019a055c04cca7701320382081c4830796151c1dc8365020506a62f8802b06320bc2097c6110a0a14348e3816a80970c240058011064a13bc08981b7094a068425f90451551005e0668017003a07e40d289db14ee01dc4eb812f019a07d41b783710096097c2b1800504160a1410d41a5855623aa00bc00b002222bc55c8a3709de005c0db8aa9020206860088309064a044c08b81ea8307007487f89808097019c1de83ef07da012a0b7c01102de40340c1416f80160044626900d036e441c0b74183836e060a0cbc00b003a26041b4897282af03340f9895f21fe083a08ac1a90715012e87e8225045207d408a82328017002c73280110016012c38f81a4809704040058033009615ec0fd41079bfe195c79f40f581520772005c46d009615ec07a80e1003a0bf40fc80cd0016088416d827b072243ec1b186ad056103d606680f50072254207ac01d21fe079203dc03915f9012e6c780e1077a012c2a080110a1a141407a82888097363c30640118022007402589a1020e0794025c04b02ae01ec09081a1182629520abc011006601ec0938a54820f00cc093407b861201ec192804b002200cc46f407b809601ec08380171195012e02581570022399409082fd1f2a0e420abc04b07e6012c0088e6508d9012e025857b0746041a025c197019a004418f810702ae38cc174804b0b71055e0668227128201ec4a84107966e041c03d8b62820f00740088a7702ae270a008c10700222cdc1078f4b024d065e87e80cc808f09540e34011851a004400e81070f86049a008c107051a040407082ab0b3a0474193860f06d20dbc3ac8cc52062045418583790b7e011c2c4839f0c3e00443308683184e2eb40cb860c83eb0bbc0fa838c855703841a288a2851b295400e827d020e232c4ed89a0837f0d14070410783e6083c55c8b3714ee041c1558b0f19e60c4409f81bf05190aae53b830907e60d6c8238e8912bd08f611e8120854f497c125429f84c20912146cb37256a00d47a9423d83ee228a11bcef51caa13a477840f388da10a494f80f301ae0c0c14a826a840300ec6fb4013846e004a0fdce07019907be76d80931db9078683684a283bf043c13c4183803a060a0dfc0331572044c0df818914ee041c3508a251bbe38dc4e141cd999a03320c9ca770326041c8d1900d036d06ee4758ab913b629da0d2cbf5016502ee28d83bd04c2363c05d41a19146047452a4183a20e270a0acc1590a6d05be00e898082b328f4519414d836e05ac12584a3047a42e208fc1cd0c1d040600e81f881fb17740f740b3801a053400e80fd001a040400680b3003a0534019811f1b1e16b47008ce502dd02ce00681f30165055e0198310829f46ac101414d801a18645cc8363003a07e40198311025f) (ReplayFast.packedGroup 6 0x128c7bc81b700a21114844816e801300ac6d58099001202242364099818a00bc01881e901da0304061810700de00740158019033a052404c80b8801302ac09280a900f236ac017812107ee048c03780d30056002424440d3825e28f2055c12f01b500260188079011204bc09c802f07ee36ac2e785d50ba2050c05580d30a6e0024091806f04ea09bc2ae40ab806201e4044846b005e0fdc06b802701b209642e885d5006201e409781391b560064054812300de0df413a8277026a087c3c98edb0096029408a809f1e210226017803107ee01e406b8dab254e11d406180f1011204e4086408988ea03b401792a702ae4a7c3028127011205047ab80ab03321b9c08740ab805e00640aa80ab04810436083812300dd035e22c845701aa035c0178027003204340cd812504b64b5a0cdc0d50062057c06a80d71b5604340918094833311d494f82e6807f022c01a81108013002401f40f9801203e20bac0090545000e0ba800281e7002407941238012048a0cbc009146906560048218832707b400141478012051a0c7c34f000506268d38002830b1bb400141838012063a0c0d137000505f600484c482e300243d8416f8012090a0acc009114d055e00492ce82a7002484540b9801202e20a7d2650005053600487ec827f0024353413ba20a000a09cc42f000504d660680028263135c001412f8c2a000a096c5f70005049e2f98002824b17bc00141218bda000a08fc0091545045e0048ab0822b002413e411180122a12086c00906fd04260048aa0820f00241c041058012206a081c00910410406004881881fb00244bd40fb801225fa07bc00912f103d6004881c81df002455940e18012279a06dc5fb000503460048aa6819b17e400140bb89aa000a059c4d1000502c60048836801f069c00740a980120dea053c1b703c20a6a052c1b901160ad200dc01b21d5028e1948915000617dc2ac81048123195c06091aa811f09bc002408181aa031406b8459012101de73b8d41012639d2026c51b2615005e001800903ca15f400b84d1033e01344bf897b009225e2026c00303ca134430a857d085e013404b834b1bd901360478003002e079426886152146013410b81b70066044425180ef0495013600184d1234e174c251819f179e000c1a78288802f000c23684d1002e000c23684d1236a15fc8d385d30946468c1dd9071001200c4026807712f60db4308900d0a0a0a2203bc78b215e26d2026c96b215e25a2019c47d0005003e001800f0afe15f40198a0113fe01244fe40338006003c00e857f0afa01340198b29001201dc13e40338012000c007801d0afa00cc026c00904fa258c4cf8e05133900ce040827c801f000c004827d001e46d40198843251e294a019c0090006003c00e91b5028a15f42bf827d006600344cd8049133900ce41e8049107d003e004827d003e07dc0ca801e801b045c0f88de48013002415f800280130034026801f024e00cc004800f009a0e1400f811d115502661c78d2501263472043ce951d26024c6a34075897e071a035c08b0f15017604587ca80130024006846c80a7041c02e8d568013000c0358003001201d495340098006185c0ea80030c2e0a641ca839905ae021c03a828f014617bc309827304da09dc8c8820317fa002404c824d00a502660658249036608c478d40098006185c1cc826d04e6184c1ca82d71712023400440878006185c0c0814280f7098469b400f8006003c25f801d001a411409d400d801a000a035c04d00d6003a006c075001901ce25f8f5280d702cc26d40558c02080c72180b701e202c2029c1c1088211b2026c06b00aa480c00186171812000c035800f09aa02dc35880a50406128424d805500a606c42468385212a11b4953834f0852342406d8e8b016a17dc02680731a8237947098e771cd2362473c8a8f01ee246413583a10c5a088c11540739d1601cc6988d2911b634ea039ca8f1ae601cc316862f0c56189403d8df91ace37ec3c38d2104a2377203dc6810c8e35ec6d88db304a2348203cc57f000501ae001806b0006003c02984d50362021c0da857f254e12a468480790bb20434745800303624a9c14b850d000606c403d929f030a11d203dc003001e135402980b50c2e30242bf8717072209b4456807a810f000c007805300aa13540a9808704060a92043c0030c2e021c1ca40919ff20a22043c717010d022685e846c810f000c0d8861708ea4a7c13240558006185c7b981b100aa11d438b839480d301a40be40558006003c02a84d519260a9203dc7f90ffa020c65340558006015400784d50c2e17642548f73029d0156001800f09aa185c02a8bfd1ee61aec1014055800615f400785f70c021284674849b00a6135430b8f73054a1aec043805500f5020e3e282270ff101560e2808300a9021e001800f09aa18042508ce9054a156c2fb849b00a6185c02682391ede05c203dc0030c2e077c438406f80de01ec6ae82671e1101ee13180931abd01be7828d5b04fe3c0a036d2a700d901a612e8093046d012e09e826322ad00c62be8002802f00440db857f08f10046001861523da0562001c01d0005002e130850d0525000e00b81f90016000c2a6801101c200c4214806f035606ec089859d064e0de418885b9040e28dc4518bfb070e0342018c0e103f200c4005801100f6))) (q (q (ReplayFast.packedGroup 6 0x9a41398d4d002600141608d591aae114c1998d4101ce073c0fe8d8d0045005e00980090666005c13b82031a8e355c6ac80cd04da114c0028065040a0b3c127903f1a82073c10e80df1a5211b4010c4410141005e00980090016058419980171ab23b547808e9902f205ec7178e0102a219647d0828b011d007e0098f9b068d005e03c80168033004c1998e251bee36bc0318e74802f002c00480bb0372005c02382b4802b004c1998e2f1c0239fc0318db88017004c02a800b0a9a00746848020801701e400586df10a6142c009801d003e0642005c0190026049400e851d003e009c00590c30041002e00a8025005202f406380c9019604dc7148d1b0015009e00484db0026007410b816b011a008200fc013003a0ab46a18217004100660e88b52802700240968019002600c400f8183026205dc03c92a700da23140858f5900fd004e00c815b005a1a4c0ae80d522fa002486f80cd23d22fdc00f8f45254e47b40b380b300260d9c17a8068803f0064004817923c1006603c8019003e00c400484bf004e00dc02581c7005638145ab4037804e002425f850b00f600dc8248a16804f002425f9045006e042200fc027003200e400f402780620064004801d0176009c05a846d019a0144026817521fe015401e404d80a201348248e0510b101463ff87fb210a1fda026c0f5020642140804027801202ec00c80271fde02dc0da82ad009a143473e404d801202ec0138fef003202dc0da82ad009a1434716404d8032002405d8027016e3fbc0da82ad02c614346ff40419c4e39dc0b18df8804f00240188d8d003a02ec745891500324a9c8508d0b00be29bc0138d4b0c16014a01ec1430fa500de03a80088057071c508401980623634004813101660074015804d0a46006401e8041016a026c6a880371cee033c08e800e8083007400480b3005648c201ec04d005600240598131003a026c7134019801204c4059801d00560134020809b0056002405981310a46389c72180711dba36c47bf803d003239dc0b181af03961ed401a84ec809b007400480b3026200ac0a280411bea1c5c1fc804c8083363400e8009026202cc0158041028a01366ea8df90a5e12dc6ff404180820db40ac80f902320452015c031001200ac0c180b3009a01e400e8131014604b474580b5029a078c0a583df238e4672026c0311b1a01e401880090056060c0598131025e14bc0288e8b00ba050c027804c80bb0024098802b00a23a2c03c805d10c2041478f87d080bb0024098801d0056014474580b5016601743e280af0fe50176004802b00a23a2c29780090262007405a80b3009a374c02e4051801200c401580790a5e060c0268051001202cc2d680a51a95014600481310166007487c8113025e02d4027814300ae021c05f8082809b389477384b71dd900ce00481311c860074129402b801204c472180b3003a06b4004813124c5009e0f78d4e802f07fc2cf92ae80232c2c2d38b06801300c400e801703024a9c2368d091b1a29bc0c98033004e00ac13080111dea4b642868008805700cc01580268013002404084748067005c0c092a714de123401982550e7500ce01980311b1a005c0c08b5d04c200447794033802e06049538a6f00f200c4019848d215e004477e850b0097071c5a94033a15e009e00b8181254e29bc01380110e76007a013c031002e06042368d09003a064c9538a6f25b2002423a845b0102143477e8f0104ae07fa00bc0270062005c9538a6f0096047c12b873a805700c46c6802a802f012c0138017006200cc85a8116809742bc00b40338a0a00ca017cef7014a3b9a013c0a900623634013804b005e013405b8050809b00bc078804d1e7606242e7845908e200c46c680270096014421e80e480a33b6c76683871ce901360188d8d004e04f48ab803304ae12b413081470c2100be01781331f9200cc953402f804e455c017930723d200cc41d402fa2ae00c46c6813d04fe12c495f8d38804f0ba42dd8017802e342c013804d005e00441b68ee0809b00bc03c8031143628840358a00805f005c9538d0b004e00c4026910b00a228840178a1480a34a9c537836d012900be12b802b84c23bca00bc031003a04bc06d85d3002e26ec5108307197600c400b8a21003a26ec03c8b67165e027c676808b1dd6398408983d9087e0714472401784c200c46c680170056009c1b680a91db900ae5008261013e3bca00bc12f01b6174c0188d8d004e01e425184a50a6e28f408980171436025c703826111fe3bcc0e987ff027604cc901807d04ea09dc15982c70279005e130812f01b6174c25180311b1a39dc779801702c205cc05b8d50802f04bc06d85d3003a00ac05a813b002d00ae09780db0ba600aa013c031003a03bc07080fb004e04bc06d8d8d0ba60984779809f022a00ae83584a4804f038401880ef1a164a9c0688027009a29bc130859a804f034408a8255032e3b8200ccee70d763542004c0f10011004604f8257003d00260048019005e009c898812504b604fc1a44009805e01e4004802b014e0044236402b818201e40048fc90056057c00e80c3020e0314017803103d211ac0288317053605a428c814d0129014603c8009005601bc03c818f00a101be06080c50a3e0274144824d0381014604e8079001203040618107018a00bc01881e900de) (ReplayFast.packedGroup 5 0x4c40a28df71bf2019c05b8d310a5e480c005846908d637fc6f28a8f1ace113c0e7826b01fe3a2c15e894700be3eba00dc01d001204c40098185028a01e404586f70076390c13b827504de001c002400d803a00240008131002606140a2800f00f2006c027808b006a00fc45f800d1321006e0048001002601e40c283d9003a04c40a280311bee104c7778c5b01363b9a008c00f000204bc03c8031001212fc2d6801b0042022c011802719a2050c80d80110b3e106a013c013030a04bc01983d90406050a011c013030a04bc6728eef02860f62010c001025e004c01885ad001e01e40c28009026200740dc8ce502860f64777804f006a046c57f8e0104c2016a00dc013030a04bc00e834b19ca050c1ec8eef0116125a007c013000201e40188185003a003c4cd899f00920822007c00f000204bc0098031030a01e42d682b519ca050c1ec8eef003616dc594401b878a012455e400f802600040c2811500620024098800f107e210c12387ca801f004c000818500f200c4007801b127a24ec024893e8037004c00080790062061400b80210036363490282008037004c1018079006206140048131024a007400d40218002005c011801300f200c40c28009004209b4058817102fa00141fc80270422054c1a340279bde38046fc82270ace2c92011c013001204c4092851d00f200c400e805723b236341004021802e09e410a818c802f00240988e4304ee09d4137818d000a007c0488006801f004c000818500f200c400481310042008c721827704ea04a4007823516520a8449f400f8226004c0c2800f022a00c40048131002e058c01382eb1c423b3c76581bd118d009e0898013030a0024098801d0f5624f40de82611d960102011c001002600c40c28023127a36341308d50804700040138013030a045403c803105d63534139826d016205f46a383f90046089c5924027802601e40188185003a08d4594893f1aa2089c1fb80451a8d00860098031030a045403c8009097e05b40b28017046a2cbc5948569097a0e2a00bc013030a04542e59177120d00060188000800f004c1998df31ace001c6f7400b80e235cc071843f00ed000601380090016005c066800102c2363423690a1254e29bc02f8029015a00b4010802a805b010c030807101e6246481b8077005a389c77a8ecf03b208fa016c0931dda12dc712402b9b5e024c6d84029801203340008028804f002400b80cd0002009c014c2130141009e004800b2142017c23684291b1a05dc00b807100f2033405d807704024a8431786250c8e00bc0008093004236ba00bd26d0b5a005a012c1950d29005e00b8275002e)) (q (ReplayFast.packedGroup 4 0x7400480010262004c0c2814500f200c41998413059e08046b38d311bde0bd406e89c5029e48c200ac003000e007400480010262004c0c28145001a049428e80790062476402285a90023080420980e8800f007400480010262004c0c28145001a00c4721827704ea09bc00280070f56104c17c40038026000403c8031000609bc0198015068e00940084015801204c472180911d96070a008c013000206140188009026201e4137827504ee390c0068125003a0d1c00f818b031a05fc009800100f200c40c28019014a0052001c00f0006022c1dd8079006216b40dc8d591b1a02b2001c013001a003c00480010262049428e80790022006c00180210046167c01480270522046c76081e30502217a014c0310b59009e0048131003a3bbc48a8e00804700040048131001e00c403c800d0006008425f847b092a2172010ce07044e046c02c4003801204c425f8f830005006e008803100f2007400d80fd12e20d144dc401b803a167c3c580f7233225ba008c001006200340078079003a00444da878b137500460048131003a0044001811b11e10046004813102560214430400d852a003c009800100f200c40c2800902620074008800d0b2a363400d800b0dee1e2c441400b8002003c0098031001a00246c6801b030a01e42a88429003a) (q (ReplayFast.packedGroup 3 0xbac00b80e902fa3b3a005c009000e003c25f80350931001e00780130012000403c818500060074098800700e60022003c04f011600d491440058002004c03c818500060f6400780311bee022c01a8af51602167c0c38e00800700c42d6801d001200040988013030a00c403c800f000600540a28007000a09a41368df31bde00446c68d6704020a7421e800a802b1bdc03588828023363421f8200800b000c003801d001200040988013030a051400681250a3a01e401880051e6a09e405880eb07f21b440084005802600140018007003a00240008131030a05140068031002a09e4058817107f200641388e008033) (ReplayFast.packedGroup 2 0x13000206140048131003a00c403c800f001a000c1ec8007000a3fc41fb800b0022022c7738015045e24ca00ac009006212fc00e8e07053e264a008c00b0002004c0188009030a00740988007000a3fc41fb807900060f640068aff02222c04498859f04c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31654 : (runProg 6 (evenMask 217) (s31654,get4 s31654 0) p31654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h92 h93 h94 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s31654 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4811 u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z784,(R Z5470 u120 120),Z784,Z784⟩,⟨Z1827,Z6178,Z1827,Z1827⟩,⟨(R u126 Z3197 126),(R (R Z7136 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z194,Z4946,Z194,Z194⟩,⟨Z1032,(R (R Z5596 u60 60) u100 100),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z6416,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3521,(R Z7457 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z415 65),(R Z5220 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),(R Z5740 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2346 u110 110),Z6628,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z4111 u120 120),(R (R Z7767 u28 28) u92 92),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5350 u60 60),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R Z1604 u127 127),Z5968,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z6925,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4835 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z5500 u120 120),Z864,Z864⟩,⟨(R Z1920 u117 117),Z6240,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3319,(R (R Z7238 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z290,(R Z4973 u93 93),Z290,Z290⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5632,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2177,Z6468,Z2177,Z2177⟩,⟨Z3645,(R (R Z7578 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z462,(R Z5247 u100 100),Z462,Z462⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5771 u120 120),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6716 u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4263⟩,⟨⟨(R Z649 u93 93),(R Z5380 u60 60),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1672 1),Z6002,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2831,Z6976,Z2831,Z2831⟩,(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4864 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5530 u60 60) u93 93) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1966 104),(R Z6308 u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3380,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z320 71),(R Z5010 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5665 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2243 43),Z6520,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3976,(R (R Z7651 u28 28) u92 92),Z3976,Z3976⟩⟩,⟨⟨Z487,(R Z5275 u60 60),Z487,Z487⟩,⟨Z1384,Z5823,Z1384,Z1384⟩,⟨(R u57 Z2518 57),(R (R (R Z6783 u28 28) u80 80) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5413 u60 60) u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1724,Z6058,Z1724,Z1724⟩,⟨(R u57 Z2947 57),Z7006,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4749 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4891 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5566 u93 93),Z958,Z958⟩,⟨(R u71 Z2019 71),Z6366,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3446,Z7379,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z337 7),(R Z5045 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R Z5694 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z6560 u28 28) u92 92),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z4030,(R (R Z7737 u28 28) u92 92),Z4030,Z4030⟩⟩,⟨⟨Z546,(R Z5315 u100 100),Z546,Z546⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5848 u60 60) u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2611,Z6853,Z2611,Z2611⟩,Z4447⟩,⟨⟨(R u71 Z746 71),Z5437,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u100 100),Z6114,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2963 121),Z7060,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4820 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5483,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z6192,Z1879,Z1879⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7149,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4952 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z5610,Z1049,Z1049⟩,⟨(R u121 Z2128 121),Z6428,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3546,(R (R Z7502 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z424 65),(R Z5227 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5745 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2404 63),Z6644,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R Z4199 u93 93),Z7778,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨Z599,(R Z5358 u100 100),Z599,Z599⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5976,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z6936 u28 28) u80 80) u92 92),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4843 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,(R Z5511 u93 93),Z884,Z884⟩,⟨Z1924,(R (R Z6256 u28 28) u92 92),Z1924,Z1924⟩,⟨Z3325,(R (R Z7251 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z294,Z4983,Z294,Z294⟩,⟨Z1108,(R Z5636 u60 60),Z1108,Z1108⟩,⟨(R Z2187 u110 110),Z6482,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3665,(R (R Z7591 u28 28) u92 92),Z3665,Z3665⟩⟩,⟨⟨Z473,(R Z5252 u100 100),Z473,Z473⟩,⟨Z1322,(R Z5776 u120 120),Z1322,Z1322⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6721 u28 28) u92 92),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4283⟩,⟨⟨Z653,(R Z5395 u60 60),Z653,Z653⟩,⟨(R u65 Z1692 65),Z6014,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2839 63),(R (R Z6982 u28 28) u92 92),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4724 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R (R Z5540 u60 60) u93 93),Z915,Z915⟩,⟨(R u7 Z1990 7),(R Z6318 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3386,(R (R Z7322 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z325 71),(R Z5018 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z5669 u100 100) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2249 43),Z6532,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3992,Z7659,Z3992,Z3992⟩⟩,⟨⟨Z491,(R Z5289 u120 120),Z491,Z491⟩,⟨(R Z1389 u92 92),(R Z5828 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2548 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5421 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,Z6068,Z1736,Z1736⟩,⟨(R u121 Z2951 121),Z7021,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4898 u117 117) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5572 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 Z2058 104),Z6376,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3471,(R (R (R Z7401 u28 28) u80 80) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5052 u60 60) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z5699 u100 100) u120 120),Z1182,Z1182⟩,⟨Z2310,Z6572,Z2310,Z2310⟩,⟨(R Z4044 u60 60),(R (R Z7742 u28 28) u92 92),(R Z4044 u60 60),(R Z4044 u60 60)⟩⟩,⟨⟨Z553,Z5322,Z553,Z553⟩,⟨(R u63 Z1557 63),(R Z5855 u60 60),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z6892,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,(R Z4459 u120 120)⟩,⟨⟨(R Z754 u80 80),(R Z5441 u60 60),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1771,Z6126,Z1771,Z1771⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7074 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4796 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4824 u60 60) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5488,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6200,Z1894,Z1894⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7178 u28 28) u92 92),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4958,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5614 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6440,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3609,(R (R Z7522 u28 28) u92 92),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5232 u93 93) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),Z5761,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6664,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z4227,Z7793,Z4227,Z4227⟩⟩,⟨⟨Z620,Z5367,Z620,Z620⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5984,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u126 Z2815 126),(R (R Z6949 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4847 u60 60) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z894 84),(R Z5516 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1951 104),Z6268,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3353,Z7258,Z3353,Z3353⟩⟩,⟨⟨Z298,(R Z4992 u100 100),Z298,Z298⟩,⟨Z1121,(R Z5643 u117 117),Z1121,Z1121⟩,⟨(R u43 Z2198 43),(R (R Z6496 u28 28) u92 92),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3821,Z7597,Z3821,Z3821⟩⟩,⟨⟨Z479,Z5262,Z479,Z479⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5781 u60 60),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2486,(R (R Z6738 u28 28) u92 92),Z2486,Z2486⟩,(R Z4303 u120 120)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5401 u60 60),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u65 Z1700 65),Z6028,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6994 u28 28) u92 92),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4738⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4881 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z5546 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6340 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3415,(R (R Z7353 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z329 71),Z5031,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z5684 u100 100) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2280,(R (R Z6540 u28 28) u92 92),Z2280,Z2280⟩,⟨Z4010,(R (R Z7691 u28 28) u92 92),Z4010,Z4010⟩⟩,⟨⟨Z514,(R Z5296 u60 60),Z514,Z514⟩,⟨Z1393,(R (R Z5835 u60 60) u120 120),Z1393,Z1393⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z6841 u28 28) u92 92),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u7 Z716 7),(R Z5426 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨(R u121 Z2955 121),Z7035,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4778⟩⟩,⟨⟨⟨Z141,(R Z4925 u100 100),Z141,Z141⟩,⟨(R u84 Z1008 84),(R (R Z5578 u93 93) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),Z6390,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨Z3491,(R Z7443 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5205 u120 120),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1203 u20 20),(R (R (R Z5705 u60 60) u100 100) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6588,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨(R Z4068 u93 93),(R (R Z7748 u28 28) u92 92),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z561,(R Z5335 u93 93),Z561,Z561⟩,⟨(R u63 Z1563 63),(R (R Z5863 u117 117) u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u116 Z2647 116),Z6906,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4490 u100 100)⟩,⟨⟨Z770,(R (R Z5451 u100 100) u120 120),Z770,Z770⟩,⟨Z1788,Z6136,Z1788,Z1788⟩,⟨(R u121 Z3059 121),(R (R Z7097 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4801 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5495 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z6212,Z1899,Z1899⟩,⟨(R u126 Z3306 126),(R (R Z7205 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z269,(R Z4963 u120 120),Z269,Z269⟩,⟨Z1079,Z5627,Z1079,Z1079⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6456 u28 28) u92 92),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3635,(R (R Z7530 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z453,Z5239,Z453,Z453⟩,⟨(R u121 Z1276 121),(R Z5765 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2449 u107 107),Z6706,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4239 u117 117)⟩,⟨⟨Z629,Z5375,Z629,Z629⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R Z5992 u28 28) u92 92),(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨Z2825,Z6968,Z2825,Z2825⟩,(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R (R Z5525 u93 93) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1957,(R Z6294 u80 80),Z1957,Z1957⟩,⟨Z3373,Z7269,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4999 u100 100) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R (R Z5650 u60 60) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z6506,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3868,(R (R Z7645 u28 28) u92 92),Z3868,Z3868⟩⟩,⟨⟨Z483,Z5270,Z483,Z483⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z5817,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z2507,(R Z6749 u80 80),Z2507,Z2507⟩,Z4320⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5408 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1706,Z6046,Z1706,Z1706⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z7000 u28 28) u92 92),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4886 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),(R Z5561 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6358,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3428,(R (R Z7358 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z333 71),Z5037,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R Z5689 u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z6548 u28 28) u92 92),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z4022,Z7729,Z4022,Z4022⟩⟩,⟨⟨(R Z541 u107 107),(R Z5304 u120 120),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1464,(R Z5841 u60 60),Z1464,Z1464⟩,⟨(R u116 Z2589 116),(R (R Z6847 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4413 u60 60) u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z5431 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),Z6100,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2959 121),Z7047,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4784⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4937,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5588 u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,⟨Z3503,(R (R (R Z7447 u28 28) u80 80) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z392 1),(R Z5210 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),(R Z5715 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2339,Z6604,Z2339,Z2339⟩,⟨Z4083,(R (R Z7755 u28 28) u92 92),Z4083,Z4083⟩⟩,⟨⟨Z581,Z5346,Z581,Z581⟩,⟨Z1585,Z5954,Z1585,Z1585⟩,⟨(R u116 Z2694 116),Z6920,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4502 u100 100) u120 120)⟩,⟨⟨Z777,(R Z5462 u60 60),Z777,Z777⟩,⟨(R (R Z1816 u100 100) u107 107),Z6160,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 Z3114 116),(R (R Z7130 u28 28) u92 92),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4813 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5471 u60 60),Z811,Z811⟩,⟨Z1833,Z6180,Z1833,Z1833⟩,⟨(R u126 Z3200 126),Z7142,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4947,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5598,Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z6418,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3524,(R Z7465 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z418 65),(R Z5222 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u120 120),(R Z5741 u60 60),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2347,Z6632,Z2347,Z2347⟩,⟨(R Z4116 u60 60),Z7769,(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨(R Z596 u92 92),(R Z5353 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5970 u80 80),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2731,Z6926,Z2731,Z2731⟩,Z4623⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4838 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,(R (R Z5504 u60 60) u117 117),Z869,Z869⟩,⟨(R Z1921 u117 117),Z6244,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3320,(R (R Z7248 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z291,(R (R Z4977 u60 60) u93 93),Z291,Z291⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5633,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2183 u110 110),Z6472,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3649,(R (R Z7588 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨Z469,(R Z5248 u100 100),Z469,Z469⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5772 u60 60),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2454,Z6717,Z2454,Z2454⟩,Z4271⟩,⟨⟨(R Z650 u93 93),Z5390,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1677 1),Z6004,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2832,Z6978,Z2832,Z2832⟩,(R (R Z4715 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4865 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R Z5532 u93 93),Z908,Z908⟩,⟨Z1969,(R (R (R Z6310 u28 28) u80 80) u92 92),Z1969,Z1969⟩,⟨Z3382,(R Z7298 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z321 71),Z5013,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5666 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2244 43),Z6522,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3983,Z7652,Z3983,Z3983⟩⟩,⟨⟨Z488,Z5285,Z488,Z488⟩,⟨Z1386,(R Z5824 u117 117),Z1386,Z1386⟩,⟨(R u121 Z2541 121),Z6794,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4384 u93 93)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5415 u60 60) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1726,Z6060,Z1726,Z1726⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z7008,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,Z4768⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4892 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z5567 u93 93),Z969,Z969⟩,⟨(R u71 Z2021 71),Z6368,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3449,Z7380,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z339 7),(R Z5047 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z5695 u100 100) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2294 u100 100),(R (R Z6566 u28 28) u92 92),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R Z4036 u117 117),(R (R Z7738 u28 28) u92 92),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩,⟨⟨Z547,Z5317,Z547,Z547⟩,⟨Z1553,(R (R Z5850 u60 60) u120 120),Z1553,Z1553⟩,⟨Z2613,Z6866,Z2613,Z2613⟩,(R Z4453 u117 117)⟩,⟨⟨(R u71 Z748 71),Z5438,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6116,Z1765,Z1765⟩,⟨(R u121 Z2964 121),Z7061,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4821 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z5484 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1885,(R (R Z6194 u28 28) u92 92),Z1885,Z1885⟩,⟨(R u63 Z3231 63),Z7154,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4953,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u93 93),Z5611,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2131 u107 107),Z6434,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3547,Z7508,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z427 65),(R Z5229 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R (R Z5747 u117 117) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6652,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z4203,Z7779,Z4203,Z4203⟩⟩,⟨⟨Z602,(R (R Z5360 u100 100) u120 120),Z602,Z602⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5978,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6937 u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4844 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R Z5513 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1931,Z6260,Z1931,Z1931⟩,⟨Z3326,(R (R Z7253 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z295,Z4984,Z295,Z295⟩,⟨Z1112,Z5638,Z1112,Z1112⟩,⟨(R Z2188 u110 110),Z6484,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3666,(R (R Z7593 u28 28) u92 92),Z3666,Z3666⟩⟩,⟨⟨Z476,(R Z5253 u100 100),Z476,Z476⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5777 u60 60),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6731,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4291⟩,⟨⟨Z654,Z5397,Z654,Z654⟩,⟨(R u65 Z1694 65),Z6016,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2848,Z6988,Z2848,Z2848⟩,Z4734⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5543 u93 93),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z6320 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3388,Z7329,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z326 71),(R Z5019 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5670 u60 60) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2251 43),(R (R Z6534 u28 28) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3996 u93 93),(R (R Z7688 u28 28) u92 92),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z492,(R Z5290 u60 60),Z492,Z492⟩,⟨(R Z1390 u92 92),(R Z5829 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2556 u117 117),Z6818,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4396 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5423 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z6070,Z1743,Z1743⟩,⟨(R u121 Z2952 121),Z7024,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4774⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4899 u60 60) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z5574 u93 93) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z2071 104),Z6378,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3472,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5054 u60 60) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R (R Z5700 u60 60) u100 100),Z1197,Z1197⟩,⟨Z2313,Z6576,Z2313,Z2313⟩,⟨Z4055,(R (R Z7744 u28 28) u92 92),Z4055,Z4055⟩⟩,⟨⟨Z555,(R Z5324 u120 120),Z555,Z555⟩,⟨Z1558,(R (R Z5857 u117 117) u120 120),Z1558,Z1558⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),Z6894,(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,(R Z4464 u60 60)⟩,⟨⟨Z759,(R Z5448 u100 100),Z759,Z759⟩,⟨(R u43 Z1773 43),Z6128,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7075 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4797 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4826 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z5489,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z6204,Z1895,Z1895⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R Z7192 u28 28) u80 80) u92 92),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z247,Z4960,Z247,Z247⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5615 u60 60),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6448,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3610,(R (R Z7523 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨Z440,(R (R Z5233 u60 60) u93 93),Z440,Z440⟩,⟨(R u121 Z1265 121),Z5762,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2429,Z6672,Z2429,Z2429⟩,⟨Z4231,Z7795,Z4231,Z4231⟩⟩,⟨⟨Z621,Z5368,Z621,Z621⟩,⟨(R (R Z1654 u92 92) u94 94),Z5986,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u126 Z2816 126),Z6955,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z35,Z4849,Z35,Z35⟩,⟨Z897,(R (R Z5517 u93 93) u117 117),Z897,Z897⟩,⟨(R u104 Z1953 104),Z6272,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3355,Z7261,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z304 7),(R Z4994 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),(R Z5644 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u43 Z2200 43),Z6500,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3823,(R (R Z7633 u28 28) u92 92),Z3823,Z3823⟩⟩,⟨⟨Z480,Z5263,Z480,Z480⟩,⟨Z1341,(R (R Z5783 u117 117) u120 120),Z1341,Z1341⟩,⟨(R u104 Z2488 104),Z6741,(R u104 Z2488 104),(R u104 Z2488 104)⟩,(R Z4315 u93 93)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5403,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),Z6036,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6995 u28 28) u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R (R Z5548 u93 93) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6348 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3422,(R (R Z7354 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z330 71),(R Z5032 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z5685 u60 60) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2281,(R (R Z6542 u28 28) u92 92),Z2281,Z2281⟩,⟨Z4011,(R (R Z7693 u28 28) u92 92),Z4011,Z4011⟩⟩,⟨⟨Z522,(R Z5300 u120 120),Z522,Z522⟩,⟨Z1458,Z5838,Z1458,Z1458⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z6842 u28 28) u92 92),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R Z5427 u93 93) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z6086,Z1756,Z1756⟩,⟨(R u121 Z2956 121),Z7037,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4779⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4927,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6392,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3498,(R (R (R Z7444 u28 28) u80 80) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5206 u60 60),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1205 u20 20),Z5709,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6592,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z4071,(R (R Z7750 u28 28) u92 92),Z4071,Z4071⟩⟩,⟨⟨Z564,(R (R Z5338 u60 60) u93 93),Z564,Z564⟩,⟨(R u63 Z1566 63),(R (R Z5864 u60 60) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u116 Z2649 116),(R (R Z6907 u28 28) u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4492 u100 100)⟩,⟨⟨Z771,(R (R Z5452 u60 60) u100 100),Z771,Z771⟩,⟨(R (R Z1813 u100 100) u107 107),Z6138,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 Z3102 116),(R (R Z7118 u28 28) u92 92),(R u116 Z3102 116),(R u116 Z3102 116)⟩,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5496 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z6224,Z1902,Z1902⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7217 u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z270,(R Z4964 u60 60),Z270,Z270⟩,⟨Z1082,(R Z5628 u117 117),Z1082,Z1082⟩,⟨Z2164,Z6460,Z2164,Z2164⟩,⟨Z3641,Z7531,Z3641,Z3641⟩⟩,⟨⟨Z456,Z5241,Z456,Z456⟩,⟨(R u121 Z1277 121),(R Z5766 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6708,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R Z4240 u117 117)⟩,⟨⟨Z632,Z5376,Z632,Z632⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨Z2826,(R (R Z6972 u28 28) u92 92),Z2826,Z2826⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R (R Z5526 u93 93) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1960,(R Z6296 u80 80),Z1960,Z1960⟩,⟨Z3375,Z7274,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5000 u60 60) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R Z5658 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z6508,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3895,(R (R Z7646 u28 28) u92 92),Z3895,Z3895⟩⟩,⟨⟨Z484,Z5271,Z484,Z484⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z5818,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u57 Z2509 57),(R (R Z6754 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4322 u100 100)⟩,⟨⟨Z683,(R Z5409 u120 120),Z683,Z683⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),Z7001,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4887 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R (R Z5562 u93 93) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6360,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3441,(R (R Z7359 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨Z334,(R Z5038 u117 117),Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5690 u100 100) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z6554 u28 28) u92 92),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z4024,(R (R Z7733 u28 28) u92 92),Z4024,Z4024⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z5307 u117 117) u120 120),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5843 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2598 116),Z6848,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4416 u60 60) u93 93)⟩,⟨⟨(R u7 Z725 7),Z5433,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),Z6104,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2960 121),Z7049,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4786⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4939,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1023,(R Z5592 u100 100),Z1023,Z1023⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6408,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3505,(R (R (R Z7449 u28 28) u80 80) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),Z5212,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),(R Z5730 u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2342 u110 110),Z6614,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z4092,(R (R Z7756 u28 28) u92 92),Z4092,Z4092⟩⟩,⟨⟨Z587,Z5347,Z587,Z587⟩,⟨(R (R Z1601 u93 93) u127 127),Z5956,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6922 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R Z4506 u60 60) u100 100)⟩,⟨⟨Z779,Z5465,Z779,Z779⟩,⟨(R Z1817 u107 107),Z6168,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z3120 u92 92),(R (R Z7131 u28 28) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4814 u93 93) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5481,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z6184,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨(R u126 Z3201 126),Z7145,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4949 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5602,Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z6420,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3525,(R Z7471 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5223 u93 93) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5743 u117 117),Z1235,Z1235⟩,⟨Z2401,Z6638,Z2401,Z2401⟩,⟨Z4191,Z7772,Z4191,Z4191⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5356 u100 100),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1606,(R Z5972 u80 80),Z1606,Z1606⟩,⟨Z2735,Z6929,Z2735,Z2735⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4839 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z873,(R (R Z5506 u60 60) u120 120),Z873,Z873⟩,⟨(R Z1922 u117 117),Z6248,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3322,(R (R Z7249 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z292,(R Z4979 u100 100),Z292,Z292⟩,⟨Z1103,(R Z5634 u117 117),Z1103,Z1103⟩,⟨(R Z2185 u110 110),Z6478,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3661,(R (R Z7589 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨Z470,(R Z5250 u100 100),Z470,Z470⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5774,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2461,Z6719,Z2461,Z2461⟩,Z4274⟩,⟨⟨(R Z651 u93 93),Z5392,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1678 1),Z6006,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2833 63),Z6979,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4716 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4866 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R Z5536 u93 93),Z909,Z909⟩,⟨(R Z1975 u110 110),(R (R (R Z6312 u28 28) u80 80) u92 92),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3384,(R Z7299 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z322 71),Z5015,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5667 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2246 43),Z6524,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3984,Z7654,Z3984,Z3984⟩⟩,⟨⟨Z489,Z5287,Z489,Z489⟩,⟨Z1387,(R Z5825 u120 120),Z1387,Z1387⟩,⟨(R u121 Z2542 121),Z6795,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4390 u93 93)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5418 u93 93),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1729,(R (R Z6062 u28 28) u92 92),Z1729,Z1729⟩,⟨(R u121 Z2949 121),Z7016,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4769⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4894 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5569 u93 93) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2022 71),Z6370,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3469,Z7392,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z340 7),(R Z5048 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5696 u60 60) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R (R Z6568 u28 28) u92 92),Z2295,Z2295⟩,⟨(R Z4038 u120 120),(R (R Z7740 u28 28) u92 92),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩,⟨⟨Z548,Z5319,Z548,Z548⟩,⟨Z1554,(R Z5853 u117 117),Z1554,Z1554⟩,⟨Z2629,Z6878,Z2629,Z2629⟩,(R Z4455 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5439 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z1767 43),Z6120,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7072 u28 28) u80 80) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4822 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5485 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R (R Z6196 u28 28) u92 92),Z1888,Z1888⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z7155,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u117 117),Z5612,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2136,Z6436,Z2136,Z2136⟩,⟨Z3548,(R (R Z7512 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z428 65),(R Z5230 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R (R Z5748 u60 60) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6658,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z4216,Z7783,Z4216,Z4216⟩⟩,⟨⟨Z609,(R (R Z5361 u60 60) u100 100),Z609,Z609⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5980,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6938 u80 80),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4643 u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4845 u100 100) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z5514 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6264,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3351,(R (R Z7254 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z296,(R Z4987 u117 117),Z296,Z296⟩,⟨Z1114,(R Z5639 u117 117),Z1114,Z1114⟩,⟨(R u43 Z2194 43),Z6492,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3670,(R (R Z7594 u28 28) u92 92),Z3670,Z3670⟩⟩,⟨⟨Z477,(R (R Z5255 u100 100) u120 120),Z477,Z477⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5779 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6732,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4296⟩,⟨⟨Z657,Z5398,Z657,Z657⟩,⟨(R u65 Z1695 65),Z6020,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6992 u28 28) u92 92),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4736⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4879 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R Z5544 u93 93),Z928,Z928⟩,⟨(R u7 Z1993 7),(R Z6324 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3412,(R (R Z7333 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z327 71),Z5029,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5680 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,(R (R Z6536 u28 28) u92 92),Z2253,Z2253⟩,⟨(R Z4002 u100 100),(R (R Z7689 u28 28) u92 92),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨Z493,Z5292,Z493,Z493⟩,⟨(R Z1391 u92 92),(R (R Z5832 u117 117) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2560,(R (R Z6829 u28 28) u92 92),Z2560,Z2560⟩,(R Z4400 u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5424 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,Z6074,Z1744,Z1744⟩,⟨(R u121 Z2953 121),Z7026,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4901 u60 60) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5575 u60 60) u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u120 120),Z6380,(R (R u104 (R Z2077 u100 100) 104) u120 120),(R (R u104 (R Z2077 u100 100) 104) u120 120)⟩,⟨Z3488,(R Z7423 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5196 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1198,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1198,Z1198⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6580,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z4056,(R (R Z7745 u28 28) u92 92),Z4056,Z4056⟩⟩,⟨⟨Z557,(R Z5332 u93 93),Z557,Z557⟩,⟨(R u63 Z1560 63),(R (R Z5858 u60 60) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u116 Z2645 116),Z6903,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4473 u100 100)⟩,⟨⟨Z761,(R Z5449 u100 100),Z761,Z761⟩,⟨(R u43 Z1779 43),(R (R Z6130 u28 28) u92 92),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u121 Z3046 121),(R Z7078 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5491 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6206,Z1897,Z1897⟩,⟨(R u126 Z3302 126),Z7203,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z267,Z4961,Z267,Z267⟩,⟨Z1076,Z5625,Z1076,Z1076⟩,⟨(R (R Z2160 u58 58) u170 170),Z6452,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3613,(R (R Z7524 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z446,(R Z5235 u100 100),Z446,Z446⟩,⟨(R u121 Z1270 121),Z5763,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2431,Z6690,Z2431,Z2431⟩,⟨Z4232,Z7799,Z4232,Z4232⟩⟩,⟨⟨Z623,(R Z5371 u60 60),Z623,Z623⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),Z5988,(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u126 Z2818 126),(R (R Z6961 u28 28) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4853,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,(R (R Z5518 u93 93) u120 120),Z899,Z899⟩,⟨(R u104 Z1954 104),Z6284,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3357,Z7262,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z305 7),(R Z4996 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),(R (R Z5647 u117 117) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u43 Z2202 43),Z6502,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3854,Z7639,Z3854,Z3854⟩⟩,⟨⟨Z481,(R Z5266 u60 60),Z481,Z481⟩,⟨Z1353,(R (R Z5784 u60 60) u117 117),Z1353,Z1353⟩,⟨(R u104 Z2497 104),Z6744,(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5405 u120 120),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),Z6040,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6997 u28 28) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R (R Z5549 u60 60) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6352,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3425,(R (R Z7355 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z331 71),(R Z5033 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5687 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2284,(R (R Z6544 u28 28) u92 92),Z2284,Z2284⟩,⟨Z4019,(R (R Z7696 u28 28) u92 92),Z4019,Z4019⟩⟩,⟨⟨Z525,(R Z5301 u60 60),Z525,Z525⟩,⟨Z1459,(R Z5839 u117 117),Z1459,Z1459⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6844 u28 28) u92 92),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R Z5428 u93 93) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z6090,Z1757,Z1757⟩,⟨(R u121 Z2957 121),(R (R Z7043 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4781 u120 120)⟩⟩,⟨⟨⟨Z163,(R Z4934 u120 120),Z163,Z163⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5582 u60 60) u93 93) u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6400,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨Z3500,(R (R (R Z7445 u28 28) u80 80) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z387,(R Z5208 u93 93),Z387,Z387⟩,⟨Z1206,Z5712,Z1206,Z1206⟩,⟨Z2334,Z6600,Z2334,Z2334⟩,⟨Z4079,(R (R Z7751 u28 28) u92 92),Z4079,Z4079⟩⟩,⟨⟨Z574,(R Z5340 u100 100),Z574,Z574⟩,⟨Z1574,(R (R Z5866 u60 60) u120 120),Z1574,Z1574⟩,⟨Z2658,Z6911,Z2658,Z2658⟩,(R Z4494 u100 100)⟩,⟨⟨Z772,Z5454,Z772,Z772⟩,⟨(R Z1814 u100 100),Z6144,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3103,(R (R Z7128 u28 28) u92 92),Z3103,Z3103⟩,Z4805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z5497 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z6232,Z1908,Z1908⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩,⟨⟨Z288,(R Z4966 u93 93),Z288,Z288⟩,⟨Z1088,(R Z5629 u120 120),Z1088,Z1088⟩,⟨Z2166,Z6462,Z2166,Z2166⟩,⟨Z3642,Z7538,Z3642,Z3642⟩⟩,⟨⟨Z459,(R Z5243 u117 117),Z459,Z459⟩,⟨(R Z1282 u93 93),Z5769,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2451 u127 127),Z6713,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4243 u120 120)⟩,⟨⟨(R Z646 u93 93),Z5377,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),Z5996,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2827 63),Z6973,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1962 104),(R Z6300 u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3376,Z7275,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z318 71),Z5002,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5660 u100 100) u120 120),Z1129,Z1129⟩,⟨(R (R (R u43 Z2214 43) u59 59) u171 171),Z6512,(R (R (R u43 Z2214 43) u59 59) u171 171),(R (R (R u43 Z2214 43) u59 59) u171 171)⟩,⟨Z3898,(R (R Z7648 u28 28) u92 92),Z3898,Z3898⟩⟩,⟨⟨Z485,Z5272,Z485,Z485⟩,⟨Z1378,(R Z5820 u120 120),Z1378,Z1378⟩,⟨(R u57 Z2512 57),(R Z6764 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4364 u60 60)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5410 u60 60),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1718,Z6052,Z1718,Z1718⟩,⟨(R u57 Z2945 57),Z7002,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨Z87,Z4889,Z87,Z87⟩,⟨(R u84 Z948 84),(R (R Z5563 u93 93) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2016 71),(R (R Z6362 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3443,Z7367,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z335 7),(R Z5039 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5691 u60 60) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2291 u107 107),(R (R Z6556 u28 28) u92 92),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z4026,(R (R Z7734 u28 28) u92 92),Z4026,Z4026⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z5308 u60 60) u117 117),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5844 u120 120),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2599 116),Z6849,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u71 Z742 71),Z5435,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1761 u100 100),Z6108,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2961 121),(R (R Z7058 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4940 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1025,(R (R Z5594 u100 100) u117 117),Z1025,Z1025⟩,⟨(R u57 Z2089 57),(R (R Z6410 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3517,(R (R (R Z7450 u28 28) u80 80) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z404 1),(R Z5218 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1219 84),(R Z5736 u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2344 u110 110),Z6620,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z4107 u117 117),(R (R Z7763 u28 28) u92 92),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5348 u117 117),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5960,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6923,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4539 u117 117)⟩,⟨⟨Z780,Z5467,Z780,Z780⟩,⟨Z1820,Z6172,Z1820,Z1820⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7133 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4809 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4816 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z5482,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6188,Z1871,Z1871⟩,⟨(R u126 Z3204 126),Z7148,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4950 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z5606 u60 60),Z1047,Z1047⟩,⟨(R u121 Z2126 121),Z6424,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3545,(R (R Z7491 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z422 65),(R Z5225 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5744 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2402 43),Z6640,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z4195,Z7773,Z4195,Z4195⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z5357 u100 100),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1614,Z5974,Z1614,Z1614⟩,⟨Z2738,Z6931,Z2738,Z2738⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4842 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R (R Z5509 u93 93) u100 100),Z882,Z882⟩,⟨(R Z1923 u117 117),Z6252,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3323,(R (R Z7250 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z293,Z4981,Z293,Z293⟩,⟨Z1105,(R Z5635 u120 120),Z1105,Z1105⟩,⟨Z2186,Z6480,Z2186,Z2186⟩,⟨Z3663,(R (R Z7590 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨Z472,(R Z5251 u100 100),Z472,Z472⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5775 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6720,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4275⟩,⟨⟨Z652,(R Z5394 u120 120),Z652,Z652⟩,⟨(R u65 Z1689 65),Z6008,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2836 63),Z6981,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4723 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R Z5537 u93 93),Z910,Z910⟩,⟨Z1977,(R Z6316 u80 80),Z1977,Z1977⟩,⟨Z3385,(R Z7300 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z324 71),Z5016,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z5668 u100 100) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2247 43),Z6530,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3986,Z7656,Z3986,Z3986⟩⟩,⟨⟨Z490,(R Z5288 u117 117),Z490,Z490⟩,⟨(R Z1388 u92 92),(R Z5826 u60 60),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2547 121),(R (R Z6796 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4391 u93 93)⟩,⟨⟨Z705,(R (R Z5419 u93 93) u100 100),Z705,Z705⟩,⟨Z1734,(R (R Z6064 u28 28) u92 92),Z1734,Z1734⟩,⟨(R u121 Z2950 121),Z7019,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4896 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5570 u60 60) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2023 71),Z6374,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3470,Z7396,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5051 u117 117) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R (R Z5698 u100 100) u117 117),Z1177,Z1177⟩,⟨Z2306,Z6570,Z2306,Z2306⟩,⟨(R Z4042 u60 60),(R (R Z7741 u28 28) u92 92),(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩,⟨⟨Z551,Z5321,Z551,Z551⟩,⟨Z1555,(R Z5854 u120 120),Z1555,Z1555⟩,⟨Z2632,(R (R Z6891 u28 28) u92 92),Z2632,Z2632⟩,(R Z4456 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5440 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u43 Z1770 43),Z6124,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4823 u93 93) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5486 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6198,Z1893,Z1893⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7167,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4956,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5613 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2151,Z6438,Z2151,Z2151⟩,⟨Z3550,Z7518,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5231 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5750 u60 60) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6662,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z4224,Z7791,Z4224,Z4224⟩⟩,⟨⟨Z618,Z5363,Z618,Z618⟩,⟨Z1641,Z5982,Z1641,Z1641⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6939 u80 80),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4846 u100 100) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z5515 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6266,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3352,(R (R Z7256 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z297,(R Z4989 u60 60),Z297,Z297⟩,⟨Z1118,(R Z5641 u60 60),Z1118,Z1118⟩,⟨(R u43 Z2196 43),(R (R Z6494 u28 28) u92 92),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3756,(R (R Z7596 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨Z478,(R (R Z5256 u60 60) u100 100),Z478,Z478⟩,⟨(R Z1339 u94 94),(R Z5780 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u104 Z2485 104),(R Z6733 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4299 u117 117)⟩,⟨⟨Z663,(R Z5400 u120 120),Z663,Z663⟩,⟨(R u65 Z1698 65),Z6026,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6993 u28 28) u92 92),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4880 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R Z5545 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6328 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3413,(R (R Z7343 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z328 71),Z5030,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5681 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2257,(R (R Z6538 u28 28) u92 92),Z2257,Z2257⟩,⟨(R Z4003 u100 100),(R (R Z7690 u28 28) u92 92),(R Z4003 u100 100),(R Z4003 u100 100)⟩⟩,⟨⟨(R u43 Z503 43),Z5293,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1392 u92 92),(R (R Z5833 u60 60) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2570,(R (R Z6839 u28 28) u92 92),Z2570,Z2570⟩,(R Z4402 u93 93)⟩,⟨⟨(R u7 Z714 7),(R Z5425 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z6076,Z1746,Z1746⟩,⟨(R u121 Z2954 121),Z7031,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4777⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5577 u93 93) u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6386,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3489,(R Z7438 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z366 71),Z5198,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,(R (R (R Z5703 u60 60) u100 100) u117 117),Z1202,Z1202⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6586,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z4058,(R (R Z7747 u28 28) u92 92),Z4058,Z4058⟩⟩,⟨⟨Z559,(R Z5334 u93 93),Z559,Z559⟩,⟨(R u63 Z1562 63),(R (R Z5860 u60 60) u120 120),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2646 116),Z6905,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4474 u100 100)⟩,⟨⟨Z764,(R (R Z5450 u100 100) u117 117),Z764,Z764⟩,⟨(R u43 Z1782 43),(R (R Z6132 u28 28) u92 92),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u121 Z3048 121),(R (R Z7085 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5494,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z6208,Z1898,Z1898⟩,⟨(R u126 Z3303 126),Z7204,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z268,(R Z4962 u117 117),Z268,Z268⟩,⟨Z1077,Z5626,Z1077,Z1077⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6454 u28 28) u92 92),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3633,(R (R Z7527 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z452,Z5237,Z452,Z452⟩,⟨(R u121 Z1271 121),(R Z5764 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6698,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z4236,Z7800,Z4236,Z4236⟩⟩,⟨⟨Z625,Z5374,Z625,Z625⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5990 u28 28) u92 92),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6962,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4685 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4857 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R (R Z5519 u60 60) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1956,Z6292,Z1956,Z1956⟩,⟨Z3372,Z7265,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4998 u100 100) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),(R (R Z5648 u60 60) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u43 Z2207 43),Z6504,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3866,(R (R Z7643 u28 28) u92 92),Z3866,Z3866⟩⟩,⟨⟨Z482,Z5269,Z482,Z482⟩,⟨Z1358,(R (R Z5786 u60 60) u120 120),Z1358,Z1358⟩,⟨(R (R Z2503 u80 80) u110 110),Z6745,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z4319⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5406 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1704 65),(R Z6044 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z6998 u28 28) u92 92),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,Z4743⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4885 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R Z5560 u93 93),Z943,Z943⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6356,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3427,(R (R Z7356 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z332 71),(R Z5034 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5688 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2287,(R (R Z6546 u28 28) u92 92),Z2287,Z2287⟩,⟨Z4020,Z7699,Z4020,Z4020⟩⟩,⟨⟨Z540,(R Z5303 u117 117),Z540,Z540⟩,⟨Z1461,(R Z5840 u120 120),Z1461,Z1461⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z6845 u28 28) u92 92),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R Z5429 u60 60) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z6092,Z1758,Z1758⟩,⟨(R u121 Z2958 121),Z7046,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4782 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4935 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5584 u60 60) u93 93) u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),Z6404,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨Z3501,(R (R (R Z7446 u28 28) u80 80) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z389 1),Z5209,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),(R Z5714 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2336,Z6602,Z2336,Z2336⟩,⟨Z4082,(R (R Z7753 u28 28) u92 92),Z4082,Z4082⟩⟩,⟨⟨Z576,Z5344,Z576,Z576⟩,⟨Z1584,(R (R (R Z5869 u60 60) u117 117) u120 120),Z1584,Z1584⟩,⟨Z2665,Z6916,Z2665,Z2665⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨Z774,Z5459,Z774,Z774⟩,⟨(R (R Z1815 u100 100) u107 107),Z6148,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z3105 116),(R (R Z7129 u28 28) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4834 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5499 u117 117),Z859,Z859⟩,⟨Z1919,(R Z6236 u80 80),Z1919,Z1919⟩,⟨Z3318,(R (R Z7228 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z289,(R Z4971 u93 93),Z289,Z289⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5630 u60 60),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2171,Z6464,Z2171,Z2171⟩,⟨Z3644,(R (R Z7568 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z461,(R Z5245 u60 60),Z461,Z461⟩,⟨Z1288,(R Z5770 u117 117),Z1288,Z1288⟩,⟨(R (R Z2452 u107 107) u127 127),Z6715,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4248 u60 60)⟩,⟨⟨Z647,(R Z5379 u120 120),Z647,Z647⟩,⟨(R u1 Z1666 1),Z5998,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2830 63),Z6975,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4709 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1963 104),(R Z6304 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3378,Z7287,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z319 71),Z5006,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5661 u60 60) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨Z3974,(R (R Z7649 u28 28) u92 92),Z3974,Z3974⟩⟩,⟨⟨Z486,(R Z5274 u120 120),Z486,Z486⟩,⟨Z1379,(R Z5821 u60 60),Z1379,Z1379⟩,⟨(R u57 Z2515 57),(R (R Z6769 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4371 u93 93)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5412 u117 117) u120 120),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1723,Z6056,Z1723,Z1723⟩,⟨(R u57 Z2946 57),Z7003,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4748 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4890 u117 117),Z88,Z88⟩,⟨(R u84 Z952 84),(R (R Z5564 u60 60) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2018 71),(R (R Z6364 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3445,Z7370,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z336 7),(R Z5040 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z5693 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z6558 u28 28) u92 92),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z4028,(R (R Z7735 u28 28) u92 92),Z4028,Z4028⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5310 u60 60) u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5847 u117 117) u120 120),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2602 116),Z6852,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4443⟩,⟨⟨(R u71 Z745 71),Z5436,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1762 u100 100),(R Z6112 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2962 121),Z7059,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4789⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4944,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1027,(R (R Z5595 u100 100) u120 120),Z1027,Z1027⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z6412 u28 28) u92 92),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3519,(R (R (R Z7452 u28 28) u80 80) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z405 1),(R Z5219 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1220 84),Z5738,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2345 u110 110),Z6626,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z4108 u117 117),(R (R Z7765 u28 28) u92 92),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R Z594 u80 80),(R Z5349 u120 120),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5964,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6924,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4543 u120 120)⟩,⟨⟨Z783,Z5468,Z783,Z783⟩,⟨Z1822,(R Z6176 u80 80),Z1822,Z1822⟩,⟨(R u126 Z3195 126),(R (R Z7134 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4810 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31654 ok31654)
