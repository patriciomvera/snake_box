import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s22377 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 112161729380396) (lf 286739) (lf 286739)) (node (lf 837765199746654346) (lf 1130514568150859812) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53332287348821) (lf 7969786163542802956324) (lf 53332287348821) (lf 53332287348821)) (lf 3473729)) (node (node (lf 1302663) (lf 126457260490810) (lf 1302663) (lf 1302663)) (node (lf 2031801) (lf 6272559594774731063308) (lf 2031801) (lf 2031801)) (lf 123709622460577) (lf 3473789)) (node (node (lf 120407060603027) (lf 119852807929940) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 828750302298767380) (lf 13356277955) (lf 13356277955)) (lf 860209) (lf 1008908580172857402)) (node (node (lf 106113677893777) (lf 134702523580428) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388921925) (lf 882806692101259286) (lf 44535388921925) (lf 44535388921925)) (lf 9445858999802391134396) (lf 126459139121252))) (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 138001058709546) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232909840411) (lf 7305703377987562766374) (lf 52232909840411) (lf 52232909840411)) (lf 3391829)) (node (node (lf 12013707411) (lf 12885606464) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 7010456379322219577356) (lf 12685107373) (lf 12685107373)) (lf 107598678076773038304280644) (lf 109961632899100)) (node (node (lf 1279038238836817932) (lf 1117018059967332436) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 7010510426915794632724) (lf 112713432342661) (lf 112713432342661)) (lf 2023603) (lf 13422911572)) (node (node (lf 11476967587) (lf 1130525562193559572) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132676) (lf 6125039693076896153626) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3178765) (lf 1116978477548339228))) (node (node (node (lf 221195) (lf 13690830900) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1130517867491098672) (lf 11745452199) (lf 11745452199)) (node (lf 14832853197) (lf 7453340383171314171946) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 10000416900) (lf 15436677204) (lf 10000416900) (lf 10000416900)) (node (lf 105015844126878) (lf 828753600296828940) (lf 105015844126878) (lf 105015844126878)) (lf 127008828350631) (lf 94567328809004)) (node (node (lf 8117414155484147122316) (lf 16643981398) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177416278150) (lf 972878684514615316) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 206716307144808) (lf 9060401236)) (node (node (lf 94569074278532) (lf 1130525562327777302) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912858317001) (lf 8560226083593100328986) (lf 114912858317001) (lf 114912858317001)) (lf 3375389) (lf 1116978477548601372))) (node (node (node (lf 112711552835717) (lf 126458467663924) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 1130514569895690302) (lf 1466419) (lf 1466419)) (node (lf 123160269275294) (lf 972881985465417790) (lf 123160269275294) (lf 123160269275294)) (lf 3391859)) (node (node (lf 729111) (lf 1026932871938080844) (lf 729111) (lf 729111)) (node (lf 106115288670369) (lf 6493929535256949604372) (lf 106115288670369) (lf 106115288670369)) (lf 128108541542600) (lf 5771788299)) (node (node (lf 10671579287) (lf 1117019166726881380) (lf 10671579287) (lf 10671579287)) (node (lf 1044953874766045380) (lf 6125057705276382412822) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 2056379) (lf 123154631229526)) (node (node (lf 401447) (lf 1130500274231050272) (lf 401447) (lf 401447)) (node (lf 6107619411) (lf 999900283084193824) (lf 6107619411) (lf 6107619411)) (lf 3473717) (lf 981879282806980652)))) (node (node (node (node (lf 1106053) (lf 11543412780) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 1103509463061299236) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510288983) (lf 891813892295540772) (lf 6510288983) (lf 6510288983)) (lf 3227973)) (node (node (lf 1695903) (lf 126456320131130) (lf 1695903) (lf 1695903)) (node (lf 32439015923739) (lf 7231790286609372577804) (lf 32439015923739) (lf 32439015923739)) (lf 8302034753247350751392) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 704596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 8560009907512451268628) (lf 13624729795) (lf 13624729795)) (lf 811091) (lf 12483387450)) (node (node (lf 864779649745649808) (lf 1103464382010146836) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 59928551661581) (lf 999900282413105174) (lf 59928551661581) (lf 59928551661581)) (lf 17249018049) (lf 16644137080))) (node (node (node (lf 10000375941) (lf 102260219002932) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 1130517867088445482) (lf 130304007577741) (lf 130304007577741)) (node (lf 1558297154224209946) (lf 882806693175001126) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3539285)) (node (node (lf 14161207443) (lf 9150566950839874437184) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 8191048000041778364428) (lf 12684992669) (lf 12684992669)) (lf 128108474425541) (lf 85771235786780)) (node (node (lf 121506840682651) (lf 1026940568519524438) (lf 121506840682651) (lf 121506840682651)) (node (lf 918844288368394372) (lf 7969741118750436147220) (lf 918844288368394372) (lf 918844288368394372)) (lf 1728691) (lf 15436677255)) (node (node (lf 12013854883) (lf 1130491477466808342) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 7969714100451206758426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293453) (lf 102265050841116))) (node (node (node (lf 1269899) (lf 123151745450036) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1130531061630828592) (lf 1450033) (lf 1450033)) (node (lf 14832738461) (lf 936849889374634032) (lf 14832738461) (lf 14832738461)) (lf 3490145)) (node (node (lf 253975) (lf 1638486) (lf 253975) (lf 253975)) (node (lf 1441187619047604256) (lf 7453250294686092181516) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 9076843046387410583718) (lf 1008900880973791243)) (node (node (lf 2214846487) (lf 9150593986731289870426) (lf 2214846487) (lf 2214846487)) (node (lf 128106595147973) (lf 8191246162823429537812) (lf 128106595147973) (lf 128106595147973)) (lf 136905775456473) (lf 119856096297044)) (node (node (lf 1026915284114751620) (lf 1130494776270176282) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724066449) (lf 7969732118148251156512) (lf 114912724066449) (lf 114912724066449)) (lf 3490077) (lf 8412697168098940895260))) (node (node (node (lf 7527046280383705464964) (lf 15033172020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 1130512371275055172) (lf 12550824099) (lf 12550824099)) (node (lf 53332689952801) (lf 999913478834339920) (lf 53332689952801) (lf 53332689952801)) (lf 3408249)) (node (node (lf 1261056276323024916) (lf 1008918473160179788) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 7121298999747529801888) (lf 7969669061156398088212) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 893029) (lf 1105972)) (node (node (lf 14966579351) (lf 137998776573974) (lf 14966579351) (lf 14966579351)) (node (lf 1486229663507824650) (lf 8560027923010472411158) (lf 1486229663507824650) (lf 1486229663507824650)) (lf 2056413) (lf 704523)) (node (node (lf 860197) (lf 1130512368859136032) (lf 860197) (lf 860197)) (node (lf 12544308436063486623812) (lf 8560226086891635212320) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3408183) (lf 11543150636)))) (node (node (node (node (lf 1597573) (lf 126455380623404) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 134702523793446) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120901717) (lf 1044936279626416164) (lf 8120901717) (lf 8120901717)) (lf 3195211)) (node (node (lf 11879456909) (lf 1035947773545627706) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276699) (lf 7969660049559096819724) (lf 105015911276699) (lf 105015911276699)) (lf 9445746396616225063072) (lf 3539327)) (node (node (lf 1286173) (lf 126458467663956) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 828752501322055700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023669) (lf 105562176667712)) (node (node (lf 1008911880453079184) (lf 1130491477332590612) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 121510062301387) (lf 8191210135125922136086) (lf 121510062301387) (lf 121510062301387)) (lf 3195139) (lf 8412490002516081475612))) (node (node (node (lf 13221666949) (lf 1026926274868150324) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 138001058758704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610245001371) (lf 972878685722574886) (lf 122610245001371) (lf 122610245001371)) (lf 3490135)) (node (node (lf 1220629) (lf 15436611648) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 828750301761896460) (lf 516155) (lf 516155)) (lf 9003074085041039229092) (lf 1008892084880637963)) (node (node (lf 121506840682645) (lf 1026943867054456918) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026932878649892996) (lf 828759098391920660) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 958549) (lf 112159246417996)) (node (node (lf 8338730055520019054755) (lf 1130496975025029142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966989007) (lf 7674611231267590848538) (lf 14966989007) (lf 14966989007)) (lf 3244303) (lf 13423050780))) (node (node (node (lf 42334217805837) (lf 136347495596084) (lf 42334217805837) (lf 42334217805837)) (node (lf 532529) (lf 138002266783818) (lf 532529) (lf 532529)) (node (lf 6510338135) (lf 7453340386469849055280) (lf 6510338135) (lf 6510338135)) (lf 3457381)) (node (node (lf 86871553228934) (lf 126458871218272) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691389105) (lf 8560081960708442816524) (lf 106115691389105) (lf 106115691389105)) (lf 8121032805) (lf 11543863340)) (node (node (lf 4228112411) (lf 15436824666) (lf 4228112411) (lf 4228112411)) (node (lf 119311039013061) (lf 8560289130689348747284) (lf 119311039013061) (lf 119311039013061)) (lf 141303956054201) (lf 15436144724)) (node (node (lf 95668720124038) (lf 1130507970409906202) (lf 95668720124038) (lf 95668720124038)) (node (lf 941365585509941392) (lf 7969741125347505913888) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195179) (lf 1035951070067294236))) (node (node (node (lf 1187979) (lf 1884212) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 1130517869235929162) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1585320401457250336) (lf 8191327250706466537534) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506553)) (node (node (lf 50031738740763) (lf 119860458373196) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445602264933327044768) (lf 6125012668180596998164) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7315693613) (lf 864793387331960843)) (node (node (lf 4362346525) (lf 1103463281961631756) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 8191102048734865047574) (lf 120410416455883) (lf 120410416455883)) (lf 2105565) (lf 1008926172627337306)) (node (node (lf 1342096881098178570) (lf 1103473179177041956) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 12544308436063486509076) (lf 7305658340891777351716) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3440955) (lf 8412553061706957799468)))) (node (node (node (node (lf 1597575) (lf 8412724198492798189612) (lf 1597575) (lf 1597575)) (node (lf 11068532857727317475340) (lf 1130514568285077542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15034163400) (lf 8191327236412815376420) (lf 15034163400) (lf 15034163400)) (lf 3178833)) (node (node (lf 14027202705) (lf 15436562490) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150620029082) (lf 7453160222693544607756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15369789603) (lf 85771235524636)) (node (node (lf 18143888187405) (lf 15033172052) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342723) (lf 8191093040436098662420) (lf 112713432342723) (lf 112713432342723)) (lf 2007219) (lf 126456723202112)) (node (node (lf 2886000675) (lf 134702523645972) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323589) (lf 8191327228716233981974) (lf 130306155323589) (lf 130306155323589)) (lf 3449251) (lf 981870486713958428))) (node (node (node (lf 1368199) (lf 15436677172) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 1130511270421233712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9224371956933029609626) (lf 7969930279830390702118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490139)) (node (node (lf 46732801187861) (lf 126457529040972) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935583406) (lf 7969714092754625363980) (lf 105565935583406) (lf 105565935583406)) (lf 128108608643239) (lf 94561490010123)) (node (node (lf 6936696433977169445004) (lf 126459138834518) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 21878194247) (lf 8560081965106489327636) (lf 21878194247) (lf 21878194247)) (lf 16712130791) (lf 1008918473160097803)) (node (node (lf 6778429477) (lf 138001058545686) (lf 6778429477) (lf 6778429477)) (node (lf 999913480378728646) (lf 936849887898239002) (lf 999913480378728646) (lf 999913480378728646)) (lf 3408153) (lf 981870486714220572))) (node (node (node (lf 95118293082253) (lf 15435743284) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995961004) (lf 138003608961118) (lf 105564995961004) (lf 105564995961004)) (node (lf 123160269373646) (lf 7969930285327948841008) (lf 123160269373646) (lf 123160269373646)) (lf 3457393)) (node (node (lf 188437) (lf 1884360) (lf 188437) (lf 188437)) (node (lf 141300197744801) (lf 5903633724897170210836) (lf 141300197744801) (lf 141300197744801)) (lf 136904835916005) (lf 9060384820)) (node (node (lf 10805829787) (lf 9150612004428334268512) (lf 10805829787) (lf 10805829787)) (node (lf 972891882211819716) (lf 828750302432985110) (lf 972891882211819716) (lf 972891882211819716)) (lf 9445854497302812229816) (lf 119855827861590)) (node (node (lf 1035923583015338118) (lf 1130493677161185312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 882806692772347936) (lf 1728595) (lf 1728595)) (lf 3522861) (lf 864785690750517292))) (node (node (node (lf 1695889) (lf 1035933479894253626) (lf 1695889) (lf 1695889)) (node (lf 170428463464470) (lf 5682263784414951669772) (lf 170428463464470) (lf 170428463464470)) (node (lf 123710025179297) (lf 8191327260602071187536) (lf 123710025179297) (lf 123710025179297)) (lf 3375485)) (node (node (lf 85232590957989897410068490) (lf 1035953272311808076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 7969687075554907602964) (lf 5033730115) (lf 5033730115)) (lf 15906480301) (lf 102263910203450)) (node (node (lf 10625756967207516225564) (lf 1130493675819008012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 981897982156300426) (lf 7969786155846221561878) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007229) (lf 15033491552)) (node (node (lf 102815948431523) (lf 134702523777060) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232641372183) (lf 828755800930730020) (lf 52232641372183) (lf 52232641372183)) (lf 3350935) (lf 8412580083304722071596))))) (node (node (node (node (node (lf 548883) (lf 981879282807242796) (lf 548883) (lf 548883)) (node (lf 837764100167843978) (lf 1103500666968145956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526426882133) (lf 8560081973902582349860) (lf 66526426882133) (lf 66526426882133)) (lf 3506497)) (node (node (lf 1433735) (lf 1035940076964118586) (lf 1433735) (lf 1433735)) (node (lf 16644571321) (lf 6493920523659648335884) (lf 16644571321) (lf 16644571321)) (lf 141302345441441) (lf 3506557)) (node (node (lf 120409073885339) (lf 123151745466452) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 7010483405318030360596) (lf 13624713411) (lf 13624713411)) (lf 663601) (lf 1008908580441292858)) (node (node (lf 123705863938193) (lf 1130507969470382092) (lf 123705863938193) (lf 123705863938193)) (node (lf 59928820162635) (lf 891813891356016662) (lf 59928820162635) (lf 59928820162635)) (lf 778303) (lf 15301640203))) (node (node (node (lf 1597587) (lf 9150611975841031946284) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 1130507971483648042) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033349713947) (lf 7969786164642314584102) (lf 50033349713947) (lf 50033349713947)) (lf 3424597)) (node (node (lf 14161191059) (lf 8412697187890150195264) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 7305604284502109274124) (lf 12685107357) (lf 12685107357)) (lf 107598678076773038304280612) (lf 918820094950866972)) (node (node (lf 1279039888305586188) (lf 1884244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571875973) (lf 7231871355800711905300) (lf 125907571875973) (lf 125907571875973)) (lf 2056419) (lf 13422878806)) (node (node (lf 12013838499) (lf 1103509461987557396) (lf 12013838499) (lf 12013838499)) (node (lf 8117504253868195217548) (lf 6272613645666841002010) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3195149) (lf 837755298235498524))) (node (node (node (lf 352267) (lf 1117004865827602484) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 1103500667773452336) (lf 12819226795) (lf 12819226795)) (node (lf 14832853149) (lf 8191210146121038413866) (lf 14832853149) (lf 14832853149)) (lf 3375457)) (node (node (lf 85771907383428) (lf 1638484) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 8560036924712169029644) (lf 1581121) (lf 1581121)) (lf 1108013067185963206) (lf 94563771711499)) (node (node (lf 8117414157133615890572) (lf 8412724223781565628506) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035941177349128326) (lf 999900282278887444) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 206716307144792) (lf 5772050443)) (node (node (lf 125355869642914) (lf 1103509462121775126) (lf 125355869642914) (lf 125355869642914)) (node (lf 123709085573325) (lf 6125057710773940551712) (lf 123709085573325) (lf 123709085573325)) (lf 3391773) (lf 981870486714236956))) (node (node (node (lf 112711552966797) (lf 14630469684) (lf 112711552966797) (lf 112711552966797)) (node (lf 434227) (lf 1130517868430622782) (lf 434227) (lf 434227)) (node (lf 122610177917086) (lf 999903583229689918) (lf 122610177917086) (lf 122610177917086)) (lf 3506547)) (node (node (lf 270357) (lf 126457528090700) (lf 270357) (lf 270357)) (node (lf 141300197695665) (lf 828744804740546580) (lf 141300197695665) (lf 141300197695665)) (lf 136355080093896) (lf 119852807651339)) (node (node (lf 12819095707) (lf 136354743648356) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 6493992586751244533782) (lf 1663051) (lf 1663051)) (lf 25502318700) (lf 125353386082390)) (node (node (lf 860199) (lf 134702523744288) (lf 860199) (lf 860199)) (node (lf 14698569923) (lf 1044936279357980704) (lf 14698569923) (lf 14698569923)) (lf 3506485) (lf 1008900880973856812)))) (node (node (node (node (lf 1138821) (lf 1116987273641623596) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 1130496976098770982) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901719) (lf 936849888569327652) (lf 8120901719) (lf 8120901719)) (lf 3211591)) (node (node (lf 1695919) (lf 12482936890) (lf 1695919) (lf 1695919)) (node (lf 1414164371814629402) (lf 7305577262904345001996) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9445746397716005191840) (lf 3408255)) (node (node (lf 8043492070650799079562) (lf 136347495612500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 6125057704176870785044) (lf 14161600707) (lf 14161600707)) (lf 811059) (lf 109964048785472)) (node (node (lf 1008894837821505680) (lf 1130485979774369812) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12249124497688531386380) (lf 1044936278686892054) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 17248821441) (lf 774704901304713244))) (node (node (node (lf 11074117765) (lf 1008908577555300404) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1130525563669954602) (lf 103915460010125) (lf 103915460010125)) (node (lf 1558295504352788506) (lf 891813892429758502) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359063)) (node (node (lf 12013756563) (lf 1035951072483213376) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 6051252709085342334988) (lf 1564735) (lf 1564735)) (lf 128108474425509) (lf 85770967367708)) (node (node (lf 121506572230797) (lf 126458467663958) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 8191102047635353419796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9224480056518695862450) (lf 1638535)) (node (node (lf 15235080355) (lf 1103472078725873686) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898083468) (lf 7969732114849716273178) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326221) (lf 864776896133988380))) (node (node (node (lf 1400971) (lf 125351037141044) (lf 1400971) (lf 1400971)) (node (lf 4362477613) (lf 138001461477438) (lf 4362477613) (lf 4362477613)) (node (lf 1826911) (lf 972878686393663536) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 5838725143) (lf 136352864600150) (lf 5838725143) (lf 5838725143)) (node (lf 175926222913568) (lf 7674611223571009454092) (lf 175926222913568) (lf 175926222913568)) (lf 1108013067185733798) (lf 1008900883859898412)) (node (node (lf 4228128799) (lf 1035953273251332186) (lf 4228128799) (lf 4228128799)) (node (lf 119311039013063) (lf 7969930269934786052116) (lf 119311039013063) (lf 119311039013063)) (lf 136905775456441) (lf 123154362794068)) (node (node (lf 125355869642884) (lf 1130496975293464602) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085556881) (lf 6494001599448057430048) (lf 123709085556881) (lf 123709085556881)) (lf 3522845) (lf 1035947771532361756))) (node (node (node (lf 7527046286980976582794) (lf 1117015860944044084) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 1130514570432561222) (lf 12550824083) (lf 12550824083)) (node (lf 53332287299617) (lf 999917876880851032) (lf 53332287299617) (lf 53332287299617)) (lf 3424633)) (node (node (lf 1269787) (lf 1026932871938097228) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545776) (lf 8191029990041315360788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 893005) (lf 425995)) (node (node (lf 14966841503) (lf 137999716098084) (lf 14966841503) (lf 14966841503)) (node (lf 1486237360156401674) (lf 6494001593950499291158) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 2056381) (lf 1138774)) (node (node (lf 860209) (lf 1130514567882424352) (lf 860209) (lf 860209)) (node (lf 12544308436063486623764) (lf 8560262115688654241824) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3424567) (lf 1116987273641361452)))) (node (node (node (node (lf 1138823) (lf 8412697176895033917484) (lf 1138823) (lf 1138823)) (node (lf 11068262641749675245580) (lf 138001058676774) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8120967257) (lf 7969849213937586257956) (lf 8120967257) (lf 8120967257)) (lf 3260747)) (node (node (lf 14026940557) (lf 119859250413626) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 8191020978444014092300) (lf 105015911211163) (lf 105015911211163)) (lf 1859683) (lf 774704900767711243)) (node (node (lf 18143888236565) (lf 14630469716) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 7010501419716539875348) (lf 1613893) (lf 1613893)) (lf 2056437) (lf 105558888153099)) (node (node (lf 1008911880453062800) (lf 1103472078591655956) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 130306155323595) (lf 7969930271034297679894) (lf 130306155323595) (lf 130306155323595)) (lf 3219847) (lf 837755296490618908))) (node (node (node (lf 13221798021) (lf 126456722620468) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1103486374122078256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410684874907) (lf 999900283486847014) (lf 120410684874907) (lf 120410684874907)) (lf 3359067)) (node (node (lf 3557007381) (lf 136352327729216) (lf 3557007381) (lf 3557007381)) (node (lf 106115691405487) (lf 7010483400919983849484) (lf 106115691405487) (lf 106115691405487)) (lf 9003056068993060733092) (lf 1008892087766876188)) (node (node (lf 103914654638221) (lf 126458870366294) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 7010555462912068419604) (lf 1630279) (lf 1630279)) (lf 958517) (lf 112159514853452)) (node (node (lf 1351717) (lf 1103478675795738646) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 7969759136447480545306) (lf 13893198023) (lf 13893198023)) (lf 3260687) (lf 918820091528314908))) (node (node (node (lf 1206988891270258698) (lf 119852807929908) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751783085) (lf 134704134553680) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376087639) (lf 8560145030894435418160) (lf 6376087639) (lf 6376087639)) (lf 3506533)) (node (node (lf 10134634630) (lf 15034024032) (lf 10134634630) (lf 10134634630)) (node (lf 106115691389089) (lf 7453340366678639755276) (lf 106115691389089) (lf 106115691389089)) (lf 860261) (lf 102263909990452)) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035269) (lf 8191048005539336503318) (lf 128107132035269) (lf 128107132035269)) (lf 136904835801273) (lf 688139)) (node (node (lf 1035923583015338118) (lf 1130514567479771162) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322190992) (lf 8560036935707285307424) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309867) (lf 125354795368476))) (node (node (node (lf 1187975) (lf 16643981364) (lf 1187975) (lf 1187975)) (node (lf 1387172460461588500) (lf 1130525565817438282) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401054597152) (lf 7969930296323065118788) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3539321)) (node (node (lf 85231410240267290920763402) (lf 9150566957436944203852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602263833815416992) (lf 6493947549655459119124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7315497005) (lf 109963646165050)) (node (node (lf 6509830173) (lf 1130484879725854732) (lf 6509830173) (lf 6509830173)) (node (lf 120410282221763) (lf 8560036930209727168534) (lf 120410282221763) (lf 120410282221763)) (lf 2105533) (lf 14630469643)) (node (node (lf 1342104577746755594) (lf 1130496975964553252) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 52232775721031) (lf 7674593222366639472676) (lf 52232775721031) (lf 52232775721031)) (lf 3473723) (lf 102266124582956)))) (node (node (node (node (lf 1204363) (lf 123156845821996) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1130517866820010022) (lf 97318390292645) (lf 97318390292645)) (node (lf 16644833497) (lf 828755801064947750) (lf 16644833497) (lf 16644833497)) (lf 3211601)) (node (node (lf 1812127763) (lf 13423345728) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150619963546) (lf 6051225687487578062860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15504007331) (lf 837755301926486044)) (node (node (lf 10477894764999764770828) (lf 1117015860944044116) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125907571876035) (lf 8560027921910960783380) (lf 125907571876035) (lf 125907571876035)) (lf 2056439) (lf 12885426187)) (node (node (lf 3422904355) (lf 138001058529300) (lf 3422904355) (lf 3422904355)) (node (lf 114912724033677) (lf 8560262110191096102934) (lf 114912724033677) (lf 114912724033677)) (lf 3482023) (lf 1026906483658752028))) (node (node (node (lf 1630343) (lf 1638452) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 1103490772168654896) (lf 11879702699) (lf 11879702699)) (node (lf 9224362949183415074970) (lf 8560226090190170095654) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3539291)) (node (node (lf 85771907383428) (lf 13691846732) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935583390) (lf 828752500785184780) (lf 105565935583390) (lf 105565935583390)) (lf 135805324288199) (lf 837764092583575563)) (node (node (lf 8117288054694580748428) (lf 15301640278) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 179226167271490) (lf 855785094202769428) (lf 179226167271490) (lf 179226167271490)) (lf 16645021926) (lf 13690830859)) (node (node (lf 55528894341157) (lf 1130507970141470742) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712209) (lf 999900282681540634) (lf 1712209) (lf 1712209)) (lf 3490073) (lf 1026906483659014172))) (node (node (node (lf 112710479126669) (lf 704564) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318457409680) (lf 134705745166440) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008928926708908190) (lf 8191327243009885143088) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3482023)) (node (node (lf 5972877333) (lf 16644636792) (lf 5972877333) (lf 5972877333)) (node (lf 106115557171377) (lf 6051207677487115059220) (lf 106115557171377) (lf 106115557171377)) (lf 128108608659657) (lf 5637570571)) (node (node (lf 10805829783) (lf 15436873824) (lf 10805829783) (lf 10805829783)) (node (lf 1044949476249747652) (lf 7010483406417541988374) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9187586568371679461560) (lf 119852807929867)) (node (node (lf 3288653861) (lf 1130494776672829472) (lf 3288653861) (lf 3288653861)) (node (lf 5839167571) (lf 891813892027105312) (lf 5839167571) (lf 5839167571)) (lf 3375413) (lf 109962705928236))) (node (node (node (lf 1302667) (lf 105565599039546) (lf 1302667) (lf 1302667)) (node (lf 170427658059798) (lf 5903624713299868942348) (lf 170427658059798) (lf 170427658059798)) (node (lf 123710025113761) (lf 8560262142076933308496) (lf 123710025113761) (lf 123710025113761)) (lf 3391869)) (node (node (lf 87421711769747) (lf 125358016593996) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 6051252713483388846100) (lf 5033746499) (lf 5033746499)) (lf 130307430383788) (lf 102263641784378)) (node (node (lf 106113677910173) (lf 1130494775330652172) (lf 106113677910173) (lf 106113677910173)) (node (lf 981896882577490058) (lf 8191147084731138834454) (lf 981896882577490058) (lf 981896882577490058)) (lf 1941725) (lf 15033171979)) (node (node (lf 102816082649251) (lf 138001058660388) (lf 102816082649251) (lf 102816082649251)) (node (lf 12617996333166656897094) (lf 7969759141945038684196) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3375425) (lf 1035933478954729516))))) (node (node (node (node (node (lf 548899) (lf 1026915279752036396) (lf 548899) (lf 548899)) (node (lf 837765199679471754) (lf 1103503965503078436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973401685) (lf 855785095276511268) (lf 5973401685) (lf 5973401685)) (lf 3522881)) (node (node (lf 1695879) (lf 112162668904506) (lf 1695879) (lf 1695879)) (node (lf 1531963) (lf 828743704692031500) (lf 1531963) (lf 1531963)) (lf 141302345375905) (lf 3539325)) (node (node (lf 102815008776339) (lf 125351037157460) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161584323) (lf 7305631310497920057364) (lf 14161584323) (lf 14161584323)) (lf 7315529777) (lf 12483354682)) (node (node (lf 123708011454621) (lf 1130512367516958732) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 936849887629803542) (lf 44535388921869) (lf 44535388921869)) (lf 25636356158) (lf 1884171))) (node (node (node (lf 1597603) (lf 15436447788) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 1130512369530224682) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558297154224275530) (lf 8560081975002093977638) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473749)) (node (node (lf 10403111059) (lf 1035947773948280896) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 7453178237092054122508) (lf 12953559213) (lf 12953559213)) (lf 107598678076771388835266596) (lf 85770967351324)) (node (node (lf 88521223397525) (lf 16643981396) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311429) (lf 7453232284685629177876) (lf 125907840311429) (lf 125907840311429)) (lf 1859795) (lf 123158725189728)) (node (node (lf 15235063971) (lf 1130531059751780372) (lf 15235063971) (lf 15235063971)) (node (lf 8707800064226900869260) (lf 7010483408616565243930) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3244301) (lf 837755298369716252))) (node (node (node (lf 614411) (lf 5772050484) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1130525564072607792) (lf 12819226791) (lf 12819226791)) (node (lf 15101305037) (lf 855785096081817648) (lf 15101305037) (lf 15101305037)) (lf 3408225)) (node (node (lf 10470203524) (lf 119860189937750) (lf 10470203524) (lf 10470203524)) (node (lf 175926223028272) (lf 828755799320117260) (lf 175926223028272) (lf 175926223028272)) (lf 1108013067185963174) (lf 981879282806915083)) (node (node (lf 1302559) (lf 1035951074228043866) (lf 1302559) (lf 1302559)) (node (lf 114912455614661) (lf 1044936278552674324) (lf 114912455614661) (lf 114912455614661)) (lf 141303956300009) (lf 9328836692)) (node (node (lf 1026915284114751620) (lf 1130491477735243802) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085573321) (lf 6493992592248802672672) (lf 123709085573321) (lf 123709085573321)) (lf 3440925) (lf 1008892084881113116))) (node (node (node (lf 6346382602072256233604) (lf 1117012562409111604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 1130525565012131902) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 1044939579503476798) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 729109) (lf 13690896460) (lf 729109) (lf 729109)) (node (lf 141300197695649) (lf 7010438369321756573716) (lf 141300197695649) (lf 141300197695649)) (lf 136355080077512) (lf 125353654517812)) (node (node (lf 14966579355) (lf 16644882552) (lf 14966579355) (lf 14966579355)) (node (lf 50032947060803) (lf 828752501456273430) (lf 50032947060803) (lf 50032947060803)) (lf 2105595) (lf 15436144726)) (node (node (lf 401445) (lf 138001058627616) (lf 401445) (lf 401445)) (node (lf 14698569875) (lf 7969849211738563002400) (lf 14698569875) (lf 14698569875)) (lf 3522869) (lf 1026915279751774252)))) (node (node (node (node (lf 1204357) (lf 981879282807259180) (lf 1204357) (lf 1204357)) (node (lf 59926672416811) (lf 1103478676869480486) (lf 59926672416811) (lf 59926672416811)) (node (lf 66526963769429) (lf 972878685588357156) (lf 66526963769429) (lf 66526963769429)) (lf 3227975)) (node (node (lf 7600842271574581133446) (lf 1008908577555529786) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1414164371814563866) (lf 7453151215494289850380) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9445746397716005126304) (lf 3441023)) (node (node (lf 8043618172539944263818) (lf 1008926169741606996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161633475) (lf 6272631656766815633428) (lf 14161633475) (lf 14161633475)) (lf 679987) (lf 918839882200645643)) (node (node (lf 1008911880453079196) (lf 1130488178797658132) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12249124496039062568972) (lf 7305766419586253045782) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 141303889002688) (lf 774704903452196892))) (node (node (node (lf 13221601413) (lf 12482723892) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 101166881873968) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765570287405265141786) (lf 909828290939273254) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408215)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (node (lf 4362592315) (lf 6125039685380314759180) (lf 4362592315) (lf 4362592315)) (lf 128108474179749) (lf 85767678558219)) (node (node (lf 88521223348365) (lf 14630469718) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026930679425286276) (lf 8560036929110215540756) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 991349) (lf 1638411)) (node (node (lf 12013887651) (lf 1130493676490096662) (lf 12013887651) (lf 12013887651)) (node (lf 14027448523) (lf 828753601236353050) (lf 14027448523) (lf 14027448523)) (lf 3162383) (lf 1035933477880987676))) (node (node (node (lf 1663115) (lf 15435726900) (lf 1663115) (lf 1663115)) (node (lf 401453) (lf 134703329247300) (lf 401453) (lf 401453)) (node (lf 53332690034775) (lf 999900284157935664) (lf 53332690034775) (lf 53332690034775)) (lf 3539297)) (node (node (lf 712727) (lf 1008926176720978010) (lf 712727) (lf 712727)) (node (lf 106115691421881) (lf 8191120057635816423436) (lf 106115691421881) (lf 106115691421881)) (lf 1108012517094375590) (lf 1026915279751708683)) (node (node (lf 6375612447) (lf 125358956118106) (lf 6375612447) (lf 6375612447)) (node (lf 128107132035271) (lf 8191327227616722354196) (lf 128107132035271) (lf 128107132035271)) (lf 136905775325369) (lf 123154631229524)) (node (node (lf 1368103) (lf 1130500273828397082) (lf 1368103) (lf 1368103)) (node (lf 123709085524113) (lf 828753601639006240) (lf 123709085524113) (lf 123709085524113)) (lf 3178785) (lf 119857237147676))) (node (node (node (lf 7527046286980775231620) (lf 15301640244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387172460461703204) (lf 1130517868967493702) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1585320401457315920) (lf 7969885257028256448574) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3449251)) (node (node (lf 50029725442067) (lf 126457528107084) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602264933595545760) (lf 8559964871516177481748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 892973) (lf 1138740)) (node (node (lf 8191210140627843104918) (lf 138001460928574) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1486237360089219082) (lf 828753600967917590) (lf 1486237360089219082) (lf 1486237360089219082)) (lf 2105589) (lf 136348502523990)) (node (node (lf 1400875) (lf 1130525562998865952) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 6494001601647080685604) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3359035) (lf 7084387488397454164012)))) (node (node (node (node (lf 1204359) (lf 119858310889516) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786292772) (lf 1130507971215212582) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136904298930377) (lf 7969930278730879074340) (lf 136904298930377) (lf 136904298930377)) (lf 3375437)) (node (node (lf 11879587985) (lf 123157785346106) (lf 11879587985) (lf 11879587985)) (node (lf 102816351084699) (lf 8559955859918876213260) (lf 102816351084699) (lf 102816351084699)) (lf 15504023779) (lf 85770967089180)) (node (node (lf 18143888236557) (lf 1117012562409111636) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 7305649324896429572116) (lf 55531042086981) (lf 55531042086981)) (lf 2007267) (lf 981890277923356683)) (node (node (lf 1335331) (lf 1130494775867523092) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 8191291199919214952470) (lf 114912724082829) (lf 114912724082829)) (lf 3350935) (lf 109961632186396))) (node (node (node (lf 882795696851353733) (lf 12885426228) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8707709976289488486540) (lf 1130507971886301232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9224371956933029675210) (lf 1044936279760633894) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391835)) (node (node (lf 5704491029) (lf 112163608494156) (lf 5704491029) (lf 5704491029)) (node (lf 106115691405471) (lf 7305631306099873546252) (lf 106115691405471) (lf 106115691405471)) (lf 9003074083391570215076) (lf 10469212171)) (node (node (lf 121506840682637) (lf 15033172054) (lf 121506840682637) (lf 121506840682637)) (node (lf 179226167271490) (lf 7969786154746709934100) (lf 179226167271490) (lf 179226167271490)) (lf 2040053) (lf 112159246434380)) (node (node (lf 3557138469) (lf 1130500273559961622) (lf 3557138469) (lf 3557138469)) (node (lf 14966972619) (lf 8191120065332397817882) (lf 14966972619) (lf 14966972619)) (lf 3293455) (lf 112160655638556))) (node (node (node (lf 1207006483456303114) (lf 123151745466420) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 106114751766673) (lf 138002669437008) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913153249393756520478) (lf 7969876242132420296752) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3539301)) (node (node (lf 10604437638) (lf 1117015866312949856) (lf 10604437638) (lf 10604437638)) (node (lf 141300197744825) (lf 8191264172823892541452) (lf 141300197744825) (lf 141300197744825)) (lf 8121032805) (lf 105557411659787)) (node (node (lf 4228112407) (lf 1035953273653985376) (lf 4228112407) (lf 4228112407)) (node (lf 128107668906181) (lf 6051252714582900473878) (lf 128107668906181) (lf 128107668906181)) (lf 9445854497302812360920) (lf 1138772)) (node (node (lf 126455045701766) (lf 1130525562596212762) (lf 126455045701766) (lf 126455045701766)) (node (lf 1008921229322158224) (lf 828759099197227040) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3391789) (lf 15436316700))) (node (node (node (lf 1302673) (lf 864793388674187322) (lf 1302673) (lf 1302673)) (node (lf 4228177943) (lf 1130525566220091472) (lf 4228177943) (lf 4228177943)) (node (lf 123710025212113) (lf 8560262135479863541828) (lf 123710025212113) (lf 123710025212113)) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 1035951073288519756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 7010456383720266088468) (lf 1597507) (lf 1597507)) (lf 15906676941) (lf 918836583665713163)) (node (node (lf 53330676293661) (lf 1130485979237498892) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043708269824413548682) (lf 828759098526138390) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007277) (lf 14630871130)) (node (node (lf 1342104577679573002) (lf 1103478676735262756) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 52232775720983) (lf 7969741127546529169444) (lf 52232775720983) (lf 52232775720983)) (lf 3506491) (lf 864785692227010604)))) (node (node (node (node (lf 1335435) (lf 9150593961442522431532) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 1130525563401519142) (lf 97318390292621) (lf 97318390292621)) (node (lf 16644776136) (lf 828759099599880230) (lf 16644776136) (lf 16644776136)) (lf 3342673)) (node (node (lf 10134659219) (lf 12885590080) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 6125012663782550487052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1035953273856082082) (lf 864776894657298443)) (node (node (lf 10477894764999764770828) (lf 126459138834516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125907840311491) (lf 6494001592850987663380) (lf 125907840311491) (lf 125907840311491)) (lf 2023651) (lf 1116998269764829248)) (node (node (lf 6644129827) (lf 1130507970007253012) (lf 6644129827) (lf 6644129827)) (node (lf 130306155323533) (lf 8560289131788860375062) (lf 130306155323533) (lf 130306155323533)) (lf 3514795) (lf 126454306603036))) (node (node (node (lf 1138699) (lf 981896874993221684) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1130512369932877872) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956382669815962) (lf 8191327237512327004198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244383)) (node (node (lf 85771907383428) (lf 13422477396) (lf 85771907383428) (lf 85771907383428)) (node (lf 864796144299262110) (lf 7969732107153134878732) (lf 864796144299262110) (lf 864796144299262110)) (lf 135805324288167) (lf 864785690750451723)) (node (node (lf 8117414157133615939732) (lf 1117018059967332438) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127007486189767) (lf 891813891221798932) (lf 127007486189767) (lf 127007486189767)) (lf 2039929) (lf 13691347020)) (node (node (lf 125905692565667) (lf 1130512368188047382) (lf 125905692565667) (lf 125905692565667)) (node (lf 6510223437) (lf 7674701303260138422298) (lf 6510223437) (lf 6510223437)) (lf 3195163) (lf 126454306865180))) (node (node (node (lf 95118293049477) (lf 1008926169741606964) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995960976) (lf 1130511271360757822) (lf 105564995960976) (lf 105564995960976)) (node (lf 123160269373598) (lf 8560262124484747264048) (lf 123160269373598) (lf 123160269373598)) (lf 3539313)) (node (node (lf 270359) (lf 112155958083660) (lf 270359) (lf 270359)) (node (lf 106115557171361) (lf 6124994653782087483412) (lf 106115557171361) (lf 106115557171361)) (lf 136904835915977) (lf 9328820276)) (node (node (lf 12819112095) (lf 136354475212896) (lf 12819112095) (lf 12819112095)) (node (lf 1044953874296258756) (lf 7969714098252183502870) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9445854496202495295672) (lf 123154362794070)) (node (node (lf 319525) (lf 1130496975696117792) (lf 319525) (lf 319525)) (node (lf 6107603027) (lf 936849888300892192) (lf 6107603027) (lf 6107603027)) (lf 3391797) (lf 94563637559340))) (node (node (node (lf 1433739) (lf 9150449853951027707962) (lf 1433739) (lf 1433739)) (node (lf 1573049) (lf 6051198665889813790732) (lf 1573049) (lf 1573049)) (node (lf 141302345490593) (lf 8560289168072744091736) (lf 141302345490593) (lf 141302345490593)) (lf 3416479)) (node (node (lf 102815008792731) (lf 15436709964) (lf 102815008792731) (lf 102815008792731)) (node (lf 5570650179) (lf 6125039689778361270292) (lf 5570650179) (lf 5570650179)) (lf 893009) (lf 102260353220619)) (node (node (lf 123705863954589) (lf 1130496974353940492) (lf 123705863954589) (lf 123705863954589)) (node (lf 981897982089117834) (lf 8560081966206000955414) (lf 981897982089117834) (lf 981897982089117834)) (lf 1941693) (lf 1117015861950873696)) (node (node (lf 6862972516324592599178) (lf 1130507971080994852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12617996333166656897046) (lf 828759099465662500) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3408193) (lf 126457260376108))))) (node (node (node (node (node (lf 1161964990027153418) (lf 126455380607020) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1417261) (lf 1130525563267301412) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 882806693040783396) (lf 66526963769431) (lf 66526963769431)) (lf 3547567)) (node (node (lf 1433759) (lf 1026922976333430842) (lf 1433759) (lf 1433759)) (node (lf 34638576050203) (lf 7010429357724455305228) (lf 34638576050203) (lf 34638576050203)) (lf 9445746397716005191888) (lf 3359103)) (node (node (lf 120409073868947) (lf 15435743316) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 7969714097152671875092) (lf 15235326147) (lf 15235326147)) (lf 1657384043480219696) (lf 12482723851)) (node (node (lf 123708011454609) (lf 1130525561656688652) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388872717) (lf 972878684648833046) (lf 44535388872717) (lf 44535388872717)) (lf 17249018081) (lf 16643981323))) (node (node (node (lf 7158066364012550996100) (lf 136350985551916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1130514568553513002) (lf 130304007577765) (lf 130304007577765)) (node (lf 1558297154224275482) (lf 855785095410728998) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490133)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 7969687071156861091852) (lf 12953559197) (lf 12953559197)) (lf 107598678076773038304034852) (lf 85767544340491)) (node (node (lf 88521223397517) (lf 1008926169741606998) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026932878649893058) (lf 7674593213570546450452) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1859763) (lf 125357748445284)) (node (node (lf 11476983971) (lf 1130488178931875862) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 7305631313796454940698) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260685) (lf 8043618171436002656284))) (node (node (node (lf 1155211) (lf 119852807913524) (lf 1155211) (lf 1155211)) (node (lf 855780697969082534) (lf 1103509463866605616) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 15101304989) (lf 891813893100847152) (lf 15101304989) (lf 15101304989)) (lf 3440993)) (node (node (lf 1237015) (lf 123158724870230) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 7010528436916257636364) (lf 175926223028256) (lf 175926223028256)) (lf 1044962122311188646) (lf 981879286095626284)) (node (node (lf 2214846491) (lf 123159932829786) (lf 2214846491) (lf 2214846491)) (node (lf 119310502125765) (lf 7969849205141493235732) (lf 119310502125765) (lf 119310502125765)) (lf 141303956299993) (lf 119852807913483)) (node (node (lf 125355399856260) (lf 1130493676758532122) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085556937) (lf 828752502127362080) (lf 123709085556937) (lf 123709085556937)) (lf 3473693) (lf 8265123215508996046876))) (node (node (node (lf 7526974222789667537028) (lf 1026943867054456884) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 483379) (lf 1130531062570352702) (lf 483379) (lf 483379)) (node (lf 53332690018385) (lf 972891881070067792) (lf 53332690018385) (lf 53332690018385)) (lf 3375481)) (node (node (lf 729121) (lf 981896874993303628) (lf 729121) (lf 729121)) (node (lf 141300197630113) (lf 7305586274501646270484) (lf 141300197630113) (lf 141300197630113)) (lf 1941613) (lf 15436144692)) (node (node (lf 12819095703) (lf 137998105485324) (lf 12819095703) (lf 12819095703)) (node (lf 12175256454401242972170) (lf 7969732112650693017622) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2056429) (lf 1106006)) (node (node (lf 7046832165) (lf 1130507970812559392) (lf 7046832165) (lf 7046832165)) (node (lf 119860928987282) (lf 8560145022098342395936) (lf 119860928987282) (lf 119860928987282)) (lf 3359031) (lf 126455380344876)))) (node (node (node (node (lf 1335429) (lf 1026915279752052780) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 1130500274633703462) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510288981) (lf 999900283352629284) (lf 6510288981) (lf 6510288981)) (lf 3342663)) (node (node (lf 10805715085) (lf 12482953274) (lf 10805715085) (lf 10805715085)) (node (lf 1414162721943142426) (lf 7674512144379207122956) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9445746397715736690848) (lf 3506559)) (node (node (lf 8043618172539877081226) (lf 1026940568519524436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 6493992585651732906004) (lf 15235375299) (lf 15235375299)) (lf 1666395640378834994) (lf 105558753935371)) (node (node (lf 8265006124671624773776) (lf 1103469879568367636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082885) (lf 7969849206241004863510) (lf 114912724082885) (lf 114912724082885)) (lf 3187075) (lf 8043555121041219354652))) (node (node (node (lf 11074183301) (lf 981890277923356724) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 134702523875376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610379350171) (lf 936849888703545382) (lf 122610379350171) (lf 122610379350171)) (lf 3424599)) (node (node (lf 7748434236364146507923) (lf 125357211287616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 6272613637970259607564) (lf 532543) (lf 532543)) (lf 9003074085041039229124) (lf 981870486713761803)) (node (node (lf 103914654638229) (lf 1117012562409111638) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026932878448541828) (lf 6494019607249497178132) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 958565) (lf 136352864723064)) (node (node (lf 15235113123) (lf 1130494776001740822) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 828755800259641370) (lf 14027448519) (lf 14027448519)) (lf 3211535) (lf 109961632448540))) (node (node (node (lf 1155085) (lf 688180) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 138001998348358) (lf 4362477613) (lf 4362477613)) (node (lf 6510338139) (lf 1044936280431722544) (lf 6510338139) (lf 6510338139)) (lf 3391845)) (node (node (lf 86871553228934) (lf 14631370842) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691421857) (lf 828759097855049740) (lf 106115691421857) (lf 106115691421857)) (lf 1908841) (lf 11543085067)) (node (node (lf 2080595991) (lf 9150612001129799385178) (lf 2080595991) (lf 2080595991)) (node (lf 128107668906183) (lf 8560262109091584475156) (lf 128107668906183) (lf 128107668906183)) (lf 141303956185273) (lf 125353386082388)) (node (node (lf 127005338427555) (lf 138001058578458) (lf 127005338427555) (lf 127005338427555)) (node (lf 1008921229322191048) (lf 7010510433512864399392) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3326241) (lf 9150566931048665137180))) (node (node (node (lf 18119639050) (lf 1117018059967332404) (lf 18119639050) (lf 18119639050)) (node (lf 1387172460461703188) (lf 1130525565549002822) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1585320401457315872) (lf 8191246185913173721150) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473785)) (node (node (lf 50031738724379) (lf 8265123241897275113548) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595480224) (lf 6051225691885624573972) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7315693645) (lf 136348502523956)) (node (node (lf 1318945) (lf 138003608412254) (lf 1318945) (lf 1318945)) (node (lf 113813212455107) (lf 7969741119849947774998) (lf 113813212455107) (lf 113813212455107)) (lf 2105581) (lf 1008926169741606923)) (node (node (lf 10994520700901422022666) (lf 1103509462792863776) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12544308434414017740820) (lf 828753601907441700) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391803) (lf 837764094328520748)))) (node (node (node (node (lf 1335431) (lf 9150566939844758159404) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786292748) (lf 1130512369261789222) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 136354476007624) (lf 8560226089090658467876) (lf 136354476007624) (lf 136354476007624)) (lf 3457357)) (node (node (lf 14027071633) (lf 125356808634426) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029098) (lf 828744804203675660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15369789635) (lf 85765396856843)) (node (node (lf 15944730714125) (lf 1026943867054456916) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259950268482) (lf 7969732111551181389844) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 2007251) (lf 1008911876090232843)) (node (node (lf 2885984291) (lf 1103478675661520916) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 8560226081394077073430) (lf 112713566560397) (lf 112713566560397)) (lf 3416479) (lf 85767544537116))) (node (node (node (lf 1237127) (lf 13422460980) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 1103489672657010736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9224371956933029675162) (lf 8560145025396877279270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440987)) (node (node (lf 5704687637) (lf 1008918480139583564) (lf 5704687637) (lf 5704687637)) (node (lf 864796144299262110) (lf 7453205258689818394636) (lf 864796144299262110) (lf 864796144299262110)) (lf 9003074085041038983332) (lf 10470121500)) (node (node (lf 121506572181645) (lf 1117015860944044118) (lf 121506572181645) (lf 121506572181645)) (node (lf 21878071362) (lf 8191147083631627206676) (lf 21878071362) (lf 21878071362)) (lf 2007269) (lf 112155958018059)) (node (node (lf 6778363941) (lf 134702523662358) (lf 6778363941) (lf 6778363941)) (node (lf 14966972615) (lf 7674638252865355120666) (lf 14966972615) (lf 14966972615)) (lf 3326223) (lf 85767679016988))) (node (node (node (lf 1207006484530044938) (lf 125351037157428) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 864788446912544912) (lf 134704671424600) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025195727) (lf 8191246178216592326704) (lf 123710025195727) (lf 123710025195727)) (lf 3285391)) (node (node (lf 2214780949) (lf 15302459492) (lf 2214780949) (lf 2214780949)) (node (lf 106115691323553) (lf 5682272796012252938260) (lf 106115691323553) (lf 106115691323553)) (lf 991337) (lf 13422878772)) (node (node (lf 6375858207) (lf 125359358771296) (lf 6375858207) (lf 6375858207)) (node (lf 128107668971721) (lf 6125039690877872898070) (lf 128107668971721) (lf 128107668971721)) (lf 9445854497302812360888) (lf 136348502523988)) (node (node (lf 126455515504774) (lf 1103472079396962336) (lf 126455515504774) (lf 126455515504774)) (node (lf 1008921229187940496) (lf 8560081971703559094304) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3457325) (lf 837764092583641132))) (node (node (node (lf 1433745) (lf 8043645209526441345082) (lf 1433745) (lf 1433745)) (node (lf 170428463464486) (lf 5534689831825006821388) (lf 170428463464486) (lf 170428463464486)) (node (lf 123710025179345) (lf 8191291226307494019142) (lf 123710025179345) (lf 123710025179345)) (lf 3219847)) (node (node (lf 85232590957989897477251082) (lf 123158993305676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 7305604288900155785236) (lf 4765294659) (lf 4765294659)) (lf 15906676909) (lf 102260219002891)) (node (node (lf 6510092321) (lf 1130491476795719692) (lf 6510092321) (lf 6510092321)) (node (lf 927853687049044106) (lf 7305703369191469744150) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007261) (lf 126458870685792)) (node (node (lf 102816082665643) (lf 1130500274499485732) (lf 102816082665643) (lf 102816082665643)) (node (lf 48934106488855) (lf 8560036937906308562980) (lf 48934106488855) (lf 48934106488855)) (lf 3522875) (lf 8265006130714777223212)))) (node (node (node (node (lf 1597579) (lf 1035953270164324396) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 1130500274902138922) (lf 130304007577771) (lf 130304007577771)) (node (lf 1794139) (lf 7010555472807673069606) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 10403094675) (lf 981890277923536960) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 6272586616372495335436) (lf 12953559227) (lf 12953559227)) (lf 1876069) (lf 109961632866332)) (node (node (lf 1279039888305635340) (lf 15301640276) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840344261) (lf 828753600833699860) (lf 125907840344261) (lf 125907840344261)) (lf 2023635) (lf 13422878804)) (node (node (lf 11208532131) (lf 1130512368053829652) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 6051252716781923729434) (lf 121509793800333) (lf 121509793800333)) (lf 3383707) (lf 10469408796))) (node (node (node (lf 106507) (lf 1026932871938015284) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 1130514568956166192) (lf 12819243183) (lf 12819243183)) (node (lf 15101305051) (lf 828759099868315690) (lf 15101305051) (lf 15101305051)) (lf 3277151)) (node (node (lf 10470203538) (lf 123158724870228) (lf 10470203538) (lf 10470203538)) (node (lf 105565935485086) (lf 6494001588452941152268) (lf 105565935485086) (lf 105565935485086)) (lf 128108608413863) (lf 94563637493771)) (node (node (lf 8117414157133615939724) (lf 1884246) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 927851487757353094) (lf 936849887495585812) (lf 927851487757353094) (lf 927851487757353094)) (lf 1693419988130267224) (lf 1117004866834595916)) (node (node (lf 125905692565637) (lf 1130514567211335702) (lf 125905692565637) (lf 125905692565637)) (node (lf 184724396580940) (lf 7674755346455666966554) (lf 184724396580940) (lf 184724396580940)) (lf 3277083) (lf 10469670940))) (node (node (node (lf 112710479093893) (lf 1026940568519524404) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995944592) (lf 1130512370872401982) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008928926708908190) (lf 891817192172601406) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359091)) (node (node (lf 5972959255) (lf 981896874993287244) (lf 5972959255) (lf 5972959255)) (node (lf 106115557105825) (lf 6272568606372032331796) (lf 106115557105825) (lf 106115557105825)) (lf 136904835899593) (lf 9060401204)) (node (node (lf 14966595743) (lf 15436906596) (lf 14966595743) (lf 14966595743)) (node (lf 1044953874766045382) (lf 8560009908611962896406) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 2056411) (lf 123151745466379)) (node (node (lf 7046750245) (lf 1103478676466827296) (lf 7046750245) (lf 7046750245)) (node (lf 5704933443) (lf 972878685319921696) (lf 5704933443) (lf 5704933443)) (lf 3424565) (lf 94563771777068))) (node (node (node (lf 1695883) (lf 918844287629230138) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 6124985642184786214924) (lf 16644571321) (lf 16644571321)) (lf 123709890896033) (lf 3441021)) (node (node (lf 102814874558611) (lf 136353133035596) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644392003) (lf 6493974571253223391252) (lf 6644392003) (lf 6644392003)) (lf 860241) (lf 102263910219834)) (node (node (lf 123708011454623) (lf 1130500272888872972) (lf 123708011454623) (lf 123708011454623)) (node (lf 1679437) (lf 855785094336987158) (lf 1679437) (lf 1679437)) (lf 1810621) (lf 1117015860944044043)) (node (node (lf 783720904639398026) (lf 1130512369127571492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1777753) (lf 7305703376888051138596) (lf 1777753) (lf 1777753)) (lf 3440961) (lf 13423181868))))))
set_option maxRecDepth 524288 in
private def p22377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181c2ed869104da06e42898d670b09144e2c285130a46159c6b089a90abe25446b4c453127d35862af894d08a624ea4d4c4d90961135626a858513521a2a26ac55f10c6114c42d41df8a5a077c26a85410cd226a633e85ef1a9d26461a683d089ab144c2918567099e1354258886c83bf14b413381de821b184c2b585690abe15841698163021a050c02789911352038c6b045fb84ce17ea6b3c55f12a6114c4a045fb851617b434485fb1acb0944162466b8cda19aa2dac5b500dd358e4e88613137535866b081670c26033c04e898c9ac3269c6a4898a9abf18c4325868e8c4319f43104d5d8a6609941374d5b840a288a6acc561056221ea6abc4510b093556132826c9aa701242b08203040200840438cf69aa30564689461382c2184a6a7c26705620a2a4c8c0dd01b2264468989728d0f1a2434385849a9b072c68181e11425352e0b182c09a93027c6844cfd80ea01ec67e4d47806e059c0674d038492340a6a0c08901160b02681c1e10b1d34062af8a27197a289267fc55f06f235041bf8054932b059c2e6c03701a9163e0e5856119fe340401b81671a060ae416082c300fa022c06786131392276c0a3856b0ad2157c011809d06fa265409e8a1902261f3403784210b5a28742c7845f0b9a11940bc4cff8ac200f402080431392282c0b18cfe9a03072c4d7856101ba34044ed4d4584da339c1454d438d1217b26a0c55f009a32f41bc8985072a29b2649c6770b45197e28785631926197a69fc59f0b0934f601580649a7719dc2e84d39830a0bca69bc3b71a1934d62d686750b4122662b088989a0b0eb468245958c1e01bc2ca85b69a6716c40374d3180de0cdc2d88d1b8cca1832682c0470abe3412686c55f08c533fe67b824313e70084102497f85f610841b64613809233fa0e5c613039634c23c7c56102ba0b020e5cd250396091401c856b0ad215842af8d0d0582074403d8089028a05ac0b18025032a067c09f837d13e627844e6897f13ee287c5228a3f022a1084107878e93e727cc68d8209041625e24f9c56b0ad204fc2af897d13e6272c4ee8a271456084408a84210f1d184e12280390cb2184a698c56b0aca1584699815d05e60ae2697c0410086272a309c6131a5b09144e3c03903a1184e2b58567048a011c69682310abe003c01080251a1234cc03a8089028a05ac034806506fa0dfc088861302ce34ba309c0211a12010c69889c703ca27345228a3f013610841b5861301e916fe32b85be9a37010c0f885938b2617424e3c9c7140e346c5004d33848a342a698c56b0ace091469682310ac20b040108d09004a157c044816b02ce0df44da89ad134e26fc4e0820908422052697c9b1139628ac51380411a37026c2108d1a9a5b15840d382049a57158416882b89a5308fc6854d27848a0b02689c1271a2534962b585670ac208d411c804b04863482691c2391a4306841024d1f876a118a68ec5bd0cee16ba68dc0f51a3316f42c9c5931a2f16bc0374d1582ba158411f82d70579184e2df86570c25344e2b0855f1a2301240864d0f8ad615942b082b9058208fc1794d0d8ac2057416982bc9a1715841604d0982c633da683c09d019d072e2b0804b039534161ca8378995f01346574cff8ac2157c67f41cb848608020e1c1c3001e072a681c5611a030b4c15c4cff814a043a67ec02900c933ee2b0808101060b0232cc19f03a1166e2cd865899f3004401281c08b3f1a1c2cf86798cf2158a67bc5610abe165e024810e85770edc23142b98576021c15c41df851617b42f7859f0b2e176c33385e904da15040ef827699cf339c2f64ccd854e1124666459d8b3a19c267ac17308dd33ce33485dd8cfa1772678c08b08c1177e2b184710bbe19ea677c6490b3a180c1634ced82ee0b1a675c5fb0bcf1a242f34ce984a232722efc67d0c8916662ef82c70b3217fa673c6890bb533961378cb38ac632cc2ef4ce387b6332a670c0cd04f1188e336862299bf025c17945bb8b3a16ea319c6890c6533760c2849099b716642f5827899b3187c315c6890c55335e2b08299053609a40ff4cd58b8a334e33685de99a30084011849c999f112402d8183027d33360c0805b027d332e2048cc9819a0ff264cc5230a2a3262663c2a70b01331612081fe87af14fc236866b0cda191a1e7c3cf00f20f5a661c2af04ed330600680230651068e0d181a1053932fe14c829d0096068412181fe99430c246504cbd809a0ecc184837c8abb161c2ae4cbb817600840e3429d8ac20a7265cc2a50b0132de03c808903150cfe01d833e996b01fc0428026996719b433f41a5834606942954cb180760ecc19f4caf876a0df25a4c03b0aaa14e41a14aeb969a2bac1fb8b48995b14e42ad4cab8046030a0c9c445075506360c98075031932a629a855c994f11ec1d883d4994b0254651c2e104b9328602683b306e91216242847f0b0111761d883d500ea117a22cc45d0112116264fc15f08f60ec422f4c9d8ac60b1433d867d0bf9326e22482a90b0132661538c978892160264ac5630c66324e34486789923069c0fe4c8f8a5a150425186690c9f19f4327421589e60854646c5630bae196c3404c8b888a1602644c3c5079a0232643c667190b1a2434345438a5a102c2a14c838a5a150a640c4ed049e141a0ecc1a70482076263fc44d07c2109229fc52d0a7d) (q (ReplayFast.packedGroup 6 0x65c6c241d18b2635840e889f71af907460678d770b263584697814500de16bc33b85d1050e07440f782071b1907462c98087010206540e84d8d841a362603a8d83810e096a6c0c06f0b62199430682f7066d35b62c98d611ad935f62c98d611af327742c18a2b1adb05a406e89b09ab716c43328a598c1a35e24f0cd8b14ca05744f649b59a5629623c7cd2b13710836106878f146a05740b389b513c135660ce819b19ff13cc32f4a07850e271600281f48f1f08343c789e10b0629140b489b581ba26d243dc37d004a07423c7c15f0677160c522420d8f1e35dc2c98d611a5e05140e5820d0676164c6b081cb0f1e35dc2b585650ac2281c4e289dd05de0a1c43d4a0782be164c2c18d7b03ca281a19dcd770b261e3c0e582af067527de0af89d18b0628aa19dcd611a5e0514106cd8b13ce27444b68a2314ca056c4dd806f013616bc33b85bd0ba2184419d842106da0bf400280f905fe07c4144820d0cbd0cee0a2806f0b621994306833a93b7164c6b08a231aee34bc0cb81f08f1f09442c981cb0aca15ac0b782ef1ab2164c0f2878e93ab29940b489ba939316b403749a79a0a29823c7cd7b13f9164e3c781671ada35dc4d38a1d14ca27544e48a2b050e272451581991aee164c4ea49c9810e01ec2b08205135f06840ee8a06934f1e3c0b389af134e360404381e1135307744fb49a7935e35dc4d389a9139126be067878f02b6269c4d789db03ba2762525c1dd12f126be4d3878f02ce36040a2804100de16b433a85a1010e01ec2b089af040235ac6a2820703ba35f44bc49af8b06288a4d3c145008201bc2d886650c1a16bc33b86110ba216b433a85a10f1e056c0b3808900f6157c4d38cbd06fa0bd44d783bb1a0a292c19b8985022a33fa4d7c07b0112157c3c7816702b60514020806f0b5e19dc2e88611134e0df417a8cbd0b62199430689af14970cdc4f449af8f1e01ec2af808902ce0514020806f0b5e19dc2e88611134e0de41bf85ad0cea18642c18a6308d20efa4d3c0410abe15842c18a151ab625b4530842112d3224c0f8836b06da0a246c4478f8f1e021c03d8561135e25a44d88205034207744d649698f1e26bc6b689c1149635dc4d3804112d205142af85611b0626fc2108893051201bc2d786770ba218440f8836b06da362627982fd05fe197a6c1cd77134e01040a2808900f6157c65e837d137a0bd46984d6d8f1e05a44d781e1136a35dc4d3816b137607744d68d4513620a1c5258593808205142c981f49497021c03d8561032a066410289b08f1f360c13a878e93f728846a289fa8f1f360c06e878f13ce07845258a3505c236223c7c08701ba360c3c78075010e07844f28d6d13c1362e0af816b13cd362603a808704ba28d2330c67d0cc2143a6c3c199050e361610381ee90ef157c2b082b110ed360e06e89db02be2874043878f1b03160c50a4d7f86020ca26adc08700f615840ca81991ab535f608a80528677022403d855f14c232f41be8a5f05ea0fe419d4d7b810e020432c4d7985ea0cda4ecc9dd1a8a27626bbc0eb019d35d6043825c9a43081c12b4641847e352a2e9c6410ba527de2b089f7143e012c6904d4583423512414c0b5016620a26b9c037013a35ba304c6650c1135c604e8d4681a700dc0694d6f82b60342307c5f90c1d35b6168825c9ad7011c2b0821d0401359e04e80c09a6b34d40374d1d850e01bc68e80f29ac7287c1438a349ac3012c3d44d498122095a6a2c5610096086c1014d3d850e07ba689c3e1089a109a2f6c0390bd933ee0438cfa9a1f010c0f745418a5a1502684c24b05951ea62b087a89a071a2c2f7c67d0bdd33ee03a825c8c2702443094a318aa60a0a4e7c09504b916ae30e85f90b55273601780c08b53174c32085a8931b0254447c23d04b91fce0238091044a34f23dfc66b0bfd1ea60d3824104091c16382884f016a1e7a382c0b3016e1efa344c46508b1184e112825a8bf708f40e8458f8a8204362b186690cfa19ea067c0cf056204320efc037013a034a067c10d0ac21c140ef85fb134e163c04e80cf02d2160c4ea458f8bf604341578d590abe26342c789d508b21584445856b0ad21584344813d0c251a262b081850c25163e2af85610b1e224a309c0b50f5117ee30981df021a17ec04f8cf702ca18d62c189c08bf71584445861303be262c05b882c8b3b167431345ed847a19620efc561019a223a086c1df021a358c4e88a4b0bf6267413e80d70bda0b844f345fb8abe1584449809f19ee05942c78a648bdb1584416856b0aca159c51a82ef0bda056468989fd047206d43f9410d83be158441682b90bf61a240b182c1048a08fc0868635142628c40ed89fa821b15840ef882d05721c2438285fb021a1a262b0856b0ad2273c4c682d3027a1ea405c888a8bf735244e78d2b1a0627322c7c453111d077e2fd856104ce077c0d9858f057225b46a288348b1f077c2c78a4b0c6b18d44e7815d1a2a34246898021001a34940e046359a1e058c4e7458f8ac218d467d82d10d120b0403e858f1352352408649a983c22732344c63505a6058c0b389c501ba269a31ac1df1ac627442f68a3505c203744f345ed809215ac2af85650ace158412482ef02b2043c6898021001a070411a820503c2090450a45138d16135633e863483bf099c0ef84d50a660a2c2f685f70d12) (ReplayFast.packedGroup 6 0x34324bdc15102da1f54003897b130d0aee15d8a6a930f05b44c389a781ee157c15d8a16930f03dc2af82bb134d25ee0a889a112f301042c8c06f01db16c4332860d1379001e025804100de05b407b8561047635144b78201040a081c0ca80071a6e29ac2d786770b2216b433a85a1008203b44c24007808201bc2d786770b2216b433a85a112f2077450c800712f525e62d786770b2216b433a85a1008228044bc800785f6001c02947d58082054403785b10cca183407b855f0b27289c4de82bb14490d961d8846282db05b41b285930f1e29943ea89868f1f01040a882870abe32f4537806f0b62199430685af0cee17444e283368b2705b41b28a2b009a1ea450e878f009a08ec2c9496f847635aa1b2c16d14e60d94532896f130f28744da81ca92df05b43eac9b50f1d0d960b6804102a201bc2d786770ba218441b28d6112de28aa1b2c16d0082054403785af0cee174450e836514560a1c0cc81f486cb05b450e804102a201bc1b2878f83c229121b2c04b0b5e19dc2c885ad0cea16840b680410ac208ec6b58201040a261c103819501db015c0298365000f03b4003416d8faa27043c78583009a054c020855f00de16b433a85a11362072c51a850314c626bc0b649ad841626b24d8c04102a627043c7858300de16c4332860d0b5a19d430c80f7047a276a4d7c20b075a26b64d880568f1f27044d78583009a157c045837d05ea32f40a9804100de16c4332860d0f1e08fc69889ac8f1f0cdc3c749af8b06157c4e08cbd02a6010403785ad0b6219d4332861913ba26b4306804d0abe26bc4dc83ad14b20df24eec04102a6160c03785b10cca18342d686750c32270407b89db90f626e42af8cbd01ee15844d789d594be0af41688a4e90f701342af887a937303dc2b082c114c521ee1d6809910f60df24d7c04d0abe114c2278335077e0bd41bf837a8fab03dc2b085830faa35846938a228fab160c4d787d5048608ec50a81e114691f564d789c10abe01342b08205004a0dec1bf81a10402081c28d8cbd0a4613340a9804100de16b433a85a100ae2754031889901de1f524d7c583144626e42c18a23047e26ba0ebc03903ad2756525897a93a301e412e49c1884227042c18a61048a08fc4d049c1884203dc2b08583133d26fe2818a3e937b0bec19b49b981ee342a2c9c5610f52164a4d7ca1f03c2282a4d6ca17134f078451e49a1947e078450c499f858229824bbc005066d21ee00c808c8b2708144d78a1c841b077450041d189020f520b6ca6514c6260c21089a681ef033c0b68d770b263584697814503a203dc0ad815d02be01bc2d786770b7a1744308855f041a32f443d899f013603e4143828912da29841b6836b000a0bf417f8cff03e108364de8a2514be026c14380f881ef07446bb85931ac234bc0a2820d02d605a44ed89771a3203d407b809b050e26ea4cfc9bb137e281c1b6499d9a562882106c593041a05b40e88d771ac234bc0a2806f133a34ac0b389b8933b16bc33b86110b7a34bc0a2855f133a03dc07a800310f60a1c52f8cbd06da29824cec07500f6157c088887b1316297c4f38cbd02260454530899d130600a41b5837f00cd262e2af856112eb0a1c449487b93a2288a2dbc5b700dd07460b68d770b26358469781450112021c040807b0abe25d40ae815f0f1e074403785af0cee1744308887b197a25bc4bfc58314e525be14384210846281c0f981f506d225bc6ac487b8abe29bc210887b14d525d64ba897f1aee164c6b08d2f028a01bc2d786770b7a17444bb89a112fe25dc0b5844b050e27544f349778b2635846b689dc92eb25fc0b580ef022205b41068d770b263584697814500ea01ec2af806f0b5e19dc2e886111382267c65e89751b1627ac503836903e60dfc028820700d625da4bac0ef022205a41068d770b2635846978113022a03744c589750fe626b24cfc11113d2044c08a899f130a1fcc67e89f713fd27062c98d611af2288a4bfc97f13c2270406e89ec93c325fc2af842113c232f44f580dd137d27860b689e901ba26f24bfc59302da35840e88d771a5e05140b3878f050e01bc4bf85af0cee16f42e889a181e600040fa497f8222164c6b0816d03a2059c3c782871aee34bc0a2806f0b5e19dc2e8897f13da044c08a89a1130e33f410381f292ff160c3c7c55f14be299465e842114c107466808421145505b6067855f0ac227843c7889312fe07440b6816b1b1603744dd416d9aee164c6b08d2f028a01bc0b689e192fe07442af816f02ba27846c689bb07f22984210892c8f1f36146bb85931ac234bc0a289e500de25fc0e8820d1aee164c6b08d2f028a16bc33b85bd01ea026c3c789ba93cb35dc2c98d611a5e051403781d102da112c0b58d8b13ab03744ea416d92fe08346bb816d1a56279406e897f011201ec2af89c10842356c4df497f83a235dc2c98d611a5e0514063816713aa01bc2d786770c2236344bf8a609b1b35dc2c98d611a5e0514037808900f6157c6ad4d8583a2157c07789db02de056c0ae89e11afb26ec1fc892c93b7276c0b3820d1a5626e64f280dd1371276e08881d1041a35dc2c98d611a5e05144f38113022a01bc4ce89830b5e1fcc67e867713fa081c2e889da8c6b34bc6be80f9013618d26bec28713a1356e6ad837c93630dfc1bc49ad936225d44d68cfd13ef))) (q (ReplayFast.packedGroup 6 0x18442af8cbd147e001c020836d05f2078c51c8a490692233a106c503033b03e40038a35033a08344c3833a841b03e402587a9141e07b404589a8829f03e4003855f0a46146c199814f03961a220a7c0f9029e03dc2af84630a060cec51a41f383c228520a7c00701f2053c6b081cb0a0606762af85611ac6224a0a7c08b01ee158416080f9029e07b4199851b0a461334003819d03c228541438898833b0ccc28d8523099a157c2b08d631121053e07c808b0a0626a450740f9841a08f407b814f01f205442c98d1503e60bd207cc20d047a03dc2b082c101f2053c106823d1ac200e400380f7033a0a242c183828513298c04c896f0119067615d819d0b060bf20ceca63075e297a07cc20d047a03dc2b082c1029e083411e8007008203dc07c806f0b5e19dc308819d0b060bfa0ceca6310f616c20a7c20d047a03dc2af814f033a05442c98d1508c60bd20cec19d041a03dc11e8d0a833b053c10680f7033a0a241c18a651a6e297a1c1cd61000e03dc2af846305fb157c2b0897514550a26020820d033a01bc2d786770c223584003855f0ac2160c144419d829e0834003804101ee157c17e806f0b5e19dc30882ff14ca0cac22f819d14c10bfe2d786770c2208346b080f70abe118c003804114561e3c1958a7285fb053c00380410abe01bc2d786770c22160c1958a61009a356a0a7c20d047a03dc2b082c1029d05b64a384511259053e0a7816d02a20bd41db8a5e82db053c1068d61000e01042af856100de16bc33b861102da0a264b68a2314be32f4530836d11260dac17e82ff05120e0c32f416d841a35840a780070abe15842c1897514560edc512414f841a03dc07c8151029e05b44dd40f9800e010403789690b5e19dc30880f914ca0ed42d8c32b14c103e6106804100de16c4332860d0b5e19dc2de8969000e25e414380f900060cda4bccd6114560ed42d886650c1a35844de8a2692d3083400380f70b0605b42af8d7c92cf00c405e416d807205b42fd42f582a2054c532420d841a03dc694420d841a0bd453180f70abe259c1b28a6492cf083417a8a63013225b450a8007008203dc2af856102a6259c03785af0cee1744308897714be00ec65e8a6112de023411d8a23033225a24b7c55f0ee9259e10682f514c6001c2af85230a360ebc34442f585ea261c003855f0a46146c1db868885eb083417a80070abe15844b38975007603dc2c18a75145602643ea42f5841a0bd44bd83af0b0629d217ac5230a360ccc26680070abe15841588890841b083417a80f70abe118c0038041076e0ed452f8a6105f626f41b6860b0fe719dc308420d85ea03dc2af820d08c51f56025823b01190de60268378841b054417a800700820edc1da806f0b5e19dc308820d142e2864195c2fb06d90836020815100de16bc33b86110ba2146c29183b7099a0ed4003820d14d625bc4bc8366841b001c2af8561041a0a1c448420d8082054403785b10cca18343ea8d45137a083217ac3bb000e01042af896b0656299450a8a5f02a632f4530806f0b5e19dc2de861105ea0db2195c96b12f6267c020815100de157c65e85af0cee1844003804112fe16bc33b85bd02a2001c02080f7000603e407a81dd050e04444fd8985012a267217ac55f197a298400380410ad2159c17a800305f203d452e81e303ba044453389fd069212b401987f3074e0caa4bfc36d12fd267e2c18a1c933b0b840c44985877615a42af8565091a27640b9894692f7160c537496f80f201fc020837f07020e14534898512de00b45128d8700d125e60208a07144a07746a289fe92ef157c291851b06661a224b5c33312cf001c2af85230a361a26266895082db0084068400782da157c07b800708c5168e2af8a63193e279a2c9c561028e0b044f3437d812207ba0f9c55f193e345453140f18abe0146026837c800f05b41db800705760144076c5031479014607b808b0ac201440b683b713aa001e028816d0762001c53180ed1482072c0f08a1a81db03dc045856100a205b41d8800714c60af41688a54800f014400380ed0396140c51a40ed82da001c1da83b70082148c28d84cd134203b42d1806e800f01440b683b5000e29846958a50800f03c40038079011601044de860b04b619dc10385d103e503c60b683b50116014407b8561133e01040788590800f014400385931ac2072c511459382da001c1da83b70a46146c26685930b4703c444c459392f226fa003c051000e35844ce8a22800f05b41db85230a36133444c805102da022c02080f70ac203c407785a30b26001c4b78a23057a0b44510400782da0ed4003897c8b4705b41da8007144d164e1c280550b4619dc30d868885770ec41db8a6c83df00e411e808c80a3157c0b680f71a3e01420cec04d0abe0df4181801906f2159c11e887b011a02440c940518b2605440b6804101ee157c03785af0cee16f42e88611033a014415d419d82da03dc2af84630b2601040a8806f0b5e19dc2de85d10c2201442d886650c1a0a1c0b683b114e225dc0f78207137e066e03c806d8116096a028c28702a201042b08423140e0da40fa870903e60dfc2798001032e06740cd820701e60444028865f12ce25ac015806c8d13157c34483be8b2705b42c9855f01ee347a2c9c15102da010407b855f00de16c4332860d12f635842c9498781ee) (q (ReplayFast.packedGroup 6 0x299e2308a6580ea0f4a531c09907a529860f58c3494bf02540ae808c94bb057c04649ad858e26b42ff46878d0e199a52cc3dd084d29561278c9c94a3166c3374a4f9522038453b4a4b84fa15622d4c20b00a616a46874a498c721832522c04b04860232055c0ab0b2d290601984ad038d28fe0b080a501a128f6114825f812201a212cc25f00ee096251cccd30bfd28d617681310b0128ae2248063028528a626b84d310dd03e607c82f2944b0e0423649af855626ba07cc0f90921288e1ed840107d528861ed8a208d1f11bc31c868e944310046ab83eb0c461a3250fc5890b0102fe062800d017d287627486789437090c15f433181260f4a193c32700220cc250cc5d70b36141a50bc09300d12856016839706060ca2507c5550a3a12c2505c2630bca09b2327c6270c191286310864f094214241f4442d88a610b2503c2ad0519280601f8043139127fe27589b493fb040c0a049fb8b16121a4fbc263055e09e24f9c62307d117c62f88cd31ab927b60c282ec93d7110c081843693d312640134429889e10a24f3c62307d5279612182bc93c3094428349dd877a13ac1c549db8932125c01349d9807e010c126821693ab0a842c049c9849e085a4e2c0b90241270620189b8851f19e41328d43051d26fe086853e9377099414749b5808a00fc4da49b9821a320a4dac3bd071526c6020803f02ea047a4d7c16f05d926b63358c8293530f7421549a784860a4c6a545c78c2e171a4d0c047011e02324cfc00d03812676220843a93170c041a3833e930f0de402883030325261601781c69307324c305497f8a6e071a4bdc447028504ee052813a891f13e41d44489891e15c42444979847e096a4bbc38700ad25d60848d11015a10d24b7c029018125b61d8846092d70b4415f449d893a14aa4b4c23f057d22666ba81889127010c68e42df85ce0b7c2c04891813209723c7c0950f1d21ee16d858090ef0b5c3d4c23f139d1e3e16b825c856f05ac15b468985a21a1611f825c8d070ad404640f9847e05ac07c468185ee0cd233fc3b7065519f61db833e8cf700840604677870e015233ac3af067d08b613685dd0bfa0b12115c22d04561602336c2d50b0119966a186788cc70c0419f465d86020caa119c3af065508be119857d045d18c618f84f5193212ba287c6310a1d030e01080c2860f158c30282c6860b0c1c182852a8cb7183431c846c8cb3004465540ed807e03b232bc0431a79194629a8b488c9700bc65d46498ac232fa31fc02f0381129629784a481e701040794057807e015a0f8c04303e103d602080f480a700fc0294369808a0da21b3c04506cd015601f805484e314cc138426f8a6609ba139c53304e50fb629883ec87e314c41f843ef8a620fba1f5c53107d509b6299826c83eb010c0fa43e98a620fa2253c52f094d128629784a0894714bc251462f8cda18ba2f5c66d0bd517ee33e85fa8bab19f42ea45c38cfa170a303c6751391181630386048bef181c2fb45e58c0e17922ecc6070bb1172e30385ca8c73192c32446358c9618e2318c64b0c61189e32586268b93192c2e446178cb6185a30ec65b0ca117e62fc861c8c23195c31f45638d0a158a306c6830ac517ee33d85628baf1a042b145d18cfe158a287c6630a1d16f601780ba81ef0ebc07b45b3807217ea2d8c5331aa916be0258cc48abb14d42ae45ad8a6a32b22d1c097194d0dd6026837480d3011c03444b18a6e12c21bbc04d06ed0dee026837a83ab00e40ea41d38072074a102c04b040907f602581fc83ff012c0ff4201809608022c9c04b1921080e02582028533158414c45558a6a155221bc55f086d10e62af84388877157c21d44358abe10d2033c04700cd0196023806480d7011c03540d1806e0342257c537095d12de29b84b6896714dc25944b58a6e12d22abc5350aad156e29a855a8ab314d42ac429b8ac20a6a14bc561052d042e024810a82130124084443d8abe10f21a0c03b068116461848cb083b300e40ec456b89ea16022b3c0371a0d0e0e32d85d686db0e74242436b82b6173209dc0371add04e609d857f02710d2627c8230868704b401480c48677057c23c818a865700ec1a142ff88f20bf60af846085e332dc23042e985e215cc17442f5846e024412e42bb80460cba144c04902ca03e2106c0390cb107ce01c8d6e833b067c0e3414f80ea01e42314147876e1332087c04b0ad6159c2b08d23040101be2d9806e81f302641d8808c81db34d402b40038006033a06ac04913e6043a003c0450b21001632e86070c0a0b2a001c0f9029e35340a780ed000e01042af814700de16bc33b85bd0ba2184406a819d1316298c52f8cbd14c225bc1b6836b000600141bf80f503e20444103820b1306024c035419d81aa03b40a38041029e01bc2d786770c2216b433a85a1000e157c0ce8a63065629840268d05075a26b44c1419d81aa001c4c540f780720d3425f834081ab06746b080ed1452288c0a3804101f201bc2d786770b7a00e400380eb01ee15ac2af8565055e21dc1778c9f01aa18d20cec14f03e625ac0ce89a7133d072e2af8561112506760f0814e828f05440a385a305e9053e07680f9000e157c520819d0396283c0a78a3d03c629241a688ce829f072c4bb40ed8a06053c07c820d039603b402080f7141e0a2403781531a6e2912144c5af0cee) (ReplayFast.packedGroup 6 0x345601c803717a32dbc06e8bd09a230b8463ec1e5184531de01c803701c22d825cec4dd1a2a1d925cac72308121c925b8cd0d173a00e4004801716e230f40f181dd18fa30640e384df18ed2dc601b80e1172a344401b803916e2020c0f0889116f534465ce8d110b12345429c855509ba31da68ac4090eed344601d80390e461d9429c84dd099531e626e876498ef00dc01d808500e60f5463c8b9518ee0fdc3914d0d810a02042304bf3810a020401b8bd301c211845c44bd3810a02042308c6a973b0214040846117392c0658080dd01c62b8a580cb0101b22d625ddc015001203025cecb9d17a6154c2a68bbb17e52f4e5ce8bd29a1703745f04d07810201cc0c882a7031534065c480d916852e76040808508c2340468380371a16078c5ce4d0b810202142308d011a0e036400a800901822d460f18b509a0f00e401b801500122dc406c80c1165534062a9835718d133fe1578585058a33f6302869094570aa45154cdb8bba09ba321c64319952fce004801717e6071c656872899b3020c039825c998b078c0f58bca997f110c2c04cbb80722c240f18afc99732ce40f18b1c98770ff466c83e897e700e461d81e903c62fca61dc0391876077460b4cb7807600dc5c180dd17b532ce01c8c1d03ca2fba658c1e103ba2ff2656c03b007212542644c97807607846234bd78012005c0e346438c56190a5e9cc691777021403983d4974b0f6c5d28cd919952e9605b8a2292ff15e44bf45a985420a62079cbd703c22f4a029c08900f20642000c2870416014c07980010b51014e2df85a700a52d4e0328069162b0a8c64b4b03861e14aa562c031065d1a9635280b3016e1eea352c79b016a212a34acac50d2a02dc3524ac5816a02cc36c4a6f962a2c5c1fb8ada93e7158414f85808f13162c65c423386ba08cc1b04775888e12323b8c15d1489178627481b904e217842f1861d0c4e128c28483ea8ed715f42bd813f027a00a403446cb892a1b2a212c44f08491d8615484f900c608d23aac31b0646009a15dc00d05751cf615782c68de714cc37947218a721c262c485568dcb1744669826c803f007c38446b796ea307413a8c448c3f187c1ecc62b07f9007e00f86c70d6e1a6c03f807b00920f6420f80ef08c62eec229876a87b3013402487750ed610fc21c843b0eaa112c1ec8c9e803f29bc00f87888d97136c257407d84222b1200fc76b003e01f422586e50d6701340248443087101f634d807f00fa01ec16084610562318a00fc69b003e1acc03f807b08b61b2c372c45108a61dc2368c31313e51b2e5d286cb0da230ca365c0490d962d4a368c07d00f609d41608c628d6701f434cc01d138d007e34d804d009232c458184390876112c1ec801f0da1196e1de865a803f16242ab85590d321c8400f873d195a1aca34cc5890aae006c005801d09be071405e86990dca2c4200fc04d008e007c1ab83550745007e03f8071009a011c00f800b196601fc038804d008e13d457a46b38ec21aca659c3d5065a0e8a581c69b0afe162403e807b00e2062c5814cad8a62193c6564cb180fe01ec02680490a3e118421e4cad8d32288a655ca4908dd2c0e12d82f294df1d542968a6f0bf619a42088c8295bf0f1c2484ab381620fba536c0c102811d3622483a68e7b13cc39e474984de17943398c828e8b18742f0473384c602cc137470384c609ba363c2a7008e012436346ff8162050237ccafb022a29f2379ccb30b611bb633485dd0b611b960da81b70dc91a6e34d8280821b14b408686dd89ae1502365cab30d6d1b1e2238185027d1b0629686a1881a26e234dcba500fa00744e3869b0dda0a9c64882d3030a0b84023801b0016012c00e8049018205042bd8449088608d40e086a10e921b1c05b81b515b62c2c13a8b128d43098c35086f90e0602dc1378c930da51a8613186c10bc61a84313874d0d9602dc1ee81b507d6038456d46c19aba09b405b81b50d811a8629985e50d4202dc39986c109e6158a350c5e30c4e176c2f3804b00921a843a286d3881e1aa61ee83ea8d43099c350469b8d361a6634c80b501661b7234cc699016e1aa234dc69b0036002c05d8ba50096012437c86dd04ce09bc2ed85e70e8a1a8606686fe8d37006c00580bb00fa00744e38ba500960124369869b0d32099c13785db0bce1a84379826701ba1bfe56f82788de72bf456c827503c22c0c1688afe8d43006c00580bb00e201ec025804905a6062c3508415195632b2369c01b001602ec03e801d138e2e9453686d304c609bc2f1862719621bfc17082d30de610546558add03c22b82655ccab01c22b5e13a8b288dff011c0248ad7019a1bfa658c70314461bfa56bcad714ee045456c4cad95be2b92655c0e1168d2b7e56f828715ad29b600d800b017601f400e89c700f60b041588b2114da07841708b328ec3327c3b04ca787b610141f54c9f819a101405a83fd19b20faa64cc26f192717943144c91808e006c0058049018204e25d2c07b003603424bfc97f046d2d26005801d038d2ace077877494df13b43684a6d808e01245378a6d1606045c559468d99b61a32537ca6f174929c62f28a7095eb0f541d34ab9889e109a53ac07d00e2096a4f3c9e70ba129ce32783e894e319cc2a04a6f95ea04645504a6d822604545434a6b822e2ae2534c02d00d106b60d681af0a55)))) (q (q (ReplayFast.packedGroup 6 0x40c5364df1886e145c2c04a0b9416158a6f7cdef09e213bc4004def904213cc47d4d638042008c6b14ded881a02e46df47458056019a32ac74504e1194e32986550bca189c6f682709b730abc6dc4ded8a1a0fba6f5c1b304d937a61f28107086d379e29989b896e3098c5b849d58ac227526f2c3ad07a9378e2298d3e9bc301441d683aa9bbf022415f4ddd804601426edc451125137663228cf49baf0a9450f49ad855e26b23b3c4510ecd132e26584b69bab08ec1024dd38042008c102808b00a1370e04380891b8537460b182bc9a4f349c1654db789d236da6e7c023002203021e4c3c90119371e05b826e803300646e34dcd8a6a161c2c04dcb880e24126e4c28313f1371e04280509b8b06bc0d084b09b8708140128050926b100c49a4dc1863e1b2a6dfcc830cd2356e2ee86211ab536f60d98313096936ee04b83d49b7316643814425884a254a6dbc4d1137d36d626c84951b6136ce22989349a2b136468a4425992a10926d8c539098536be66982729b5b113c2288900884b0f74212493388a624ca6d5c2ab17a536a63818a390595369e64289ca9b4b00440e34da38a2216026d0c017010608126cfc2550471287e29a8a1e99cf021c0c849bb9376339c2d846878d0e320a6cec1a10969366e26684c509ba0cfa6ccc3c7082a121a6cbc4dd0989365618f84b49b2700cc1d54d9186420eaa6c7c6290bca1c0a6c6cd5710b5362e19281bf0969361e59d858316853616296853110a135f619283aa9af310044a04d77847609726bac45110b535861ab8d609adf069c12082049ac30d2c26348cb881a10044654d5b87d614341374cc589d221b25a9c56116a5224e0a8889292ff15d44bf40f3998a03ca533c3b114cd297e11f8a5e993f0f6c64f442d87c210b265ec4431ab52e560d481d48863059421849d388922e524e5c2af0b09185e020855f008a274c65e804313963584291851b0c2d164e12085928d9f1b3c0348d6d801e00446b1c1ff01160dda6adc103087135560818a01886e14a414e49b58082010c4dd46cf80ee01e40ff802506ed185e26687848b3b3354137411f8dd6358c08f438d824202e43a9438b877a11b208fc041008a0e346aa85330af615bc273803f136a0e2c3bd83bb0b3a12440b781850d6a158c2e5811e871b355429984e7008a00fc3678d5b0bae185c1c683150ea51b3e38d853309ce1b3c6468a009ad701143b48c7f0ee5358e30b853309ce175a396c521052d16763a9872d082a1e1c3b48d4d0b3a150a6adc4f70f0535660c287749aab355427a873a9aab1e0c6aa86cf09f21cea6aac4e7008600fc0dd82190bb214cc2b14d4d816e329a6a5c23d03ad3516010800d038d2fce0cf81d494a3141c528853e97e3024c0354ba989d613a447d4aa789da2022535caa714d62ea224dc099012a1222182c52b060a126c013436785f20e041b3491b85820afc14f829c8b5f069c2d7479b97e207845f947918f361e2c0dc87908f3706d40db879a8ebb059c15f40ed880a1024205891a81970bdc1c3897701da16940658d1b06691d2e3ae874b080e1d023aec40d08061d7269ec44902850fa61ee83e8990f321c6414d3789d2129a524ca4908e510c6218810a9a6b070425a4d2f8a6e1e22553c11902262a9a694c0b90e81349e31c86029a3f0e3c1e841338266160268ac495095d34460f08a829a1b343401c8b0b83c207945854d0d807221ee58e81dd161d0b8e171887a99e7167429f4cb38a8233cc1374c3b986207846254c21800616025ffc58b0b020b742454bf383ba2ffa5e9c6870a8129c65388702974f077460544cb89ca138c24a84b4898f132c28e84c6973b2e0406e8bd8956b32c46594aa395462e9c08b8ab4954704640898aa2972b13e403183aa96e319a4373c5dd04d91536040807303221dda235c46b0dce15325abc0c10eed15365ab80d901ba02042a680730322005400480c119752d5e040854d00e6064401c803716e22d7c0f18b5696e300e401b80150012038c0608aed03c62b723bbc037160115362a6846b0dcf106426e87650ea21ddc5d286e68f03260c02a454d8b1211ac5b883bb007600e401b801500121e041ad8313172a15340608bd317e607ac5ce8b7297e700e401b8bf315ba2dac07182e116ad2fce01c80dd01b232ec1708b1c97a711ac3c0858900762dc41dd835b06262e542a680150012030401b81e303c22e745be8aed05c2038c5af4b9d802a00240608b9d007203645964b9d802a00240608017173a32b40e380d903ba2c6a5cec0cd0ec92e5623583ff0aae14e43a8876507b6033461d4781883211aa393c4f70b0111ae5b883bb007600dc235872706be343439180cd17311c9e694872708d600e4004801717e6071c3c08d151a222fd23c0c1dd03c2347c1708c008e4f11ac13e8bd28e4b0f6c1f4446b88d62dc41dd803b0e4a2e541af854b17e51c962c48555173a2e52235cb71077600ec004801708d60d7c26f84dd038e1b9c3c08d27037201cc041825d007600dc5ff8b6307ee1d92116c263045911ae5b88c210e161b5c392872708d6098c0dc826d0bba34ae2fe873c984334a4394853919592d861fb8b6097e32fc40f28c209a53136426f87289a4f094438c4d2380e6020c12e803918fb31f45fa4c399872078462c4d1f806e34765b380dd179134660f080e5161d) (q (ReplayFast.packedGroup 6 0x29b421340198032109440085df1b0a196c421885110d60ef420786ce8cb7196c00c85df10021b0442746d380f2118232dc0190bbe21246c286d28bbf006421286a10896177c4ae89251af2196a2efc4250d42112c00c8a250546040c400844314b2239429983bd04c627042ef4a258032200457a8918938338e467246cf8bf61914081844305462924236816f089604fc50086cf0871232e1da83768d43040c2218e2f087110962128873003210946c289c111961a8442749c190921b4e46589c110a913ce05b86d2884b00642798e45084a14cc5398816884b24942128d7912b9109649285331c8a380c306863912ba23fc212844f144913ce00c84f3100232546fb88010a6629cc4014c95921a14cc4e08926942b10446df44f3803213cc50a84e315eb24d46f34ab99b66109a279c4f30a662024539c5d119a638da50ac40d1bee139c50a4a59900237da50ac3dd0a66098c64186690bba1884330826d07d2124c6de44f391ca13cc40448d5992a2962465ce610fd101a609e8141011e01a2194c00f004a0ca2324c1ff0c9212c2396c3dd1571138e47b84f3103512ee24c84971cad068e15181ff09ea12bc258831d0346395a254c44909ea017c6be4269889213d4008805f064a37820ffc5270932386a009c2a305320a6c009826903fd105e0608e62872f092c16240198546006408183050736112427a846100fe02141b883b7072e267418e831f064a147c292852907ca009c14e85af1b8a1334271439b80f638fa1cbc3b106e20e82182c4f5072e32f216ac047009a01c403f8af483630f6c53940199a6a06c400c40138092004c72f41b1864a0a8c0d882d51c3603fc06042d584d603020d8c3250cf500667398d35064a0c7c18e8e3d089213d41518e5103620c1416a82e505b21cb400c42d589ea34d418e83250546112472881b1060a39cc71e88d505aa0a5c2938269038212c2182cdc503fd006615184491ca213d471e8e491cae07fc039808500320f541d38777024e0b6414d41b1854611247288e7308b234d4192831f063a38f425484ad082e0b9416a813d028639dc07e805b142a0e6c18285210a7612ec14b83b9036207fa182c4a9060a138a20bcd3509520a8c2248e511ce60c7c192831d1c7a232c46a82d91cee138c1828521053203fc20b43059c92395c00a83e70609392601083e71c9139de01c85af1bfb394c14b48d58546112409e8a3f160106c600b81b103f60232182c537060a00e401d84cc91972354465841301da242a46ac8bf1bfa235220bcd35063e105c0698d9c9ceb11445d241ff83fe395a739c58d1c7939c6024801d1c3536765c38c3104ea318269ac44909ea0a8c6ce8dc11a6a3784738805f0a7639cc724801501820a040e084b50a4e386c09387769ce7112427a8de11ce2011c02f8e491cad367627a8d351c7a112427a82a31bc2011c02f805b1b3a39d47398e569ceb021400c83d5074139ce2c6802104d2034c060829705aa0b645804d9d9b3a020c0fd8e569ce30a8c292852907ce12d407f86489a6b009400884971a6939be226846d0c8e18bc736c85b1cd20f846654e6b876a1182734c451089e214a0ffc08303fd399e209840b10a939961518e1b027a0504007818100d1398e1518e4d0532057409e4e6189e6210272fc2990536012c7294e5d84c6339272dc04900960a6a72cc07100f606446484e578546394c0138e5581fe386a729c26904d6009a728c049008e0502672c53319c9393e33c86331a262282726c13d0282023c0c84e4b849e209a6f0cde1075138b6400881b14aa22b232dce2d0a66196c47f4e498a6e158413484990a55391e27688149c8b209c27988fe9c8713642ad489f88a2227a720c0eb053138062578e01096d38fe043816b19ad370627a8dc09c7b14dc27a8b14885703ac21546ff8886050409e86cf06e2268210cc5330ba2175c669838304e21bfc10c4e3b8706180416246ff809e1bfa71cc0b102de04f271bc1b51aa938d627687fe9c671004228846c9c6302e43814e2f88862c0c6b184f5072d38b62768826860b1584013826906091b9e26886e69c5717743164e298c6e18bc665480189d613b44004e278c5e18da410c4ed09d22082647c8a7102a2534116c24f037608b2373c541191e19a428586e6941706ec5054ddb889e376a712c2af1aad36e605981711b71388e22789ca9c4306ec7064e1f88a6113c49b4e1d855e34fa70dc29d0532090c0ff4e198a420a6270bc1e1185d385629689be9c2703ac155829a8b3b098c059859d0241384629689b89c1f101c4844e0d8a66282a64ec2af193936766ce81fe9c1706ec704c2af0459381e1f0890a825704ac11b4d9d89323672702c31514e52c562b08b14865b00cc1964e0387ba29ca250c315094124c622989309b7f02dc6df4de982ea36e2536c5831939130e288851509850fc664c83f093d312dc258832513d11dc66e58916872f0a8c2208de906e2040c58184370a4a14a43248299096a090c1cb832503fe04fc53680170ee1380629386489bff363c5114dfd8806231a539c53114e537ee2988dfb0c192dc65b88c829be3158415181031be129b602d8a6c9bf7189c6a64df9993235326fbc40d1bcd37d60dd8d5584c609b2581c44305463552186c30d160537ce14f8a1e9adb100c20689309ac7358c6b686cf0546) (ReplayFast.packedGroup 6 0x18cc39680eb05320aac2c24219915e14bc151810305320aac43981bb043122be27888268433110c08182630546086469f81ed08962802405c32510a2202c0dd889f1c1916ae2d583be913f13c4404489b8a5e26e222dc0cd08b5184618a88b688b7116c21343258c220c9400989568dcb09bc71583fc8c230c94434881b037613c4131852f0dc901be037861108a9138e15180211ca9105e1318dc6864b105c2c4853500260a8c44d84e310da14cc4a6893b11620c9244dc417002622bc44d85890a6a227c458c4e7162a37ba44fc52f05461744669862311620c942798908864b17ec345844f0b0a0aac33c86330c5a1624689889f01d6012c66b823b05de05bc1928401195522c66fa8814915f004c44d852f104217ec3168e6d10c5226e20b80130546040c47b852905320a7470d8017056a0aac29a8589088627cc27381030a5e13ec6668a4506e232f42258d3e8dff03ac09e45e189a61782347cccd04b5138e20b88f70a3e14a41f282a30206386c00b800f05320acc15a82ab053a110c2c481a309c603040b785590dfe0ffc65e844b0b5f1a3c2c244e385460a6470d82d30042068a20bc4e30026105c2d78def115e376c4a88e1c8b5f004c20b8def09c616bc44d844f0a5e387244fcd131c26355a44dc01309c6105c6f788151c42218a2d7cdef0546227c453852f1c9e34fc07582ab05320a6c45885210a4e16bc6cb889a8fcb0ef452444178026208420b459f81b22de220bc59f09c6105c07587e5002624ec68986350c1a2546299886c8fcb004c4a6459f882e03ac271859f0a5e1f9433c86331a261cb448447e58a5e17ec3458af48b3f14bc72788a6882f004c41080130b3e138c20b844912a21f922cfc0131042167c20b844912a339644a880b104c2339244fc44f113d167e15184171cb209ac224899d0a5e167a4cec2ab19ae01dc043819103452546151813d1c9a021c0ae8cd6882f112420b47e590621f9473486c08b3f167c6c644e389c6040c15188f70a520a744a8839b1435254622181031ac610e247bc44302060a8c4f5843b073639aa271c4e302060a8c4ce89eb06e20e6c2304005800a141a45ecced147209ba3b5c5dd0b71105e15184171c35116e71383fc87930ed422d43c187820f2233dc1bb0dc9187e3ff8a0b107506c618a81b0860b0f842268e291a2501a6007802100d1085605b8c98834704f44b7813e80330f6c30f4013860a0854081801300321b6433d81a309be20da3b3c40911791a8620288c6860b14c410a81030026006437487e909da1a8471e8305034616242258a6c8d43085433dc2a30206110c350839b15661a8400c84430ac20a8c50f858902060e6c230807f011601e41da8cd70ed610ec169851f0aae156426f84188cbf135c1288a508c8702a406944bb8c8611b2212ce2718fd035e65383fd01ae11ba10ac01310d2085400984250026218c0098841109e0ef442d840f1cdd109618f826909ea109415184df1c0212bc02484bb1cd211aa2efc3b506f1176626b824d14a1085641d80138546177c00985891c7a085408184430d42176470d8e650c93003c33d45d98886040c151852904d610ec1da8377002201a60608068842b19242ef80130b1238f45128215100214cc33c862b0bb20c9448945d98a6617ec322865f04c6176232fc92d077a38ca324c5df0026289410a85891c7a239447882631002176622783dd0a660a8c32f8d3f0cf2124c15586330e5a03ac70c864889c7040c22182a30bb100b60168140864b24240ffc3e1089a332a009c01905462894009844302061a840ff844b073611ac0d18a1b0a5209ac21d83b506ee004418184e300d1004e51282150032004c3b388010a66183431a85630bca17ec34585fd0a7212541518ab9192a03ac32488a7064a2052324c5330ba2188c2b185e505460f7422786490ade15ec2aa83ff07d638e465546498c9212c41308dea8ecf006429c8cad092a13d422482691b8212c425782d5063a395c0cf84c4802714cc00988010bf6158c30685fd0d16179431a8923054625443b380eb114e20540ff8325849e0c923b3c44f14b1004e27a8269002603ac55380490ece23da553caa71c8e113c396851314b1004e27a82a30025254639689508ecf0c7c25784bb0ece11aa47bc60d0c6a23dc4914c9595721cb44538af59c4a24b255cc9131c462272559ca1b0a5229ce735843a94370a7450d8298882f003c010841694db13642fd868b14b3272c4584a258032270626c84df11b12576010802507cd2096276882491ef1cb446748ad816e37e232dc53314e5176629483e51c36003c20b44e3939a12ca10ac019042a162471e84e30a6629cc40d432584c63554165826f036605bc05884b10af604f210ac95d09c6196c2998019115a17ec2b185d10d1617643118325042a1a8422589ca842b206c456824f123223dc27182a303fe14cc4a383dd138207b410a82170366013c25884b30af60c4c5598140938314cc14d82ab1c59257600c865b12b9004e70081a3063a020404182bf002525763bc81a3064b13644ad41a3889213d41518e01063e0c9416a81a28fef093412887f68d83092c67f465b803203ac081865b0b1238f436046cf84c602dc67246c18a66138c30686351232251c1ee8ab88cb7246408180eb0a66251c40d88ad07ba093c276860d0c6a))) (q (ReplayFast.packedGroup 6 0x2dc57488af010201cc01c8191016e0b4c56b8b468e931de401d803708a22e6406c8aea8ddf040c29482988db30abc388453b9a162e2222dc10305170a8c14c40d78dde1d2c06b4261807200dc61e82751731035e13087790dde14f4296803b007214ec06b871f098e133c26d874f09d226fa06bc53d0a7614b401d803901ae1c8c26384db1b6e1d8a06bcc8307b6035a132c2650515098613087790dde1b643be845b04ca104c34387488efb1b643ac844b04c21bbc28f89eb0d56098c694874b0e911b6622887788d0f02dc3a043fb87b60fea130c7790dbe114437784070a7a09843bc86df08a200e4042808108c2106c61e426184c20f6c36c42618d0e09d41308c828ddf1de43be86ef0dbe2bd6228846a8efb2bd43b6877d0eae00dc00a80090182106c06680b715d12bd63bc8af508d51d663bc8451089e1d6257ac53908a21d9256fc4510ed92ae656e8ab3806e078c576461f892a00ec01c861e8efb1d2c3ab84010ef92a9e2228d98891f018c24746e7888a1b9a1cdc443073529b62c58d5894b313e46c5436f88860dba500c4f7140128d61538a34874b077468c43a3874a15ec1d14a5584aa094c04642159a9a099410a40bd8062330405e4a518bfa3592525cb4101b22e1a524c239046e094c1024a39889e161202cc0591b3d2896023804d0751286e024804d087525ee153818512f5282e4f2815d02c604fa500c499037a12c24ddcdc5040926e603b8ce6933f05642cb499d828604fc4a8c09f139924b60ee8c26921b009c07f8e5e91ff160c60248f78ae6050a03ecc3f00fa2fe2458c04d116123560b58298919f25b421c436f82020dba45bc461087122ce010899e91630c0c01348af915e2c1c06e8ae8915f03640718b5c913f090c102489b9c3e24bc22889488b33166413642b58a52149c15a40fb848a074a057c0fb027a056c057487d855a0b1a278c44309e121d663088278b0631aa278c3e5020213c4465843a89e3110c278843706ee040465a472d8e5a2d1a40ac2af102920760da89ba8ddb1bb46588bee8b6306d42d840a9815214aa15ec07700ea0af2376c1e50dd9206e62981e1186d2056158887c8e0336b4380480b855a1614681828c9013313c0f08c348ecf018c3a6428f8a660a3a396c0d9171d1c06481845312191bee20787668ddb32c460e46d180620302341c2b110e918d62238dcc81430284051852a8c5709f42ab461f89b214e4264460d83d6078c60e448f8892123a278c4430869116e38084510df5115e37685408797094467f43c389d6158a1b7c3e5086d07ee275810c83630acc341412787c60dda034c1270362004c22383ff0b16061424581fb09220f0c1e582a308c6040c034813f0a32017c1ce8b52845b0edc1af4219874e261c1b78cae836306c409382178822102c48441b1836208b20f6c3930b0106c6093852f042e116c00985870546111c29a882103da3664290844b036218d4075821911aa115a10cc85b0432218a22dc40511910e6e081843a8623312c2818c66845b22cc157822c858b01dc03a82be845b209c439822d116506c600984470546158450d839b02fa06c215ac3111ca506ee22981ba80d3040c15a8068824f049c410889a84d70abc16241bb87c233220d8c26b027d049e09381b1037509ae2238581073a1dd20ddc8af10e624946fd89408363183400985870546111c13581b1030a1b4437380eb0522040c51f82ed038606ec22d88ce83772424404884f09a606ec0668b670aa62da20d8c0130546111c2b08dcd09ce14840f681b088af229c1578c8e842f2274404884f049e382a0f6c587082a292a0d8c52f0c3d01a60098447054601a470d4127824e37bc306892503da06c4278862a83db0a8c0818e1b0026111c0344127824e07b20fdc2a301fa0e6a0f6c1ed056a22bc29782a3128208644a941ed915e14bc1518941116608644a98e4b104e22bc00984470546040c14c8e1b053a0aac0fd81ed08ae05f409f804f1c76085a33dc7f30c35138e29c872c824f004c22384e30cf6049c0c286e70da203ac405845b87ba116c464480b884e2422368c013030a0a8c22381a288b7114c22d442788a60f8422d41278cf62084151852f0026109c093852f04322322213c2191211049e1ee841f0b0e111c15183c71b321b9c225815f1436118c0758127076a109c1d186d10c6d1cb62c384150d1713742aa467b904219ec15a868a8dcf161c20a8ade8d1724b44898dfb10c50ad6151810305320acc15a84568cf718d4410852f114e20541578a5488af0a8c73880130206386c6678017011a0dc422b8cbc8c6b138c00984470546040c50d817d034518ae4928e0511fd06c649781b111e518361518013088e158427d8dcc89e30f74703432587960f0c046421988a61832009c3250026255c0098325043213c44108e1089e335b46e54325864a13c4434432584320c94206884f113e3884404460d87c218346f186350556390421344f1903606ec27886e704310ff66af83fc864b0c9410c80131042379a06bc6690cce19c4310862b0c72035a192c219064a086429787e909e226e21eccc871aad0c96203840f108909861ec866684330c940098963064a22bc10c881d1c4221aa10cc325104e08641308325115e14bc33d832510e508664058325115e14bc151821912a6113c2fd86790d16) (q (ReplayFast.packedGroup 6 0x26f43058d3b0332001c09d81f1047e34820a5c06d01be074402681ef14fe052c12e823f150e09d45ef41cf83a233643ea4197950a0b443c7414b81be074454282e1039e29ea036ca8b0116052c12e806d032e29fc0ee8a7d150a086c1688a8102760ce40038a8e832f01b42bf857b032b1d5c2f682368297022c12d808b01be074410389710afa097410f8227150229f4021819703ba29fc5428ca505a229ec0a18a87029616d46a585b30ba6065432b8a7892e3022c12e897312e20b8c5424b2d965a2a1a1b4c1e303d20da453f4b2d85ae29ea55fca8314fa2a4e11d8bec9523096c10381f0951f2a4c5464a79821229e24b5c20d157d037e010896b14fe34b4543896b14fe183c53b802101be271a4b5c60f14ee2a1413a8a8703a22a3c0f0896b15052a3e11f8d108f5301441bb8441086d183e0e885cc8b6f0d3433a413b82762a1a19cc33902ae05345438a7b17de1ea219cc0430b6e183c0e883390b9a29da527c1e114fd08160d6820488ef271c53f41d183a22a4452780e702b629ea0e8c47703a229ea23bc477152a037453b8a850aa62a3c545814502c229e40208d331a3610741aa8b2d066d2a3e1a7841c83a311dc54a81d1150911de04381e314fe2a3c23b8a76951f037453d8a85018e2a3c527433987f20ce2547cc35152a07460448075010e32945418503151e0d5c0e84c3580ea021c2808ca315052fb610d825a95270ed45494477938e008406943698bda29f217cc2f906d1037e5f68a8f0116021c2c18a9308c211ec23b8a7b01be2a425f6c23d0a062a0a3c7c275150d02a605380a8850b025406e8a7a839f03745ef4195839e06a40d3819f045e0a8414b878f034e008453d820715020a140ca8bec97df0b445424bed8086343c69d8d1702922f7e0688a76965b0bdc5444ad98a062a3a09dc14b02aa054453d8a77027629e2568c50115292afe0f28a7c92b305142e6477188221dc243cc2af10f11fb615782b10fd9219e5ef80e116b11e3607080e501ce2b623c5c8670f1a02dc3c54867816602d43ee419d8a6e067220dc41b14ad21260078066865f00cc19744078a6a3722201c53505062662200c53508062124200840710a121262018535157e2122201c5370a6a219c424840303722562433c5370a6a10042038866957f100c43547bd8f7a30440ee8c348f7b078c0f48bee8f3b1ef405b879c95672acc0f181eb157d2ace5598ad0963b32e458e81e116592d4e5f68b5288df05dc693846e98a70a9c05f4c3f816636a261bc0311acd0d161a284ae973f0f6c20183ea95ef02e46724a6b87ba02d41f5411594d6045245bcaf7139501ee03f807b009a012445b4b3b808e012c2b78573046d2c760f181eb16392bee107820b161d2bbe27c8c9a803f0a9414f801e9557036459d46f98df22bba08bcaab173e045c57d4bed83c607ac0f48bec95bf097430642d589ea0b5418f8a24955b045c5564aa395462b7a612c07f00f61182601c04b00920a8414d49e989ea27a25fcc4f5095d2fde11b82391b421f52083c2a1020e07e46fe4107804e041c72f4b998122019a285c5370a15210e4288315108521be0f784c490cf06e449047eb90de06dc3f547e390ce06dc3f14819837206d440c450b844a070a136c50b04d9245e0da8537122d2e1e29b853509c9245e0dc8804909314dc48b81b9109123ae0c2848a8f8313a427588ea8f431f0405b87a096f330d45c5827518c92d7627b84b091ab059446a4b5396a607840ee8c0296a72fdc0f28c2482f311a40bc4b418af615f409f4b07804a007400b800f054637f21fec3fd0b092c1621f844702151fc62bd857f04691f5e3f881b90fad2be627a84b6953b04640898a9c90f30ac443c4341875e0d0257bccfd0e792bd6243809709152b7e56f8a8a95af2b5c53f411595222be408a8b0695bf2c1408a8af695af2bc408a8afc92c3135c4b04ac3836a06dc437496189a6258234cc69901192ace0f08ac29013039c06e8b8688d7039c23547d1834a26123d6c2a7027d07f60d681fc8f5705a42e6477d8086010454f4779985609d462f47638fa205dc3d642b5856a0a5a3acc49509b212c23abc1a70482271a3a7c1d7010e17321d9c3b306120caa3a5c45102ee05cc3d54749816e336a0d8c29f086e10ec1da83030362397a1ecc40707b11c461ed840319e60faa292c525086e10ec18788ca8dbf14b42c74395806622c2198c39506611b6632284ff08d918363068808814b00dc72f80a5004d04d60fb8012826704d4099468d865600940ea4431814a10c2167c2d9059e1602343c0e301ba2b82235c0dd16cd09866ae8c931445035e06088ae810b0984042853d083502165dd80850dbe1a1c042876d0dbe035c3bc87230db211ac63c870888d70214130876d08d61d6434685530e911b6613187110db222f23a4c6df04c6000c040807304fa1d24683818b0886287c2738ce48e93037465d468d810a1db41308039006e2b745718553156502163bc8af5019a021404084610ef200dc56f8281171115363468d5684c3035c3bc8037177609843a4854d0812292a2a6c76d0ab216242a64749806e104c5254261810a020423087790e921d2c6418667190a1d3c22882611aad1d2e3a587498ef21d243a78451080211ac3ab474f8e921de420787408e932eec042808108c200dc3a486df0e82) (ReplayFast.packedGroup 6 0x16161588d5689e30ac42c2449f804213c202cc2a700b101a624f806880030544000471183c2298217cc38105f11bfe2c58710829311140a4437d808e0df2198c3ad06611bee2c38aa68217049408546e9807e1df2337c2a31219197e1528a488cbb14e46cd44f1801a13c2327c8c508a223322cdc1c3038e06843f845058a5a14cc43244a182c62912237c24503ad06ee0dd801287fb0944237426b88a209aa0ddc4f916290016002859b10690016002886910b61024002886910b611440dd887309422104282852d07ae13f44df41bb90b600144348451037621041de846d0c8e18bc32e41bb90b6193c43183e107fa06ec224862d0f3e213c3108a6a8c9f110442d864f07fb216c06685890a6a0014434845107fa332c158862f105a191c4f98cf502ae1e7a32ecccb0c9f0f6c42745d9819a0a222cdc3cb000a35d443442cb8a060b2a2a6c3610cba0d7a283c4dd0e4112860028869077a135c1eb42f197d2154c5ee415f82be0bc2144c2b104ce1532135c175116d0016002864e8433373c02840f98b16111c15380f903e9001626b8004819f111c66e40058a5a0014225854117a619a4155826b105a0ab441a858b019e061406f858f054e061422380050dd2139c27684eb0ece1fa4420855f04a6018c10c8289027d033e29680cf0ece17ea135c00508962f4c13582af1069123605886fe84d714b42b087670b1d0016135884109d600142c3810d10e509ae002858710e60434662883b1b8221c2077c25104d5001642d80050f1e21cc00184ed0fd2331429b84e709d6210422289d5105a1d9c64d88350df61e7a002c76b10da03bc3c0800507fe1e3c439853f0cde166c28382490cd2197c41a85d90fd20a942508841088a13e42468867030a2022250c3ff0942213a433c79f0f1e213c05f80b5050226623b5c7810f1e21cc32f883510ce033c3b5486790ce13dc32f8835054a14dc2238c20891b0a9412484450b02033c0c280631a4a1232433c78f10e603bc00283ff0bb21fa23c0c78f0f01197e3c7887301de00141ff865e9013018c4ce8238870b14c41c2478f8f1e00123dfc4f90006375a3b3c4eb0ece11144204005800a193e439887109c620ea205c0cd080a2ba2002c005106a1c4432780cf0ed6102c6628e148ed714dc29687bf0fd213dc3c484450ed6163a3dfc4ed0dbd193e327878189ae21ca388c44711d5193e26785550a7221c2002c2c3000a133c26b887304fa1572002c64f01de001443985410cde19cc2cd8605190221f43f4882d0542158438884e709d63314420853719151c4600288730a8219bc2cd80ef13c10016438864f01de0012327c16f02e2122c223879e800b14e42aa84d9198a09440024505907621c42688dc110d91236124824d05de0a943f440ef81de213a164c4f913a903be1dd853101de121c22384450f3e210405a84eb0c9e329c42d40ef8f02210442d83bb088a12340b783ff0a620f6c077879f016a0fac31486230c0a1e743f484f905921c4443942c98f3a1fa406785351bae275441a882d0ba20ab428282c88f3b13b42e840ef87761114246816f07fe061441a80ef10e61e3e20a883a8a8713e40018c9a81df150c33486730c42181443e8d09105a1fa427c89d31be20c4c077478187fe13ac41d84151c2221ca393c5370e4d1c4605a84d70e211dae27588408ecf139c2768cc51a5e1fa2205c40b10b503be1f48862819f1e7c2b0855f019e20b407788628df705c42a187bf10f90dce22084f506e60c741d446a18df61a8445f4699812a0642344c0cd04f5169e06685a68caf2f3406e8b6c8baf14c44f344a399d609da136c1b90a66175c2b1861d0bca09b4251460f816e2012305c2ad1aad0b0623181030581174e18f8af884171e044de404f809e082c03e40c3801e030a047c79d016a02cc426406b811e01aa1bacca106b20eb41ba45bf8112299209ec13f005204f22dac02f00560502085c09f02b2042a2d3c0b301d21dac38141498a22146c0a4447788ee07940ee8bca88ef2f140f08bc2838b008400681c4882713bc4784397855204f21c2c0b513cd0cde19b87b90166211a19bc0b5016e1e62076c0ed066e1044209890286d301341da8a5c867315bc2be82ea866f03b419b893683270f1c0c9433781da103c48542fb970a036459f4285925611444a24241949603840728ae283eb162c15389ec83e313e41e841ef9012219a0e8c4f70969073e13c83f50b0906661578396832f05ac230415789f2004a0a5c4f90ecd04ee0ab860681eb02fc58040df854e0bba02ac385084203d42df85a700a901b62b888f6800f01b454180070c1e0a1453b406d83ca07840368a7d033e29fa036c00700ee078423b4007800e293c0038ad9000e2b4403680f7151501b609d82411502010c1228a870116052c546806d15120bdc06f414b9502010c17d80df81be074419b8d1b01a234cc0aa8a76827725ac003ca8306d22a54003813b14fe12fc6a5413b9506052c540813b008616d42e98199032e08fc0fa82b1150d04ee5428a830d1204ea0cbc0430b6a174c548414b83ba2afa0a4c4f90f1101b61a98d1e800f01b454581d102962a340cb8a810faa073c01b8a77000e05240aa8b2c832f2a2c0a58a8d03de07c453f8197000e256453b41f180da074401c823d0d3107be0a58a8d151607bc4478a7e83df))))) (q (q (q (ReplayFast.packedGroup 6 0x26540ad82ec918b02e45cf403797c22f745588bd917b600dc5ac47519bb61d4221ec40d1c1d04161508023001a1adc34a81f7020a02321bbc377087922de56b8a9d155a2e82142c285089e24ca45ac01100c90fc605c83f091630614009486385521c9a3f2c09f16811f8e18e8bf88fab13ac47247c7892a13123d3c4470b16331a336c4f70f110f4e03b808b07a50b36166866c8ef3298c66f83d2822b28fc08a477780ee019a3b6c3b307451d960b887628eab24e44aa8a2312391d4649889428da701d43694741886a15dc295406186f60c840308de08e7f11840b2843a8e6b1e9422987a68e6303745c2472f8462219c11a472b82d6023236cc451194e188436c4115813a045212bc25711691ca61de88b88c9f193c2278453118d1c8e154871f80c6112409f40f9830a1b1c07c86fe86c711241b14719971e03745f241ad835a080a2d3c1730812169a385c0cd17151be603c8089031111ae2358bc901c22d52377c97905d900ee01d814087370aa41cd42f585ea08c2372c06507450f8e13185e0801300241f144a18012128207cc00901f10da60048368872b00241ca41078012041a36bc00913b51ade0048dfc856b002415a46ab801229520d8c009036119be004866e8d470024458432580120c921e0c00907811a7e0048e528d2b002472f4687801227a2340c0090ea918f600487d48c3f002452f45bb80122682046c009011913460048c88804f0024013445589d61f92034c2c900d110e64ba84388857134427486de883b13e46eb43638552018c247814106c610aa1f6c26315ed0e6e27c8063046d095e1de88be838313a4147419385461bbc1cd40a9854627f2042ccef08e502060048b0313d607e41f1403b933e050a01cc159024a062201bc3f910c5005e04a8d76802b02a40684009807200ec0048015080a1d4426e871e802b021401d872309c61d92004c0090102005406081c1010a005c01b88af0326061434a8d0c80730704040803b0b12155429c87510eca070400b8039002a002420280c103262d4a0e0c1c1007600e401b801500121c642a9871f0dae1c8c06080b7019a2ae20e0c1c10c7a02120e0c03b0e32095a00bc085002e002401d81c1038e187c1f6800300721f1c5dd86950e521c6426f819316390fb60048017038e00ec30f8751080a1d920c9c081006e090417088ae81930a0406440d7889636aa064c58b054e34e201dc03b0e5e00ec38f8411010210743918c830cd2188437c869f0192061404240c9806e005400480d6817730640ee8c3c810707845b9407393e207844fa403b810a0a040418073007200dc31e80c900761db40668b6d03c207740f18b7516ca2e2c12d822506ae0d540c98a97170a2e041c3873e80770ffc01c8037190600ec05d80cd03c62db2064c015001211e45ab40bb87fe320c33486210102020c0398039006e00ec0668b6d171607840ee835706aa2dd45b28a6d170a2e0412d822503262a5c1c38454807719c42dd86690c42119401d80370e821a041f680c901762e0c13a8686819303245c4814d01d10fb60408037016202d458081850d5502ee2328081006e005400483ed168602ec29d4687810232dc38582d7192d1a0601d8039006e2db46158c33019203641f6463d8102002401b8241002a02ec0f7459f819a098c37242578e3e1c8c0408073007600dc00a800901821b5c0428777048202dc0c2833b0ef102ee0c280ba81031adc0408a3104ad115639887350df21a8a12bc45504ad11de2cf8b3484af11dc0f08cd904ad11de691808308ee11544e7825703c2079463b44db81ca03845704455802e1cac00481c70102115435b44778e56020435b801708ee136c45b447799b200e4073847689b7261422ac4df0505095e01c825701c230040ee8c2284af00e401b80f396c607745b54081802e0024040803900e6020c12b87e2810300e4041807304ba1adc26d803704a21154141808101e62eec34340818006020403981910f8e062222ac039010601cc12e8bd716a50fb635484550c7a346c340833507be0fb245bc0370f19223e13188ac87cb0f945c8485d8552018c27c82388fc707045a947c7855213dc31a477995c62cf41fc8b428e1700ec01c80370e151c7629c85588e33105404246b7810601cc12e84db010200e401b82bf04a21ada385c7791719136e385871909b61c74041807300722b7a26dc08300e6002400b84db04ba071c55a871d8e3a02123c7c3e5171d1c763e3878f0e391f1e38584e30e3100b6018802c84f7073413d47c5863e2fe2259c5550a3a12ca37cc0b5173d046640c87e28227044c37c41178f8e114c3e24113822e04640898a9a90ab39a442a885c8413082455d487d807e0114552487385420a5a438c3f707ea315a436c50318b50f961f283f907ea31b21f2cc6f07ee31c21f1c3e507c6009a0c9c4f9032521a662383f716e9219e01581c690c71a044c1897690b701d404483d490ab114c42a484f853e0a5a420cafb000d20ee2808c58906b0fcc1fa8b8c905b05941da8cf7004603c2404c06309f23782136c4e904d919e6275867884db134c13644a389460b1a3f8cc930d511fa60708ae48f4313a4674479f89d209b21a2c34d06891e3e29e827e8f031e8405a80b310a10e1605983850a1a33923becb0903d62bfa3b5cb0901b22d7a3b3c0a71a8d) (q (ReplayFast.packedGroup 6 0x1640df81bd001212b424789d3075a01fc0bd86ab0ec2060404681f7020205040c280271012028c4ba41018c0a0dcc284407f80b20aa451589510e3d0166224885d00b228ac154871f013e018c22484f70a7e149424c81031081016627b853702010026026806308920aa427b8a01092e12d4004800d0cbe12dc02c866f05b214fa026c04d00e201fc36382ce8013125c15484b5001228ac04f871e8013112429b84f700121d84080c00305bd00260bd818100c6125c25a88eb037e280422484f70436043c04582cf00a2002408088d4859f052c247831f07a9043e29b810f13760b3c33743c189f20f0435486a287df0f040a5412381661ccc0b9812284e309c432985e3094a189c1f7422b800608ac0e148bb8d4a10ac3c0478f89d622ea079c0f3126d0f961f2878e8e570ec439547b58f6a267a4fec41f08b1208e0c0808c8fd71fac41149f3885e1162411cac310451fae0dc87ea93e314e4721432583ee07e413483250d45221629c8884917b098c15788bc898b125426c8539098a0834045833f1b691a160b88c3e858b0b1434247f984a209343fc49ed837e06f401349e997ce078c5e749d1984e078c632487f856221fa40dc81b03d6078c60f476389563512343c687106206d43fc43978ec60e5c0b988aa930b039c0718b4691f715cc2b7825919f618f411b48af89b22d72438c805036a212a41ac01304010e9e023804d074d1e6e27a8d948cf7162c1c0c53711f50d9e1c0867b06cd0e061c083be834b25740d243918f36316a0f6c39103d91e6e4388b7b07e62dda079c0f30f3607940f08b60874b03941d280e115b91e363c688ae81e71e6c1fb80f28e33261438c43e5906a0f923fac2510fe91fa604589d08e5b1cb407287e88fcf050c3f38140939f1a6404389ce93cf2c74072847693c31d5c6a5822e926b08fc43948fb89ea322a46ac44312e9221626c855690d728fc6b98b4081db0ffc07c80ec90a308dc00b8238908313dc3ec44b59402009c0df862a893313dc24c81bd096910762af844108391f9e0ac86988ad711242b5412399aa048a3edc1b9036e1f6a3a5c1b90fcd11ce239874b08d90ea61d483ce8f6b001c4208211165d005600a8cd101a11d96186837a8e8315bc2be82f2881f21ac20788508e4b22e418a88c08db307e4583405f8892017c6c9453f80c60aa42248a2b0a7e04fa354c44900be3642330cc4503ca301221ec43d126918166ee85968a7f027c36845259b9e1b446f045238a36368a246c0251b4909966ae848d04c908ae115899c8997070c18d41cf990a179c0e7449f83b6330a24dc38b11f50fa620486d880c30044030439785861d92191c55f0e810c6e26b802d17521b7a172c8d508c107ee00781d483630a9c4bc414f829e126a086c2a90c09041e354849080f72c6c0f28b3880b314dc25885230b0100b603d8411020e01640e884951246135c29f86690a5a0014131810700b207442498661005a0f74075c1fb11e1016602c807b8faa043202cc313005a135c29f86690c421c941f481fb11cd00b600284d70f6a041c22182a90c0a0c6c27b80ef0a7a00b402c85410cd217bc53880b1072e03ac6a7810d09d6221202cc2a905ce08c46b782e4805b110c27b80590552181459d810300f6132c194802d001206c2172c2e705ca1bb218dc7b50886157c27b85370f1203ba083c801021901ee221849f00f6040c29281d106460c6c3408081020e1a7c0fc816b0566246a3dac4d70f6a1f5436f47b589ae150433485dd000a38c408684eb0f69276e60681e51895275659081dd162524b64968c04937f2244219814a87570f041d549bd89d2207a035c06b17e2124224ec1a50939037e6a580de9243134c490425f8056097a4d0c919077a2392287c50f03fd24d649a891890131124404422d845a15324cfc84116190ade6e882b7086d02160bb8084930b039c0708b5a875337941d449838116377a4bcc55f197d1a0e157868292eb29cc21b497397c603745c548bf95562dfa308c611117d25c6248848b01320ec41e8496b9a3a07745e8476b8ed6038c06e8aec916f07ac0f18c5b0b6630f2089c11303ba22da38ec5890e39256661880e116d925165f580dd173524e62d98d2d05dd24de63e81dd03c2300223bc93703c211da49bcb2901b22dba499cc63171209d461948b580ee021c0c5483b9b06062a354c3b1091519ce41d8c5d0a0631ea302c55f08861c9a284c101004d068642e876113a6052c0d0804b00660c0c1ca866f06de374a1f7c50907dd0d8e35483e901620d8a1d1c8b5074503be10b893309ae14fc339860501dd24ce26b853f0cd217740028417113924ae0dc8d54921b14b42e8490b895a274a3fac24d0fe921f642e801707351f8e1ab84e48fb308dc6ea82388f2b07845ea46b383c23112351c9d30d46052a343c1b9036e1f62082c0b5016e1e52057c0d30b9a029c057401b80360412040c6b3010101a622480688c57125c34340cf8b16033a054c4430151127e011849e892f125c3f142b5808221f20d8ca1b036109262c3862a82a7396c15a404f8492013a02ac15300a905e60a68178814b396c05241079806041a35bce5b0d6d240e639850318a9016e02d8d3c91ef0ffc24880ec907713fc41d48eb830a111c4bd809f0f590d8e1898362919b15bc2b9823084bf089412f48c78b9a) (ReplayFast.packedGroup 6 0x14d41ee80bd021a373c562841d15de116414289671a8a108a086c0bd05120aec0864289829203e438e841d051102f62c48ca9054a1c741ee814901f2137c25680bd084a107422c828503151096660810d81a6090205ec0bd08b20a1421140bd8b12043420e80bc8847005c0ee8c0e851311641428b4282931c742c48ca90ab20a2427584ed09d2108c0a488f909be22e20a4c0050e3a16242ac8149111e2042211c8e30292201a144c0051cba03e600284230b121c7429a808f01f210940dd80b7019a24641448888884b1c7421280b711c5109638e808f01f2108c05b8919077a11442048c6714ce31aa211c71d120e1c7405b8858881f0ac43f743dd88de352c17543d5819a2ba21b9c3db174a0dcc41f43ab836a203a182c30503fe108c28743a789b611da1c3cb0b10f50dce1de835086c7049405f4351881212ea095c2a90af604aa1a5c49709190cee29c868a866b10542c384df04fa32a20c1c1830eb109a65c980d904d10b3e2e885eb059e3272192c44710c50c7e28e87c480db15bc428806c863b1fc4381430397e6278217cc0a701a50bde24a88ae85cf15846f942df944a0eaa16cc4ed1391060e26c84c5092e060c67c42d58a661e740da8dae859f098c24f8e0c8313188426a8188859336242e642c18a7213643e342b396fa036459c421f9056098c10f427f89d2134c0dc8655094d09a659f85531695087e44688ad1231082e2ee892a840b22cc37641ff884a07fa024c4d90091080622282c883e30dac4ca82ee827b329c46440af91fe303a04dc1df0c8602ba00cc0191a99024e09f813d0126026a0b5c16b058106fe29b866c837b0a7c0fb82b30535068627a855f0a6e002400987a701dd062e58c81dd165506261ee8362830713dc019cd150eb236d40198d7e82fb34541a38db482b713b432d4151836e1f7a0a5c4e5028b282409dc1e5148d01665a986ed09ba0162097cb6501ba2f1a087c57d0ade1bbc3a04105930a27a2080c07710dd0316149889e81370e740f88a16812f1cfc22c4055875e264201cce67081d005e0878bcd029600e4560803f002e30bc0878bcd012e120402a818b067605140ad8c3316da026c1a58351185630a41fc82f70b2a0cd204dc10f179a025c00b8c2f0902015442d818a80ab043c5e68017185e120401c8ac1012e044402a83d5079e0ebc1d6837f1856082c6164055802e30bc1a88c29069630ac17b8357021e2f3401c8ac1007e1c4460e887700aa309c5d68125163e360406c810080ab30ac01c8ac1007e043c5e68877184e05446984017802e00e60878bcd00720d0c58f4039821e2f3406c817c802f043c5e6803902b22eb40c18b6d01b22c7c04d815d184e041405f811102f6224c00b8c1a8073060c4ac813b185204140c18b6d1582043c5e680971422284c06c8b1f006221dc61380c503121a6401c8111025e04c423c8483175a1604619809b00aa224c6168c1b060608ec10f8695040103160878bcd027630a4082818316da036458f8877006206840fa80c4834304140878bcd05ce060c5b68a11012e036458f8877184e284c0c58111024a28d45d6809b1126306c11d821f1069060e087836b179905f61b58b6c829730c44ac80e51ae62c7a09dcac1020a043c5e688770276081c4bb85a1184e00fc0a5413b821e2f3443b8c27007e04ec08886770b42052e303815502030544080413b821e2f3443b8c27070e00fc04b814b0c3618643f98607027605540a88c3305f22db45d684311859052e1df84651075043e0b780e3163e077c32b40f1870e16ac33b4097812e307404a80f0820b140c60e4097812e140c6174097812e03c603a80f082032eb451f8b6c81e32f3432b80e30ace2c7a055c52f1439028e4d289a30b01027e29b856a80ff162426f863080b3154c350893680a3093c704404d8012009a024c5390aa9009e08287af016620da004c5370a86013451582a90e3e027c00489cd073500260288565009a28ac154871f013e01240318537001227b418e8373091e0c3414a8dc3015500260268a2b05521c7c04f80490012217402c82690dae074418e802703f201fa02cc85d04760aa4026871f00a215940048537020626fc1024051809a28ac154871f013e0124004851d14b2014402c862b03a2151418e802703f2069c4d380ef102a09fc496407f99f6165a02cc051009a28ac154871f013e012403189ed063a0dcc24780591b86165a02cc04d14560aa438f809f009227b424b854500c60dcc028800901fa0c942c640518a3a2964290804d14560aa438f809f00920024031839b0ec206f44f68cfb0d460dcc44889350b2d01360318449055213dc29b804d00a20094011801106e61a8c242856100b1014602682a909ee14dc02880030909014603184f70e9a01342548449074e01441da808b02fa00243f482bf034101460c1817d055213dc29b898712f211f41b7808113da2fda026c00900a601442248063055214dc026858d03762bbc08680f104d2008c02cc0c100750136004805300a201fc24b804c80a3052c04b82ce809b112416a80590012014c026805080ff002426f8dbb121621f202cc00913da21f2026c00900a60bf41b7400980c61124154804d001201640df81bd095a123c4e983ad00fe06040bd86ab011a1d840fb81010282028c01180c081470aa42248063009a))) (q (ReplayFast.packedGroup 6 0x41c05e80b109c6037c06180f305b60b440a4806b02a61aac0b287ad017d054e05e82d105b636241b280bf027e040c16a871912d60ac4202888881871624061806a81bf162401a8491079a138c015815301be21240ea4153817a03dc026858905aa000c058802b0a6a03cc171822909f5030e06f80c303a903de2c48035000606fc05880f7116604964e6878c81ef00ac2c4803509220f3400181bf09be03dc271823314d2155428e80b10f1a074405f40f7806a373c035c58901621e32026c589006a02c40358023002203043c6403589c602f42c482e105ba00d426f85550a361c9c026806b007633e45a9404d8b1202f401a818505ba137c2aa851b0e4e0b8416982d501620d7c23d83e50b0609d201ac04d006901ae271858900d501360c280bd05c2162416a80b109c61964061864b03aa03cc5a984810b6e27ea01ac5890162138c01a803b009a01ae240832b078a27ea026c0bd091a0e1a01dc1d701161a3201ac187030a02f4170858905aa02c4271802b006a1d1403381fb01e500d627180bd006a0c0c2c482e105aa02c407980bd05ba0b4c0a4817f05c200ac246832f00060d646eb84d10442091a01ac185017a0b842c482d50162138c015806b038600d401d808f14dd00ee18581db019a0f541f98ae6806b070c01a8a6f019a03945b34035819a00d400383d515c2101410887dc806b1e2c0db86a48057001401584450f7e162416a802b088a02c4026803b024a00d427186fb0dce0f1c225818703b603dc1d9867f00220c6437240f7817e1c14537403581ee049401d802b009a162405e82d5088a02c429a81e7000609842458bff05a60b8416e817f06da0e641c980f30eae02fc01a8153087209d40138a6f0f6a06e4229881284eb02fc57582c90721098601581e7024a162422280b10b4610820f3c0f7024a00ec015804d0b120b5422280b113f6112c05f81db004e29ba0edc1b90f22327c43840f7824a00ac22285890b2203dc4fd8491076e19f40c38663074503de05e8125005601342c4844501620d0433a85390cb2155407b8386824b16240158445016201341d58185024a11aa01dc58900561114058853509ea000c3d3803a81630dac3d5848a807702f401580bf000600ea026c535038622cc27a80030f4e02f42de80d3007719ec16e878c80571624015804d00760c7c0e1403b8b12013419d802b0076079c05880bd1a960b4416a832d1b12173404b8c1317ea09d45b340b18b12013419d802b007602c416a809703b5079e27a84df141d076e16a8321036a1e2c59a81e703b62d3c59484df053a0982026c02b007602c4350804d053e0d2c0138b16869706d43c581e516690cb63c885a710310c8658b8c01059309343c5429f816200ac05e82e105921e32026c0bd1166034c1d38589038601245f986a11166034c23b402b81621624152829f064200ac2aa853917e601340f889e6809b10742c4855508b2147405e834b0d420b841b3832d009a193c5a6436797f206966a2836680570c8405887bf053e15a415280bd0b1214d42a5802b009212ac5f981a505c21e3417cc64305f214aa0d2c6a10b1207c423b402b81620a7c27c87bf064202f42b4841d0a6a152c0d281c70056351406986a1054a0e9c11a875708ed0c8619084dd053e1efc2b4841d0a6a02f42a581a509be351452081c7005610c406980b100760e7a218c34d0ed90e7e16a8459050a023c575432181621efc14f80bd0b1215541a5851d0a721f141198d45073e0c8406983a70b350a7e27c841d007602c422c82a50b120a7c0248a0f09be1a841fa87571a9608c21fac64f01750a7e21887050a720a941fa829f0372352c3a8818a886316242aa870507ea06e43a88b4d03161a840f284dd1a962cda1fac2d5162e025e2028409123100ee05880bd0b1214d41538449037610c404b8a2b083a018c170803b1a8a217204bc4310b120b5405884490a6a06ec153809b012e0c2c0e180b7123210240668b66861706d40dc860e812f070c1308b1714de2b6c35083f516320edc240830b0612025a240c3b70cfe137432840b1817e10c423e80b11042397223ec5890a6a150a130c1b5037220643eb8261100904960da87fe800302f40ef8b67022203745e482d305c204b40928c13126e300455e8bab0eae00045fd44798b4e223c48c4431854e1624001809e884b22d40eb442385c225aa210c0bf0f190e9e170878c863f137c18f8554874b02fc1c3c78d05c20e921b3c0d30f190d261d381e106cd0a7e1c381d903aa075c1818349001e1dda14ec1d9172a11bc427429b853e0a743b3829a86cf2c8c5948b27164a2cac070846715ba0d9c51f842115e109c60dc84ef062a09c21d2c3a5126d0eae0c286e685ab232416a85890aaa14e449f42d589ba24fa0a8c28902a2215a144c1b9075505ae03b816a81bf11bc06f41d19b9e08cc56286d10fca12c20a4ce5b0d350436246832f046503e66a289cc817b1624654871d0292043426f88d10b1232a438e80f9017a043426f85590a3a1484464828905560ac40e888808513288446041d1853e213c17582ed0476025412d8a9303a10436086827f84da0012086c005029203e438e8d8f0ea902f605e800501f21624654871d021a137c18982d5103e098c13f410d8e3a02f400280f905aa1ff205ec2a5029216242ac851b0e3a) (q (ReplayFast.packedGroup 6 0x110c1548103027e02a41b78437139a14a411c861f0b5102c605880090082010c3c1870703820012058c44300ba0aa4020803f008603cc06180bd153e282c55080b1020d02f607980bd018701040218739112a24642758a070a621992040c2a9046e08d44e687e680c71c4c15686fc80bb0174031877b01861cea02ec0cf00c6110c3bd80f7088601740318041008a010c04080f3020a04345df8bb1177a090c4f282b70112049a086c04100860ef437a8a070bee1a443058736820b018c08283bd020f0ab437a4105855214d402080431762088c10e8979176e14045dc854f178103de19885bf119d03ce02080430e1a1bc4275828f0da90206040844b0e361cec4ff8da70c29033e031877b0e7602f4061c045007e277430a86331ad502f639d810301630104022803f0086277430a8d430e0e281c38d40938126000c15480b0816b370c6e985968127161c022803f0086024c30b8d5312fa289c6a88d05105a1dd2049c05901261b5435c80b50db5024e04980b081431b0437840938546028415180928143028436a86b9016b14c401f804305b213b464640a1816e028438340978be60e0c16c40938082010c35f881d0ded016602c8787008200fc04986db016a167435340938dd6024c04b40b5854e000c058c11f0c69025e00080b7082a04f2035c0b5024101660358059012e02c402281ff0e8502ee20c8000816302c402281ff0dc102c60228041135218dc31184f2812f025c3ad40a18be226d204bc6e3111e1d1a049c6290bca105a035c0590efe1dbc3af800107fe010421340598f0e162429a8059023e06c403580930d2e39d43564093808200fc0b980b5023a17143118a2302461b82035c041007e00142ce86b080b324642c48535007e1b6c08f812303621a9a024cb3101b22dd201ac0630752274a015c099079e13e41d440298db2004a013c99913361602000c0350b1214e42aa8029097202f43ab80010056009c19d83cf00920c9c16a86a10a6a000c46b82f90f1a09a416982e105ba095c396890300b20c5400780250d6e21fa02cc3270b66271c481808701161844230845110d901360cf88668053162401a804900523514069833b0002009c3508092805300a400082d5017a009c2c4803506761a84015805905c201343218a3f01a617343d581390226008c04480bb06ee01aa026c0bd00020e1a014c001017a00a406983868053009c01a80590056162419d86a10a6a00345cc8a3d036211641fa4001804e162401a833b0d4201240158c53017e000c07c8001025a04dc4b78029143e008451e8939126d00060268589006a012407c833b004e1a8405f80030a72155429a87570972028446b800101821f6c007822f04a6271a026c0bd0b1200d402480f90676077c01386a10846016201ac027006a013426f88d105aa00ac0138035009a137c00286a1079e033439488c1172602dc0ef8b4a809b001416a802b004e00d426780b1009a24742288372809b0b540158027006a133c05884e903721bcc02680970186238c44480cd077a0a745c98c39182a28fc2e6829b04363622061c0b707c5013601a84cf004e00ac16a804d0163001448c8d4d0c4a18744aa88f503720c5469b404d85aa10240268d45139a00ac01385bf0b9a0f4c0eb8093817a1e341708476809b0b5405e802b004e16fc2e683d303ae00d4270834d01e60b8404b896a806b009c01580bd0b12013401a8093021a2d4c16d80cf0162298c1d7835d05761b441c340b18b1202f40158027009a00d4049810d16a60b6c067835f06c20c04562838681271a8419388d709a61c9463a40359a9600d40eb83d306be1a84339404d8b12009c015804d012600d40eb83d306bd024e0158027009a024c06180b116a5030e0cd80c2812701342c485550a3a146c15284f716ba28046eb8bf3019e024a06fc4511231033e013802b0b1217340f880890187298c2a6409385aa009c04b8093017e04c42218459128a0a1445b404d8b12155428e802b009a2fcc05884f7095e330436880d30125013605e802b0b1212cc66083290da2034c02640b197e622cc06989cd012702f43c682e113cd01ae2288116806b00ec29c84bf0aa9009e01a8027088e16240c28107054e033c37f802b0a6a000c3d3897107a2024c0b582ee804f00d401580270b9a0dac3d5807501120f442444027806a009c16a803500d6162402485390aaa133c05f88d70f3e102c41b406b806a0b5402ac839111e2302026c1d5070d00d601a8447017e01ac02687ab0f190136035804d006a111c2bf84e300560b5405e8489079a02c4168899508de03cc02a8b52816302fc2c482ef1a96023c4ea8583031501ae0268035087e111c2b484e3017a14d423f806b03aa2e5401d81ab12ba0d7c2a5852a80d702f41b583a4809b02f401a8447017e10fc271802b0b122fcc058804d05c211fc035808f163901ae5f980bf09be12346a2832f01a60dd40478348809b162416a802b006a02c42bf804d00d60bba058c4e308ea08b426f848d065e12041ac406b887e053c12f8447017e15fc2bd8a93034a12242718bf3017e137c2aa85210a3a0a5c1a28421147e034c08280b100d60ac439a40b1817e023c5a88b2a80d704541f98aa2809b00d422380bf132a1e3201ac589016200d407b804d1a8a0492026c04d0b1200d4245849105aa) (ReplayFast.packedGroup 6 0x100a08fc4d714b5047616f831a823714dc5a486ab0385045e29b80e301ba262407c89aa81ef03dc4db411581ba263a089c5770af215b42ba80e301ba009c2b389b681e715dc29b85790ada14d42ba80bf01e504364e680b7004d042e29b853511762622082c53512c903de06e89e281e722ec01340c3855e098c1ed826f0bb6178c0e7862707d5015602a80f30186060c07b40ff88a20ff207ec17700b234aa079c0f309ee03de13f88d681e7001413f88d70ffe098c71b88d90bb6179c06188c9019a09ec160405580aa2322061c8db09ae1b7c46d80c3085603cc46b878f014203ba061c8db018603ce26b8e350dbd030e07988d711b6234c26b86df0f1e00243d880c3118503ce21588da81ab14cc16740cf8b1603160018324818737b400240838b6a072203ecb1d01b2020c159404f80fa013c1048ace817b135c41086de816b246410a821e814b1d7405240b189b214e412440ab889a0d42054cce50a1a175a050c445000606fa003c0071b0101be003806e812f074c0ec81a91235024e122823d05d101b64c1819680d722142b7875880c7243c3e480b9196501864a387cd1bda244a02fc94b09c6250a02ec7b908f2240202cc0b71ab5013e03e804f041e2ff2029c1a3017d0116184830f099900fe01f8721054a16241ee81e3002d010e1ee87bc808302dc1f4403f807e0a942c4872107ba231c4b982d716f100fe15285890e420f74306403d8f3600b201ac177123100c6136890e805724641de88de800f001c36e800708561e0c01580050cd200d42e18041007e13ac018838d0d6900d6335890d000d00c6004873a80570104003842b0cd213542f785c3008a00fc01586cd006200b435c86bf136a27144d486bb0d26068436240318cd217740d98d550d7100ae27686690baa2762003c03d005600c435c8007008200fc0b880b302361724301873c806300c40da86ea8063092c01f804304260e0c3008198805700ac0188007006a24643b78041008a00fc4d4863b0b9601aa018c035006201040228773085a1da2018c633006202ac3c140318c7617dc31987870b0e000c02c804100861c6c503870705420e0439d80310ea5001e00386b4805700d4003805900a61a7401586ae80a700d4020804500a626c42e0863308521b8c3a380b91bd1014e01a80590082011401f86d50e2a10a431d85cb138a1c3a01ac059006a001c020803f00861ad4383871b140e17d42e4838d000900d63c3800700060a8401a803d00a61dec21f811f1b99014e35a873b1362171c4ff403d80b21c6a01ac0590e361e1c220800700060a8427c8dcd006a1ad43bd81751362172c2e4864d0c060b2c238403588821e1c00182a109f237343bd84510ed1001e0038786806314c433c400780b2024c003402b855e010402284290a2628e2003c007002600c40038045007e010c15c803500561aec1578c4115a6093c628823b1a9100d602086f10e2e353c2fb86910b0a1c4a018c0410062112c01a86f11a9e340c2784035800e00c4225803500a6028201ac041008600f2018c043006200d401586f105720abc621402b800e00d4021805d0082202c0154053855a014a02ec04100861af401ec80b0d7500d600380350d9211443614035806a087c22886fc806b00d40208043051a17cc1c1803c80a70104021828d0be60e0c01f82d8807b00fc02182d90e3500d6003806308a200d2018c031000e14d46a980b5086603dc0d64031800e00c42c988350406022c01281af0cba1e12018c007008200fc02186e9176a0cc45d88053007a2ecc233803080a7001c29a80350dd2185c020804308d22e8c08f8132807b01040218551175d00d6020803f008600c638b88950d92025c503402b903a1b52003c03500ba00c415a803f008a010c564800700562b4c15e84a080570114018803f00ba00ac06140358152001c02e8031056a011401f80431592022c04480d4806300c400382b9007e0174021802b019d00c600380a9006a279405a802b00ba010401f8031155100d600380a91b8500ae0548458800f02a402e800700a600d41e4802a806b0aa40298449011203f410c814080570174020803f008600ac54f8aa903ee0afc018c583154100ae003802b052625a43b0402b8db203fc02e80a9000e014c004844902ae00ac03b813507360e540e38061006900ae07f805d0152001c15485350376055c01589d30d46017c018806c805700f407f83c10ac2014c2248535037600fc1c7802b0ec20a54404830d0a7215140ec8ab280a7055c01e8045007e010c3a68ac9056a07e40fb80fd018a0fbc569845d0185001e05e80b10152017401f80430bbe03cc0828acd06f2017401f800700860eb40298acb155e11a4083c919016e0012082c2930272014c1bc40f380ba02a405e85df0162158429a837900a604e407982950eca03de29c878481e700fc02180cf959a160c56340bd80ba00fc05882a9008a010c56482b505262b4c05e80530286160c4f98ad4817b017401f8045056a010c564829315a603f405480ce816302c405e40cf807e011422f80c38b062b5205ec05d056a02a407f80fd008a00fc15a810b156e034406e8a98816302a46e7837a8153017415484430162040c09f8053007a040c15a80c3007a02a408182b5023e373c46580bc8187110c1548103027e055c1b882fd017b)))) (q (q (ReplayFast.packedGroup 6 0x10ac2068085093500a621580ef12ae026444b8045055600a44af404588560f6449d4029820606f422d8193005214a42908527138e27ac0a3804505fa1c8c465409989ae15043338c850856161449d4085881a062202fc05f001101be21a80088063066c6a083388017033c02a800b00e60322005c00300aa111c018822912f6089c039800b10d602144bd88eb030a1b44097806f1739021602a828100e71054000406f83660c6c4b181b9108501a625c84bd0055018e1ac8054800f001c1154061800e07b200ac0070029017e00381b080bb001c24e4059800e0b3202bc0070375014e00387d080a3001c0fe404b800e0b8a018c0070f1100b600385808057001c295402790521e8c05b8792803b11040044019819a23b2005c0070b16150a004c0550012002c00c802d00fe000420a801d1202239c27586cf10a500764a3800900020ffc228801d0c5a18bc310864708da00ac6a6838b10790076228801d19c6244200ec0091b6a0ccc1fd89128033002400c8415000200740294019800a0024016800107fe009c1318019120202dc2f04019800e098c0048589001600642288701016e02d4034827111dd0066004800107fe00c448c80cd003100c673a8030805b00744534027803a00244518929000210544a1890f1cea217a00ec005003a06d4028801d803a009c4068027055e098c67085e90e92200a013c027000e00242c3800b0a86253420980d4804f0024005801d0b0e031440180b70186203200ec01d055e14cc45e817719da0c1c2ff85eb13ee036c27e8084803b0abc48c888f082e176c2ee8c850bfa272c163814d00dd00260258953085625344a984d70a8219ac004852d1c8e1742004c9530016002401681b309ae001422b84f70016007400381cb0f4d0076005800911e2251c4a984d7077a05b421e83d680170074296805d004e015c18d81b3142a09cc00588de80af015c02a80590f9237043e5405980ba36e402c405d80b200743cc884702e210444d6405788560072029c4e31149007602b805300aa138c430801d00a6015419a846504da017a02bc01d0f9e22a46dc886480a7251c3e6805300ae016600e88a680af098c0ba82af094607742cc4053803a20bc42a83ca809703bc4a9403987fe02a2017c0070401009e05980b70f710076013801d005e253c1368864805f007401388650f9e00bc40b84ed07da2452017c01d004e21943e7802f003a009c01c88f309d639744324039803a009c43287cf005e02844a489151bfe24ba017c0b91229009e00280eb005e009c0508060805f135c01784ed003a14142c7402f8fc2285440140278856135c42f826300c5007602a8001082a001402e888f003a081c0008415000a017419b83ff124e1f0c1318123070a1ccc1f885e30712189c02b83eb0b4a0f7c30484e9062d00760008415000a0ffc02e8337003a009c1ed859e804f214c49387c3120201646ec401d90aa1c04447815b1019002e2f283c2800f001c00e85030015007629a828114a5002e00580a3145d001e00e8007001607ac0f489f4800f012c0038357005d001e025801d0a2a144428c85350a2e001c1d683b1078a0c8c0138217113600e45024027803a009a003c01d000e009e0688a02800f0074003800b00e6002c0f281dd1419001e00e804b000e009c02981a71a59014e1228353001615e42ba8231024a039c00585770a6e14d42ba81e513be05742dd811d0fd5012e00e800b0a6e14d40a54007800e002c029804b06ae04ea025c053170e012a029c007003a14dc29a87e31411001e00e812500a6002c04c80550016001c1a9813a800f0344005800703ca28da003c00b03ca28cc0ee8a0d01ce277c005800702aa03944d98997013a07ca068c00b03ca290a04cc1e51475014e00e80270a6e14d41a684e48097002c09d402f803a009e0058144803b028c00585370a6a28bc00e8a5b09ca0d5c52b802703c2005a013c5770af215b42ba802f01ca009a00ec00b03d628ba005c05500a6002c025801d008e25fc53a402f805e067201cc5370a6a00e420081b90ee224f2029c0530132034417080f281a3025444c409980a602640688111012a14d467d8283032203b44c0850b080e07744c6801681db14d414180f101da295a078c46506ae0d5452980f1149903b62bb85790ada15d407080e5136e35cc01340d18a6a0b8406840538a6a0a0408289e30aee15e42b6857501ee038c0b08027013a014a068c18501da106a04cc0990146047a04cc09919f60344170817b01e5034604c8cfb0af215b405182ed02ce03da051c5350501026629a80990a6e028c3f580d1011a09740808281020b044c4f141018a6a15dc29b85150a2215e42b6857505c2296c4b08a2912420cf405b84c9004e0d0c0ca40a38a6a02642bb85370af215b42ba80d104ba028c1708a5b13f228a44908d450219028e05180d18a2a144404581010209028e29a80990aee14dc2bc808d0146184c6a289cd133a034408587810229028e29b85351412258419e84c2813314d42bb85370ada01dc03a8079012a026404888f70242095408d80a30fd6275c08b80e30ace264a051c5350aee14dc2ba831b05be049464186690bba028c5148417122d028e2bb85790ada15d44f780e301ba028c61b89c2824b14d414089f88243025403a85350506278c07180f70ace) (q (ReplayFast.packedGroup 6 0x10e13f804300322412021c019123e002c00c803112320ef400083ff0092010c2364049803200c406f4043800a082c3224033819a002c2698005037200c400380010aa600cc07c8d4501a62e5c1e9876b041a0b8403e4033801600c400380010aa6305c5b485bf0b99007e0058001000e154c00f4019800a02dc00c402d800a056c3c54019803200c4019800b09ce00040038553000600141ff8589063a00b4400801d003d00ce00580010006139c6eb83ff000a13ac18e801d111e1f0400a88fc8063002c03980548033002c0008039000900560058033001605f400040078032001c04780150016001c05f8043167a01540398031018e0fe45a1815f01e900560058007017e01540398015002e162457188c701a6077415288b31621005600c8007084a0052021c00b0002006400380bf00aa0d3c5a281eb03c62cc46a58016807f001405987b6806324fc00cc00b0a0e015200ac09303ad001e0058007030a000420c8031002a00642758007030a246436780048033002c00381851232162402b82a7000a036447440158016141c0188589000e061402b801503020a9c00083ff003200f6228893e80330dac0b785af055600f46348b89077a006201ec0ad13fa021404b8299006f14a404e4031801600dc2c482a700aa141c1ee8017000e0dac01e801500622e9c07c82fa8063002c01b803d000e000402a8589054e141c1ee803f040e00c41b58355069e010c6a289cd00b221dc281804880b3002c0038589030a0a9c17588bf044e017c4fe85831a01010e0058589054e0f7400380050dda0b5c49680430372301c6048b6500e2032c1a18aba8087001c0c28955077a0ac4441403f800e06040c282a7000a070c37682d704b6028c01f40318016162415380550a0e0f7401b80070002000c01e8005089201ec50f81c300621bb417f82d7007f02bc14481b901b221c201ec9c1001500de005800706d61c8400a893f019a2e1427f8b8a802b002c1538007030a162401e8779000200541ab803f0e1200dc0948523116200c201ec00b000200541ab8007006e04a41b187090a3e05ec0c2896d06d6000c28382a70b12018401e806e806f00dc0058015000e0614042813102f625b41b58507007b35a468040378016000400a83570e12001c0c28507054e162429180370ef201ec03f839d028219240418042806f002c000801506ae1c2428f800702f606144b68009054e1624291852106d6141c045803d053200dc0a0864903a635a4499403d8016000400a83570a0e001c0bd8877007a183201bc00b054e16246a082eb045200c200ac00b000e061405d400780aa002c00a8007054e141c2c482ed05e608fc12d8091027219246b8863f01b900560058007054e1624001801501721eb200ac00b054e162401f84df00021524001850705da00dc5808167002900de0058073010a27f400082a70b1200fc1ab8355069e081c17681111ae204dc01b800b00e627f4000835509be0b0c02c853b173a11a40bc89191262173c18a80c4800f002c28382a70b120bb4000805b0ac2025c148829301b600fc2a484df000e04ac246807700b9001e005800101b60a9c2c482f3007e0d5c1a782ed02c63244355807300b6025c4fe8561000e02e40a183b91b9e028206dc00b00b601cc009405b8016162415382ed0c820bca003c00b0b120a9c17682f3047e112403d80550a0e01fc06d8a3f04b6001c02d864901bb03ec00b81dd025d036e00582a70b120bb4179823f00f61a3a02fc00b0b12017a02cc4cf06ae016203dc47d0015016600582f10e62154c06e8b968097002c0008553004e1df40f185ed15f9009e00580010aa60b8445a820d1639007e00580030002016402582e71bae287c16e8419017e036c013801f043e05cc3be401f804e007c05f8b1d01ce03a40f5807a81d32fcc0e188b3033e1a0436540e7963a1d5c59c8b33165e07a41438b0f15e622cc6bd810881b7036c013c0270f16099c158881b039a09dc2f485dd0b62001206dc005017e098c38185db0bce036c3db8689039a2c7206dc00b0e06178c31385db0bce098c05f800107fe0fac1ed87a5163a0734158827681b3002c066826300020ffc2c480b70e9216e42f480e9135e09e206bc0970515010606b80d9127e102402080ff1065010605a804081b3002c267805509a616b406a83ff01b220c405a885681b3134c06c88a101fa241206cc0ff0083010444e40d7899e134c02a895b12ae035600585390aae15bc2d684951a2a0d1c6d840d18582002a067c583189902f61fb893e806b00d444e40ad86d2028e0438cf080ef02b4051402d854e0214016407196ca0364588405b80f201dc03882a7017a016a064c72f033e2332062c5f9077d030e13184a281570f8405540bd82f6208a05cc2f3005a0244114810e816b102407f40a9883e118a051c41f07cd028620f837a801310dc004409d8876002204cc42f0011025e0818008810b110c0044045887e002201ec245012d007e00f81488017002c0028263128222b44924029849a09443fd400b801600a402a8495007a085c0d98b71000900a64918a150009002e00584d70a8219a421587d30856247c00286210856231449d400b81de135c29e80550052002c26583c7050229b406b81f4805302f421584d70a8219c431c866912ae00a4004844f123e) (ReplayFast.packedGroup 6 0x2005c0010016004e05f85cc8017002c009800080230004008807301a6173401080871b12208405c81d30409004e3a786ec8023004c41088011b822092002c919020e001401c800e8003004400c801d00da000400a804901aa00fc2b98571004a00b430687bd018e08944ce402d8ae615bc3ab80c9047a17b406e402993160272012c0450386046406f8bfc8003003c00880010831007e005820d01a10006008801d0092007c01280c7000225ca012c17700022f8c06c860d189e07941068c10803f0074008800100aa0124385801e803b0044012801d0052007c02f8ba5009500a6008801d016a24fa012c011007a007649f8919111e001200cc01100ae03d200ac011002710640074011801e01ec02a400f80aa0044007807e8023015400a800f899e010c009806100220eec0078029145a286427689bc802b016c030801100ee00cc2b985210032005419983f3003a0ec4012896d05ca05a4023401d80260184007802918990056030800f0052004c03080148033018449f4015988e00ec3064013801e0112008c06100aa004403f8043002a004c00c4015801e070c022815101b62ff2009c0730896114c00e4011802a004c008804306bd004600980110033003c0e180450032032c5fe83cb01410066007804500522ff40db874a8027003c022803b00260cac67c86ec80270edc059803b001e011400980430c19004e02d800f038602bc0508119055e119c6314011801e070c02d804508ce0464604807d17f9003e0098011147e003c03080d30b9a029c05f85a9002f005c05686b280272654008c05500c2003c00880b3005a005c61d802f065624fc0f088688023018400980190656008c00880c1048100be30686ed0086123200cc01300f2022400c805903dd00661db83af00e6122424384470161004e007801700c2004c02680530032022403c804d001e018402a804707620ed41af8063008600bc4fe803101ae025c04280368063005c02e806b0f2900be150800300e600bc018852110e60a64040808301210206007809480330134007806100aa011c1508e5b00060064039807f005e00c4021852110e60a640fb808109a20234031808f01520264048809584421bb2047c0e101070aec582408182b207ba00cc04d001e018402380170026014c36989fd08c20bf400d81650f2a0064035405383c2033a026c00f00c201540238017017e0314029863d10e61484018807308c200cc0ee8043015e08940264053812a07ba026c0c5017e000c030863d003621cc2948521006215bc2b88073019a11840298d870102023a023c0ad00272dfc62f80bd18c1003e04187570146003c03680bb00620134466400f8106028c02381d508de2fcc0078013015a1982051c0bf018a0df2041c757060601b405d80310ade15cc0ca80c880fb0fcc06d405b80b6018603e804900a9016e0308c6b0da6028c02d83110da6028c612896d0e5605a40eb8d9c80c3112c05580c500aa018400a8083047e21d2030c93f07760184021854c80c3112c228800500c22554105882714a102ae61d8bf313b5013e071804f01563112071c04f0156140463240e180e62bd2020c5310a66001a000c001008100d6000803481bf00043fb40dd80020bd2014c0010051029600080a480d700041cb400b80d6002a040c0010101036e00087f481b300044dc40cd800223ea065c0010ff1031e00089ce818b00043f440bf800233ea05dc9f1001502e6442800a816f000423940b38002260a058c0010df102b60008878815700043f640a180021a1a04fc0010d0502766da800a8127345400540919b9a002a041c001112101fe2ae800a80fb16b4005407b882a002a03bcca9001501ce2c3800a80e31524005406f8a8e002a036c5390015018600088aa80bf000444e405d8002063a02dc00104b90166000819080af00040c6404b800220ca024c4dd0015011600082588087137c005403f8aae002a019c55b001500c62ac800a805b00041624027800209f2012c00100d9007e00088a0800f001c3cb401d808a121a00cc2a9010a068a00ac001003a2f7400a89b9139e0064624401d81c61cc40ef8b3e8033385c0f2820d181500560058015082a015200acc6701ca2cfc0ef80e11709004e012869f03f221ca003c001113a001c009826b1231004e00980010a5e227415787a08027002c0008013109602c44264013800236e444e4007800222741288685108900060058003000e00cc2c482a7013e0064472800b0006001c0198589006200040098863010a006448c83bd01562422000c0191116002c00c8003000e00cc2c482a7013e2394005801900622464002815b0a660004001800700661624153809f0faa158c2fb85e50de606cc1ff845502de248c00a82f70af6103c1324007801600c40008419001600b400c8005004e02cc3d98031006613d400f801d04c6246400380010aa614cc3e28043007d009e005800504c600b40038033003200c448c80010aa614cc01387b309ea007c00e80550f8a1edc021c4930609009e005802d000e02fc0198019006224640008553000a05cc23c805511ba174c013804b161100b62758005008600b472e404386fe00cc27b80150032248a019c27f001600cc00c8031123200142c489050bb211e444380570f7500ce00c80430062238446e89a10065))) (q (ReplayFast.packedGroup 3 0x15cc2b8809b001a008404380a50f5628fc004807300160ffc02080050bf6191405b83bb06b60c4c701805f000e027c01a80c2802b00040698023001a00842e68087001e00442b980a5014e2654001864300de00ac00985710136125400a856f1a8a1f6200ac023001a00040108087014a000c03a86431b12019402881c5009d004e00080d30046003401085cd010e00442b980a5132a074c05689d0802300042e680d3007e01b4043802103a602fc306400b8002034c01085cd010e002c6a280bf138e1bb2005c4e70016024c007801f011600a2005c00b0022004c5f98001132a173406980750112006c00b40138026) (q (ReplayFast.packedGroup 2 0x29c0018005000e01a40e94007800217340698005001e000432180a7000601c401580bf0ec61bb2002c00101a6008c2e68089001a01d400787ab0c8628fc008856f0ae215cc04d80130f5200540338005098e0cfc4c58d610741001602a80130002034c05380230b9a000c0078643002201bc01584c1039a) (ReplayFast.packedGroup 0 0x1380010c86173406980870042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22377 : (runProg 6 (evenMask 217) (s22377,get4 s22377 0) p22377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h20 h27 h28 h30 h46 h55 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22377 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5264 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1073 u117 117),Z6380,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2243,Z7518,Z2243,Z2243⟩,Z3617⟩,⟨⟨(R u71 Z327 71),(R (R Z5527 u36 36) u51 51),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z6889,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,Z2498,Z3877⟩,⟨⟨Z632,(R (R Z5753 u106 106) u107 107),Z632,Z632⟩,⟨(R u65 Z1689 65),(R Z7072 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 (R u55 Z2885 55) 56),Z4394⟩,⟨⟨Z798,(R Z6062 u28 28),Z798,Z798⟩,⟨Z1925,(R Z7249 u28 28),Z1925,Z1925⟩,(R u126 Z3210 126),(R Z4674 u51 51)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5299 u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R Z6456 u28 28),Z1109,Z1109⟩,⟨Z2310,Z7581,Z2310,Z2310⟩,Z3708⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),Z6923,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2581,(R Z4076 u36 36)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5777 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1751,Z7098,Z1751,Z1751⟩,(R u121 Z2957 121),(R (R Z4476 u36 36) u106 106)⟩,⟨⟨(R u65 Z843 65),Z6160,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1971,Z7294,Z1971,Z1971⟩,Z3372,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5369 u53 53) u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z6516,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2382 126),Z7654,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3756⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z5667 u36 36) u51 51) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6961 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2655,(R Z4216 u106 106)⟩,⟨⟨Z703,(R (R (R Z5812 u53 53) u107 107) u117 117),Z703,Z703⟩,⟨(R Z1816 u107 107),(R Z7133 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6224,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2057,Z7390,Z2057,Z2057⟩,Z3451,(R Z5019 u106 106)⟩⟩,⟨⟨⟨Z292,(R (R Z5392 u51 51) u90 90),Z292,Z292⟩,⟨Z1235,Z6580,Z1235,Z1235⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7737 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3835⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z5711 u106 106),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1649,Z7042,Z1649,Z1649⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z5855 u51 51),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1870 u68 68),Z7202,(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4596 u107 107)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z6308,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u57 Z2095 57),(R Z7450 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3568,(R Z5200 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5273 u53 53) u106 106) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z6394,Z1077,Z1077⟩,⟨(R u12 Z2249 12),(R Z7524 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3635⟩,⟨⟨(R u71 Z331 71),(R (R Z5546 u51 51) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1464,Z6893,Z1464,Z1464⟩,Z2502,Z3881⟩,⟨⟨Z646,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z646,Z646⟩,⟨(R u65 Z1698 65),Z7080,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2945 57),(R (R Z4408 u53 53) u117 117)⟩,⟨⟨(R Z805 u76 76),Z6102,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1943,(R Z7254 u28 28),Z1943,Z1943⟩,(R u126 Z3303 126),(R (R Z4716 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5330 u90 90) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,Z6476,Z1118,Z1118⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7589 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3715⟩,⟨⟨(R u65 Z428 65),Z5630,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),Z6929,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2589,(R Z4084 u106 106)⟩,⟨⟨Z682,(R Z5790 u107 107),Z682,Z682⟩,⟨(R Z1760 u106 106),Z7103,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z2963 121),(R (R Z4494 u36 36) u51 51)⟩,⟨⟨(R u65 Z851 65),Z6176,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,Z7303,Z1975,Z1975⟩,Z3378,(R (R Z4975 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5375 u90 90) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6528,Z1182,Z1182⟩,⟨(R u126 Z2394 126),(R Z7692 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3762⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R (R (R (R Z5676 u36 36) u53 53) u107 107) u117 117),(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6976,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2663,Z4227⟩,⟨⟨(R u7 Z710 7),Z5821,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1847,Z7155,Z1847,Z1847⟩,Z3105,(R Z4560 u106 106)⟩,⟨⟨(R Z915 u90 90),Z6244,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2069,Z7407,Z2069,Z2069⟩,Z3456,Z5030⟩⟩,⟨⟨⟨Z296,(R (R (R Z5399 u53 53) u90 90) u117 117),Z296,Z296⟩,⟨(R u121 Z1279 121),Z6604,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2463,(R Z7760 u28 28),Z2463,Z2463⟩,Z3859⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5718 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1653,Z7049,Z1653,Z1653⟩,(R u62 (R u56 Z2783 56) 62),(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨(R u71 Z749 71),Z5886,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1894 u39 39) u53 53),Z7213,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,(R u126 Z3198 126),(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z6324,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z2157 u46 46),Z7481,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3574,(R (R (R Z5204 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5280 u51 51) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z6410 u28 28),Z1088,Z1088⟩,⟨(R u12 Z2258 12),(R Z7529 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3663⟩,⟨⟨(R u71 Z363 71),(R Z5561 u51 51),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1485,Z6897,Z1485,Z1485⟩,Z2506,Z3886⟩,⟨⟨Z652,(R (R Z5763 u51 51) u106 106),Z652,Z652⟩,⟨Z1706,(R Z7085 u28 28),Z1706,Z1706⟩,(R u121 Z2949 121),(R Z4434 u107 107)⟩,⟨⟨(R Z809 u76 76),Z6112,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1952,Z7262,Z1952,Z1952⟩,Z3319,Z4931⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5346 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z6496 u28 28),Z1124,Z1124⟩,⟨Z2336,(R Z7593 u28 28),Z2336,Z2336⟩,Z3722⟩,⟨⟨Z440,(R (R (R Z5643 u51 51) u53 53) u117 117),Z440,Z440⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z6936 u28 28),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,Z2608,Z4095⟩,⟨⟨Z691,(R Z5796 u107 107),Z691,Z691⟩,⟨(R Z1764 u106 106),(R Z7118 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4514 u106 106)⟩,⟨⟨Z859,Z6188,Z859,Z859⟩,⟨(R u71 Z2012 71),Z7338,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3385,(R (R (R Z4998 u36 36) u53 53) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z5380 u90 90) u106 106),Z267,Z267⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6548 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u63 Z2407 63),Z7699,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3780⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5688 u36 36) u51 51),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1637,Z6990,Z1637,Z1637⟩,(R u56 Z2677 56),(R (R Z4240 u53 53) u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5828 u51 51) u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1855,Z7170,Z1855,Z1855⟩,Z3116,(R (R Z4570 u51 51) u106 106)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z6260,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2079 u120 120),Z7419,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3519,(R Z5037 u51 51)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R (R Z5408 u51 51) u53 53) u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),Z6656,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7791,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3863⟩,⟨⟨Z615,(R (R Z5728 u53 53) u117 117),Z615,Z615⟩,⟨Z1657,Z7055,Z1657,Z1657⟩,(R u62 Z2790 62),Z4371⟩,⟨⟨(R u12 Z770 12),Z6030,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1899,Z7224,Z1899,Z1899⟩,(R u126 Z3202 126),Z4624⟩,⟨⟨(R (R Z1046 u23 23) u53 53),Z6350,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R Z2162 u46 46),Z7494,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3593,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5292,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1101 u30 30),Z6428,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7561,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3689⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5577 u51 51) u53 53) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1496,Z6911,Z1496,Z1496⟩,(R u121 Z2542 121),(R Z4060 u90 90)⟩,⟨⟨Z663,(R (R (R Z5770 u53 53) u106 106) u117 117),Z663,Z663⟩,⟨Z1739,Z7092,Z1739,Z1739⟩,(R u121 Z2953 121),(R Z4450 u51 51)⟩,⟨⟨(R u1 Z823 1),(R Z6130 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1962,Z7287,Z1962,Z1962⟩,Z3333,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5358 u36 36) u51 51) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,Z6504,Z1128,Z1128⟩,⟨Z2345,Z7623,Z2345,Z2345⟩,Z3739⟩,⟨⟨Z459,(R (R Z5658 u36 36) u51 51),Z459,Z459⟩,⟨(R (R Z1601 u91 91) u127 127),Z6942,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,Z2643,(R Z4191 u90 90)⟩,⟨⟨Z699,(R (R Z5802 u51 51) u107 107),Z699,Z699⟩,⟨(R (R (R (R Z1790 u3 3) u36 36) u39 39) u51 51),Z7126,(R (R (R (R Z1790 u3 3) u36 36) u39 39) u51 51),(R (R (R (R Z1790 u3 3) u36 36) u39 39) u51 51)⟩,(R u121 Z3046 121),Z4527⟩,⟨⟨(R u20 Z879 20),(R Z6196 u28 28),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2024 u119 119),(R Z7357 u28 28),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3433,(R Z5013 u106 106)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5385 u51 51) u90 90) u107 107),Z287,Z287⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6560 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7723,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3829⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R (R (R (R Z5698 u36 36) u51 51) u53 53) u117 117),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1642,Z7038,Z1642,Z1642⟩,Z2694,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u71 Z733 71),Z5841,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1866 u68 68),(R Z7192 u28 28),(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z3120,(R Z4590 u107 107)⟩,⟨⟨(R Z969 u91 91),Z6296,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2083,(R Z7445 u28 28),Z2083,Z2083⟩,Z3534,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5516 u51 51),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z6885,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2487,Z7843,Z2487,Z2487⟩,Z3873⟩,⟨⟨Z625,(R Z5738 u51 51),Z625,Z625⟩,⟨(R u1 Z1666 1),Z7064,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2818 126),(R Z4384 u106 106)⟩,⟨⟨(R Z782 u8 8),Z6048,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1921 u117 117),Z7244,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z3206 126),(R (R Z4658 u53 53) u117 117)⟩,⟨⟨Z1054,(R Z6362 u28 28),Z1054,Z1054⟩,⟨Z2207,(R Z7502 u28 28),Z2207,Z2207⟩,Z3613,Z5241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5269 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1074 u117 117),Z6386,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2245,Z7520,Z2245,Z2245⟩,Z3618⟩,⟨⟨(R u71 Z328 71),(R Z5537 u51 51),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6890,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2499,Z3878⟩,⟨⟨Z635,(R (R Z5754 u106 106) u107 107),Z635,Z635⟩,⟨(R u65 Z1692 65),Z7073,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 (R u55 Z2888 55) 56),Z4396⟩,⟨⟨Z799,Z6068,Z799,Z799⟩,⟨Z1927,(R Z7250 u28 28),Z1927,Z1927⟩,(R u63 (R u55 Z3231 55) 63),(R (R Z4679 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5301,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,Z6460,Z1112,Z1112⟩,⟨Z2313,Z7584,Z2313,Z2313⟩,Z3710⟩,⟨⟨(R u65 Z422 65),Z5626,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1536 126),Z6925,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2582,Z4078⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z5779 u51 51) u53 53) u106 106) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1754,Z7099,Z1754,Z1754⟩,(R u121 Z2958 121),(R (R Z4478 u36 36) u107 107)⟩,⟨⟨(R u65 Z845 65),Z6162,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1972,Z7295,Z1972,Z1972⟩,Z3373,(R Z4969 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5371 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z6518,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2384 126),Z7657,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3758⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R (R Z5668 u36 36) u53 53) u106 106) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1606,Z6969,Z1606,Z1606⟩,(R Z2660 u119 119),(R Z4219 u107 107)⟩,⟨⟨Z704,Z5817,Z704,Z704⟩,⟨(R Z1817 u107 107),(R Z7134 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6226,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2058,Z7398,Z2058,Z2058⟩,Z3452,(R Z5021 u107 107)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5393 u53 53) u90 90) u117 117),Z293,Z293⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6584,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7738 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3840⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R Z5712 u51 51) u106 106),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1650,(R Z7043 u28 28),Z1650,Z1650⟩,(R (R Z2717 u84 84) u120 120),(R Z4283 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z5858 u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z7204,Z1871,Z1871⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z4598 u107 107)⟩,⟨⟨(R u20 (R u4 Z980 4) 20),(R Z6310 u28 28),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u121 Z2126 121),(R Z7451 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3569,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5275 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z6404,Z1079,Z1079⟩,⟨(R u12 Z2252 12),(R Z7526 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3644⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5547 u53 53) u106 106) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6894,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2503,Z3882⟩,⟨⟨Z647,(R (R Z5759 u106 106) u107 107),Z647,Z647⟩,⟨(R u65 Z1700 65),Z7082,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2946 57),(R Z4422 u36 36)⟩,⟨⟨(R Z806 u76 76),Z6104,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1948 u46 46),(R Z7255 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u126 Z3306 126),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5333 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,Z6484,Z1119,Z1119⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7590 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3716⟩,⟨⟨(R u65 Z430 65),(R Z5633 u51 51),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z6932,Z1553,Z1553⟩,Z2590,(R Z4086 u107 107)⟩,⟨⟨Z687,(R (R Z5791 u51 51) u107 107),Z687,Z687⟩,⟨Z1761,Z7104,Z1761,Z1761⟩,(R u121 Z2964 121),(R (R (R Z4498 u36 36) u53 53) u117 117)⟩,⟨⟨(R u65 Z853 65),Z6178,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1976,Z7316,Z1976,Z1976⟩,Z3380,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5376 u90 90) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1193 20),(R Z6536 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2401,(R Z7693 u28 28),Z2401,Z2401⟩,Z3763⟩,⟨⟨(R u12 Z500 12),(R (R Z5678 u36 36) u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6977,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2664 u119 119),Z4228⟩,⟨⟨(R u7 Z713 7),(R Z5823 u51 51),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1849,Z7163,Z1849,Z1849⟩,Z3106,(R Z4562 u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6248,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2071,Z7412,Z2071,Z2071⟩,Z3458,(R Z5031 u51 51)⟩⟩,⟨⟨⟨Z297,(R Z5401 u90 90),Z297,Z297⟩,⟨(R u121 Z1280 121),Z6632,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2472,(R Z7763 u28 28),Z2472,Z2472⟩,Z3860⟩,⟨⟨Z599,(R Z5719 u107 107),Z599,Z599⟩,⟨Z1654,Z7050,Z1654,Z1654⟩,(R u62 (R u56 Z2786 56) 62),(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨(R u71 Z751 71),Z5898,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1895 u39 39) u53 53),Z7216,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,(R u126 Z3199 126),(R (R (R Z4608 u53 53) u107 107) u117 117)⟩,⟨⟨(R u20 (R u4 Z989 4) 20),Z6328,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R Z2159 u46 46),Z7484,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3575,(R Z5206 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5286,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1097 u30 30),(R Z6412 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u12 Z2261 12),Z7535,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3666⟩,⟨⟨(R u71 Z364 71),(R (R Z5562 u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,Z6898,Z1487,Z1487⟩,Z2507,Z4055⟩,⟨⟨Z653,(R (R (R Z5764 u53 53) u106 106) u117 117),Z653,Z653⟩,⟨Z1712,Z7086,Z1712,Z1712⟩,(R u121 Z2950 121),(R Z4435 u107 107)⟩,⟨⟨(R Z810 u76 76),Z6114,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1953,Z7283,Z1953,Z1953⟩,Z3320,(R Z4938 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5347 u51 51) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z6498,Z1125,Z1125⟩,⟨Z2339,(R Z7594 u28 28),Z2339,Z2339⟩,Z3733⟩,⟨⟨(R u12 Z452 12),(R (R Z5648 u53 53) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1581,Z6937,Z1581,Z1581⟩,Z2610,Z4096⟩,⟨⟨Z692,(R (R Z5797 u51 51) u107 107),Z692,Z692⟩,⟨Z1765,Z7119,Z1765,Z1765⟩,(R u62 (R u57 Z2972 57) 62),(R Z4516 u106 106)⟩,⟨⟨Z864,Z6190,Z864,Z864⟩,⟨(R u71 Z2016 71),Z7339,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3386,(R Z5002 u106 106)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R Z5382 u90 90) u107 107),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨Z1210,(R Z6550 u28 28),Z1210,Z1210⟩,⟨(R u63 Z2413 63),Z7703,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3782⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5689 u36 36) u53 53) u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1638,Z7003,Z1638,Z1638⟩,(R u56 (R u20 Z2679 20) 56),(R Z4260 u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5833 u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1856,Z7185,Z1856,Z1856⟩,Z3117,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩,⟨⟨(R Z966 u84 84),Z6272,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2080 u120 120),Z7421,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3524,(R (R Z5043 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6664,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7808,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3864⟩,⟨⟨Z620,Z5730,Z620,Z620⟩,⟨Z1658,Z7057,Z1658,Z1658⟩,(R u62 Z2792 62),(R Z4376 u36 36)⟩,⟨⟨(R u12 Z771 12),Z6032,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1902,Z7225,Z1902,Z1902⟩,(R u126 Z3203 126),(R (R Z4635 u53 53) u117 117)⟩,⟨⟨(R (R Z1047 u23 23) u53 53),Z6356,(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z2194,Z7496,Z2194,Z2194⟩,Z3594,(R (R Z5231 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5294 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z6432,Z1103,Z1103⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7568 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3690⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5594 u36 36) u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1497,Z6918,Z1497,Z1497⟩,(R u121 Z2548 121),Z4068⟩,⟨⟨(R Z673 u30 30),(R Z5772 u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1741,Z7093,Z1741,Z1741⟩,(R u121 Z2954 121),(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u1 Z828 1),(R Z6132 u28 28),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1963,Z7288,Z1963,Z1963⟩,Z3335,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z5359 u36 36) u53 53) u90 90) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),Z6506,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2346,Z7625,Z2346,Z2346⟩,Z3741⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5659 u36 36) u53 53) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6949 u28 28),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2647,Z4199⟩,⟨⟨Z700,(R (R (R Z5803 u53 53) u107 107) u117 117),Z700,Z700⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),(R Z7128 u28 28),(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z4539 u53 53) u117 117)⟩,⟨⟨Z882,Z6200,Z882,Z882⟩,⟨Z2030,(R Z7359 u28 28),Z2030,Z2030⟩,Z3437,(R Z5015 u106 106)⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z288,Z288⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6562 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2449 u107 107),Z7727,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3830⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5703 u36 36) u53 53) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1643,Z7039,Z1643,Z1643⟩,Z2695,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5843 u51 51) u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1867 u68 68),Z7193,(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z3121,(R Z4591 u107 107)⟩,⟨⟨(R u20 Z971 20),Z6300,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2086 57),(R Z7446 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3563,(R (R Z5196 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5517 u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z6886,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2489,Z7844,Z2489,Z2489⟩,Z3874⟩,⟨⟨Z626,(R (R Z5739 u53 53) u117 117),Z626,Z626⟩,⟨(R u1 Z1672 1),Z7068,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2821 u117 117) u120 120),(R Z4386 u107 107)⟩,⟨⟨Z787,Z6052,Z787,Z787⟩,⟨(R Z1922 u117 117),Z7245,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z3207 126),(R (R Z4659 u53 53) u117 117)⟩,⟨⟨Z1060,(R Z6364 u28 28),Z1060,Z1060⟩,⟨(R Z2210 u59 59),Z7508,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3614,(R Z5242 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5271 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1075 u117 117),Z6390,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u12 Z2246 12),(R Z7522 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3619⟩,⟨⟨(R u71 Z329 71),(R (R Z5538 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1447,(R Z6891 u28 28),Z1447,Z1447⟩,Z2500,Z3879⟩,⟨⟨Z637,(R (R Z5755 u106 106) u107 107),Z637,Z637⟩,⟨(R u65 Z1694 65),Z7075,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2894 56),(R (R Z4406 u53 53) u117 117)⟩,⟨⟨Z800,Z6076,Z800,Z800⟩,⟨Z1928,(R Z7252 u28 28),Z1928,Z1928⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R (R Z4695 u51 51) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5303 u51 51) u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z6468,Z1114,Z1114⟩,⟨(R (R Z2316 u46 46) u61 61),Z7586,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R u65 Z424 65),(R Z5627 u51 51),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),Z6926,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2585,(R Z4082 u106 106)⟩,⟨⟨Z679,(R (R (R Z5784 u53 53) u106 106) u117 117),Z679,Z679⟩,⟨Z1757,Z7101,Z1757,Z1757⟩,(R u121 Z2961 121),(R Z4486 u36 36)⟩,⟨⟨(R u65 Z847 65),Z6164,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1973,Z7298,Z1973,Z1973⟩,Z3375,(R Z4970 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z6524,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2388 126),(R Z7688 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3759⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z5672 u36 36) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6972 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2661 u119 119),Z4223⟩,⟨⟨Z705,(R Z5818 u51 51),Z705,Z705⟩,⟨Z1845,(R Z7135 u28 28),Z1845,Z1845⟩,Z3102,(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R Z913 u84 84),Z6236,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2061,Z7400,Z2061,Z2061⟩,Z3454,(R Z5022 u107 107)⟩⟩,⟨⟨⟨Z294,(R Z5395 u90 90),Z294,Z294⟩,⟨(R u57 Z1242 57),Z6592,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,(R Z7739 u28 28),Z2454,Z2454⟩,Z3854⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R (R Z5713 u53 53) u106 106) u117 117),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1651,Z7044,Z1651,Z1651⟩,(R (R Z2718 u84 84) u120 120),(R Z4292 u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5864 u51 51) u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1876,(R Z7205 u28 28),Z1876,Z1876⟩,(R u126 Z3195 126),(R (R Z4602 u51 51) u107 107)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R Z6312 u28 28),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u121 Z2128 121),Z7457,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3570,(R Z5202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5277 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1080,Z6406,Z1080,Z1080⟩,⟨Z2254,(R Z7527 u28 28),Z2254,Z2254⟩,Z3645⟩,⟨⟨(R u71 Z333 71),(R Z5552 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6895,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2504,Z3883⟩,⟨⟨Z649,(R Z5761 u106 106),Z649,Z649⟩,⟨(R u65 Z1703 65),Z7083,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2947 57),Z4427⟩,⟨⟨(R Z807 u76 76),Z6108,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1949 u46 46),Z7258,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R Z3315 u120 120) u127 127),(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R Z6493 u28 28),Z1121,Z1121⟩,⟨(R Z2321 u61 61),(R Z7591 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3718⟩,⟨⟨(R u65 Z431 65),(R (R Z5634 u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1557 63),Z6933,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2602,(R Z4087 u107 107)⟩,⟨⟨Z689,(R (R (R Z5792 u53 53) u107 107) u117 117),Z689,Z689⟩,⟨(R Z1762 u106 106),Z7105,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4499 u36 36) u53 53) u117 117)⟩,⟨⟨(R u65 Z854 65),Z6180,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2007 71),(R Z7322 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3382,(R Z4986 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5377 u51 51) u90 90) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6538 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2402,(R Z7694 u28 28),Z2402,Z2402⟩,Z3764⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z5680 u36 36),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨Z1633,Z6979,Z1633,Z1633⟩,(R Z2665 u119 119),Z4231⟩,⟨⟨(R u7 Z714 7),(R (R Z5824 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1850,Z7167,Z1850,Z1850⟩,Z3107,(R Z4564 u106 106)⟩,⟨⟨Z917,Z6252,Z917,Z917⟩,⟨Z2074,(R Z7413 u28 28),Z2074,Z2074⟩,Z3469,(R (R Z5032 u53 53) u117 117)⟩⟩,⟨⟨⟨Z298,(R (R (R Z5404 u53 53) u90 90) u117 117),Z298,Z298⟩,⟨(R (R Z1310 u28 28) u30 30),Z6636,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7778,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3861⟩,⟨⟨Z606,(R (R Z5720 u51 51) u107 107),Z606,Z606⟩,⟨Z1655,Z7051,Z1655,Z1655⟩,(R u62 (R u56 Z2787 56) 62),(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨Z754,Z5918,Z754,Z754⟩,⟨(R (R Z1897 u39 39) u53 53),(R Z7217 u28 28),(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,(R u126 Z3200 126),(R Z4614 u107 107)⟩,⟨⟨Z1023,Z6340,Z1023,Z1023⟩,⟨Z2160,Z7490,Z2160,Z2160⟩,Z3589,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5288 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1098 u30 30),Z6416,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2285,Z7557,Z2285,Z2285⟩,Z3671⟩,⟨⟨(R u71 Z368 71),(R (R Z5568 u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1490,Z6899,Z1490,Z1490⟩,(R u121 Z2535 121),(R Z4058 u90 90)⟩,⟨⟨Z654,(R Z5766 u106 106),Z654,Z654⟩,⟨Z1729,Z7088,Z1729,Z1729⟩,(R u121 Z2951 121),Z4439⟩,⟨⟨Z811,Z6120,Z811,Z811⟩,⟨Z1954,Z7284,Z1954,Z1954⟩,Z3328,(R (R Z4940 u36 36) u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z5348 u53 53) u90 90) u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1126,Z6500,Z1126,Z1126⟩,⟨Z2342,(R Z7595 u28 28),Z2342,Z2342⟩,Z3735⟩,⟨⟨(R u12 Z453 12),(R (R Z5653 u36 36) u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1582,Z6939,Z1582,Z1582⟩,Z2611,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z693,(R (R (R Z5798 u53 53) u107 107) u117 117),Z693,Z693⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z7124,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4518 u107 107)⟩,⟨⟨(R u20 Z875 20),Z6192,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u71 Z2018 71),Z7340,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3388,(R (R Z5008 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R (R Z5383 u90 90) u107 107),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨Z1222,(R Z6552 u28 28),Z1222,Z1222⟩,⟨(R Z2423 u39 39),Z7708,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3783⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5691 u36 36),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1639,Z7024,Z1639,Z1639⟩,(R u20 Z2681 20),(R Z4263 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5838 u51 51),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1858,Z7188,Z1858,Z1858⟩,Z3118,(R (R (R Z4576 u53 53) u106 106) u117 117)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z6284,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2081 u120 120),(R Z7434 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3528,(R (R (R Z5047 u51 51) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5511 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u27 Z1358 27),Z6680,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2482,Z7813,Z2482,Z2482⟩,Z3866⟩,⟨⟨Z621,(R Z5733 u51 51),Z621,Z621⟩,⟨Z1659,Z7059,Z1659,Z1659⟩,(R u126 Z2815 126),Z4379⟩,⟨⟨Z774,Z6036,Z774,Z774⟩,⟨Z1919,(R Z7238 u28 28),Z1919,Z1919⟩,(R u126 Z3204 126),(R (R Z4636 u53 53) u117 117)⟩,⟨⟨(R (R Z1049 u23 23) u53 53),Z6358,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z2196,Z7497,Z2196,Z2196⟩,Z3595,(R Z5238 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5296,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z6440,Z1105,Z1105⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z7578 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3696⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1498,Z6919,Z1498,Z1498⟩,(R Z2556 u117 117),Z4071⟩,⟨⟨(R Z674 u46 46),(R (R Z5774 u51 51) u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1744,Z7096,Z1744,Z1744⟩,(R u121 Z2955 121),Z4462⟩,⟨⟨(R u1 Z830 1),Z6136,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1966,Z7290,Z1966,Z1966⟩,Z3337,(R (R Z4947 u51 51) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5365 u90 90),Z194,Z194⟩,⟨(R u71 Z1161 71),Z6508,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2347,Z7627,Z2347,Z2347⟩,Z3753⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z5663 u36 36) u106 106) u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1603 u127 127),Z6955,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2648,Z4203⟩,⟨⟨Z701,(R Z5805 u107 107),Z701,Z701⟩,⟨Z1797,(R Z7130 u28 28),Z1797,Z1797⟩,Z3071,(R (R Z4540 u53 53) u117 117)⟩,⟨⟨Z897,Z6208,Z897,Z897⟩,⟨(R u56 Z2044 56),Z7365,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3443,(R (R Z5016 u51 51) u106 106)⟩⟩,⟨⟨⟨Z290,(R Z5390 u90 90),Z290,Z290⟩,⟨(R (R Z1233 u84 84) u120 120),Z6572,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7728,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3832⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z5708 u106 106) u107 107),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1644,Z7040,Z1644,Z1644⟩,Z2700,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u71 Z739 71),(R (R Z5848 u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1868 u68 68),Z7198,(R Z1868 u68 68),(R Z1868 u68 68)⟩,Z3123,(R Z4594 u107 107)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),Z6304,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u57 Z2089 57),(R Z7448 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3564,(R (R Z5198 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5519,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6887,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2490,Z7849,Z2490,Z2490⟩,Z3875⟩,⟨⟨Z628,(R (R (R Z5743 u51 51) u53 53) u117 117),Z628,Z628⟩,⟨(R u1 Z1677 1),Z7069,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u56 (R u55 Z2881 55) 56),(R Z4387 u107 107)⟩,⟨⟨Z788,Z6056,Z788,Z788⟩,⟨(R Z1923 u117 117),Z7246,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3208 126),Z4666⟩,⟨⟨Z1070,Z6368,Z1070,Z1070⟩,⟨(R Z2212 u59 59),(R Z7512 u28 28),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3615,(R (R Z5253 u36 36) u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5272 u51 51) u106 106),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1076,Z6392,Z1076,Z1076⟩,⟨Z2248,(R Z7523 u28 28),Z2248,Z2248⟩,Z3620⟩,⟨⟨(R u71 Z330 71),(R Z5545 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1461,Z6892,Z1461,Z1461⟩,Z2501,Z3880⟩,⟨⟨Z644,(R (R (R Z5756 u51 51) u106 106) u107 107),Z644,Z644⟩,⟨(R u65 Z1695 65),Z7078,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u56 Z2904 56) u64 64),(R (R Z4407 u53 53) u117 117)⟩,⟨⟨Z804,Z6092,Z804,Z804⟩,⟨Z1937,(R Z7253 u28 28),Z1937,Z1937⟩,(R u126 Z3302 126),(R (R Z4715 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5308 u53 53) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,Z6472,Z1115,Z1115⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7588 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3713⟩,⟨⟨(R u65 Z427 65),(R (R Z5628 u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),Z6928,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2586,(R Z4083 u106 106)⟩,⟨⟨Z680,(R Z5789 u107 107),Z680,Z680⟩,⟨(R Z1759 u106 106),Z7102,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u121 Z2962 121),(R Z4490 u36 36)⟩,⟨⟨(R u65 Z849 65),Z6172,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,Z7300,Z1974,Z1974⟩,Z3376,Z4971⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5374 u90 90) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1177 u119 119),Z6526,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u126 Z2390 126),(R Z7690 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3760⟩,⟨⟨Z493,(R (R Z5673 u36 36) u107 107),Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6973,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2662 u119 119),Z4224⟩,⟨⟨(R u7 Z707 7),(R (R Z5819 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1846,Z7141,Z1846,Z1846⟩,Z3103,(R Z4559 u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6240,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2067,(R Z7401 u28 28),Z2067,Z2067⟩,Z3455,Z5029⟩⟩,⟨⟨⟨Z295,(R Z5397 u90 90),Z295,Z295⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6596,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2459,(R Z7759 u28 28),Z2459,Z2459⟩,Z3858⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z5717 u107 107),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1652,Z7046,Z1652,Z1652⟩,Z2772,(R (R Z4294 u51 51) u90 90)⟩,⟨⟨(R u71 Z748 71),Z5878,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1893 u39 39),Z7211,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 Z3197 126),(R (R (R Z4606 u53 53) u107 107) u117 117)⟩,⟨⟨(R u20 Z983 20),Z6316,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7459,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3572,(R (R Z5203 u51 51) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5279 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,Z6408,Z1082,Z1082⟩,⟨(R u12 Z2255 12),(R Z7528 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3651⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5555 u53 53) u107 107) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6896,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2505,Z3885⟩,⟨⟨Z651,(R Z5762 u106 106),Z651,Z651⟩,⟨(R u65 Z1704 65),Z7084,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z4431 u106 106)⟩,⟨⟨Z808,Z6110,Z808,Z808⟩,⟨Z1951,Z7261,Z1951,Z1951⟩,Z3318,Z4929⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5344 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R Z6494 u28 28),Z1123,Z1123⟩,⟨Z2325,(R Z7592 u28 28),Z2325,Z2325⟩,Z3719⟩,⟨⟨Z436,(R (R Z5639 u53 53) u117 117),Z436,Z436⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6934,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,Z2607,Z4091⟩,⟨⟨Z690,(R Z5794 u107 107),Z690,Z690⟩,⟨(R Z1763 u106 106),Z7107,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4506 u36 36)⟩,⟨⟨(R u65 Z856 65),Z6184,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),(R Z7333 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3384,(R (R Z4992 u36 36) u106 106)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z247,Z247⟩,⟨(R u56 Z1197 56),(R Z6544 u28 28),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u63 Z2404 63),(R Z7695 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3776⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z5683 u36 36) u53 53) u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1635,(R Z6982 u28 28),Z1635,Z1635⟩,Z2666,(R (R Z4239 u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),Z5826,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1852,Z7168,Z1852,Z1852⟩,Z3115,(R Z4566 u106 106)⟩,⟨⟨Z956,(R Z6256 u28 28),Z956,Z956⟩,⟨(R Z2077 u120 120),Z7414,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3475,Z5034⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23) u39 39),(R Z5406 u90 90),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23) u39 39),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23) u39 39)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6644,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7779,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3862⟩,⟨⟨Z609,Z5725,Z609,Z609⟩,⟨Z1656,Z7054,Z1656,Z1656⟩,(R u62 Z2789 62),(R Z4306 u90 90)⟩,⟨⟨Z758,Z5942,Z758,Z758⟩,⟨Z1898,Z7223,Z1898,Z1898⟩,(R u126 Z3201 126),Z4623⟩,⟨⟨(R Z1044 u23 23),Z6342,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2161 u46 46),(R Z7491 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3591,(R Z5225 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5290,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1100 u30 30),Z6424,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7559,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3675⟩,⟨⟨(R u71 Z369 71),(R (R Z5573 u53 53) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1495,(R Z6907 u28 28),Z1495,Z1495⟩,(R u121 Z2541 121),(R Z4059 u90 90)⟩,⟨⟨Z657,(R Z5768 u106 106),Z657,Z657⟩,⟨(R (R Z1735 u2 2) u36 36),Z7091,(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,(R u121 Z2952 121),Z4443⟩,⟨⟨(R u1 Z817 1),Z6126,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,Z7285,Z1957,Z1957⟩,Z3331,(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5353 u36 36) u90 90) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,Z6502,Z1127,Z1127⟩,⟨Z2344,Z7603,Z2344,Z2344⟩,Z3737⟩,⟨⟨(R u12 Z456 12),(R Z5656 u36 36),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1600 u91 91),Z6940,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2612,(R (R Z4108 u53 53) u117 117)⟩,⟨⟨Z696,(R Z5800 u107 107),Z696,Z696⟩,⟨(R (R (R (R Z1788 u3 3) u36 36) u39 39) u51 51),Z7125,(R (R (R (R Z1788 u3 3) u36 36) u39 39) u51 51),(R (R (R (R Z1788 u3 3) u36 36) u39 39) u51 51)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4519 u107 107)⟩,⟨⟨(R u20 Z877 20),(R Z6194 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u71 Z2021 71),Z7348,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3390,(R (R Z5012 u106 106) u107 107)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R Z5384 u90 90) u107 107),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨(R Z1229 u84 84),(R Z6554 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2429,Z7715,Z2429,Z2429⟩,Z3823⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5694 u36 36) u53 53) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1640,Z7037,Z1640,Z1640⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z4266 u36 36) u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z5839 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1861,Z7189,Z1861,Z1861⟩,Z3119,(R Z4582 u106 106)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z6294,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2082 u120 120),Z7442,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3531,(R Z5194 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5513,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z6884,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2485,Z7824,Z2485,Z2485⟩,Z3868⟩,⟨⟨Z623,(R (R Z5734 u53 53) u117 117),Z623,Z623⟩,⟨(R u1 Z1663 1),Z7061,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2816 126),(R Z4383 u106 106)⟩,⟨⟨(R u12 Z777 12),Z6044,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1920 u117 117),Z7241,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3205 126),(R Z4654 u51 51)⟩,⟨⟨Z1051,Z6360,Z1051,Z1051⟩,⟨Z2198,Z7499,Z2198,Z2198⟩,Z3596,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5298 u51 51),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,Z6452,Z1106,Z1106⟩,⟨Z2295,Z7579,Z2295,Z2295⟩,Z3707⟩,⟨⟨(R u65 Z418 65),(R Z5617 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),Z6920,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2560,(R Z4074 u36 36)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5775 u53 53) u106 106) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1750,(R Z7097 u28 28),Z1750,Z1750⟩,(R u121 Z2956 121),(R (R Z4474 u36 36) u106 106)⟩,⟨⟨(R u65 Z840 65),Z6144,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,Z7293,Z1968,Z1968⟩,Z3341,(R (R (R Z4948 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5367 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),Z6512,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2377 126),(R Z7633 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3754⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5665 u36 36) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6960,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,Z2649,(R Z4215 u106 106)⟩,⟨⟨Z702,(R (R (R (R Z5807 u51 51) u53 53) u107 107) u117 117),Z702,Z702⟩,⟨(R Z1813 u107 107),(R Z7132 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z3092 u59 59) u64 64),Z4546⟩,⟨⟨Z909,Z6212,Z909,Z909⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z7383,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,Z3446,(R (R (R Z5017 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨Z291,(R Z5391 u90 90),Z291,Z291⟩,⟨(R (R Z1234 u84 84) u120 120),Z6576,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2451 u127 127),(R Z7734 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3833⟩,⟨⟨(R u12 Z553 12),(R Z5709 u106 106),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1646,Z7041,Z1646,Z1646⟩,Z2706,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5853 u51 51) u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1869 u68 68),Z7200,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4595 u107 107)⟩,⟨⟨(R u20 Z974 20),Z6306,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2091 57),(R Z7449 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3566,(R (R Z5199 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5521 u36 36),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6888,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2495,Z3876⟩,⟨⟨Z631,(R (R Z5748 u53 53) u117 117),Z631,Z631⟩,⟨(R u1 Z1678 1),Z7071,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u56 (R u55 Z2884 55) 56),(R Z4388 u107 107)⟩,⟨⟨Z794,Z6060,Z794,Z794⟩,⟨Z1924,(R Z7248 u28 28),Z1924,Z1924⟩,(R u126 Z3209 126),Z4667⟩,⟨⟨(R Z1072 u117 117),Z6376,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2242,Z7515,Z2242,Z2242⟩,Z3616,(R (R (R Z5254 u36 36) u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22377 ok22377)
