import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33255 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008889885857628184) (lf 8781587032269226901566) (lf 155653)) (node (lf 1368201) (lf 8486484158687564480566) (lf 1368201) (lf 1368201)) (node (lf 44535388872717) (lf 1130494775330652172) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 747674506507845644) (lf 2056403) (lf 2056403))) (node (node (lf 1206988891270258692) (lf 8043591149838238384156) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132504104607889) (lf 900825485704495168) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794259) (lf 1103475378200330276) (lf 1794259) (lf 1794259)) (node (lf 3211543) (lf 7453250299084138692628) (lf 3211543) (lf 3211543))) (node (node (lf 99516071190661) (lf 94565114003500) (lf 99516071190661) (lf 99516071190661)) (node (lf 34088820293674) (lf 1035937873914544200) (lf 34088820293674) (lf 34088820293674)) (node (lf 1843297) (lf 1103496270666399806) (lf 1843297) (lf 1843297)) (node (lf 900805696709787676) (lf 6494001596149522546714) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 14966579355) (lf 1117004869854134324) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 1035947769519194202) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040009) (lf 828752500516749320) (lf 2040009) (lf 2040009)) (node (lf 1080980467862077524) (lf 7305703377987562766374) (lf 1080980467862077524) (lf 1080980467862077524)))) (node (node (node (lf 1335435) (lf 8043681219631762702360) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 900825483422728250) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 1103478675661520916) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781943) (lf 855785093665898508) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 7379562406379015110684) (lf 1187979) (lf 1187979)) (node (lf 3557064724) (lf 1117012567240949824) (lf 3557064724) (lf 3557064724)) (node (lf 1728663) (lf 1130507971215212582) (lf 1728663) (lf 1728663)) (node (lf 3309861) (lf 8191237155624174780436) (lf 3309861) (lf 3309861))) (node (node (lf 1252030384833749010) (lf 900814491930394668) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12886466742) (lf 8412724216084984234060) (lf 12886466742) (lf 12886466742)) (node (lf 15369789603) (lf 1130534362313244752) (lf 15369789603) (lf 15369789603)) (node (lf 1080962875944468532) (lf 1071947978161569824) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 11476967587) (lf 8486511179185817124916) (lf 11476967587) (lf 11476967587)) (node (lf 13893165251) (lf 1080987064327864416) (lf 13893165251) (lf 13893165251)) (node (lf 69826572574827) (lf 7674611221371986198536) (lf 69826572574827) (lf 69826572574827)) (node (lf 136355549077616) (lf 7305703380186586021930) (lf 136355549077616) (lf 136355549077616)))) (node (node (node (lf 4630814725) (lf 8486457120597125791768) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 954875276826345530) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1130507970141470742) (lf 1712209) (lf 1712209)) (node (lf 69826908110910) (lf 6493929535256949604372) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 936845489248239752) (lf 954848891365916700) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091735) (lf 136352327778368) (lf 105015777091735) (lf 105015777091735)) (node (lf 1646745) (lf 1130514568553513002) (lf 1646745) (lf 1646745)) (node (lf 3342667) (lf 6494001593950499291158) (lf 3342667) (lf 3342667))) (node (node (lf 10268893321) (lf 8855464070661142249516) (lf 10268893321) (lf 10268893321)) (node (lf 140750441922736) (lf 8486511196778003169364) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455)) (node (lf 9329000506) (lf 1071961172301299744) (lf 9329000506) (lf 9329000506))) (node (node (lf 12148056227) (lf 1117024661063729204) (lf 12148056227) (lf 12148056227)) (node (lf 14027399367) (lf 131949851967594) (lf 14027399367) (lf 14027399367)) (node (lf 7584202800) (lf 7305766411889671651336) (lf 7584202800) (lf 7584202800)) (node (lf 6715389545532692463640) (lf 936849889374634032) (lf 6715389545532692463640) (lf 6715389545532692463640)))) (node (node (node (lf 1122313) (lf 8486529178191163850776) (lf 1122313) (lf 1122313)) (node (lf 909355) (lf 1035951066443415610) (lf 909355) (lf 909355)) (node (lf 123709085556881) (lf 1130534358689366042) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326211) (lf 101165002129428) (lf 3326211) (lf 3326211))) (node (node (lf 29139004497941) (lf 7379508371979579588652) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526455) (lf 8855419050058031251528) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331868826) (lf 1103512762401538096) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 774702708119928856) (lf 7231979443291280621590) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 1286173) (lf 8043645206227906461748) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1117024663211212884) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 828747002958528520) (lf 16175128805) (lf 16175128805)) (node (lf 1026930675263766600) (lf 882806693040783396) (lf 1026930675263766600) (lf 1026930675263766600))) (node (node (lf 1368103) (lf 7822320307239519846454) (lf 1368103) (lf 1368103)) (node (lf 1486246156249423938) (lf 1130500272620437512) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 974947) (lf 6272559594774731063308) (lf 974947) (lf 974947)) (node (lf 8855247886883911794712) (lf 1071964475802632260) (lf 8855247886883911794712) (lf 8855247886883911794712))))) (node (node (node (node (lf 548883) (lf 136349642866712) (lf 548883) (lf 548883)) (node (lf 12416491657) (lf 1117015865104793654) (lf 12416491657) (lf 12416491657)) (node (lf 43985633050636) (lf 1130500272888872972) (lf 43985633050636) (lf 43985633050636)) (node (lf 1728691) (lf 882782497342226444) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 8855247889082935050268) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 7822338327135587500096) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 134702523777060) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 7453277320681902964756) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670533) (lf 8043645201829859950636) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 1117024662405906504) (lf 1564735) (lf 1564735)) (node (lf 53332622835744) (lf 1103490773510832196) (lf 53332622835744) (lf 53332622835744)) (node (lf 85771235967004) (lf 7305703371390492999706) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 999903581552459926) (lf 8486457135990288580660) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172896167502018) (lf 1080983765792981082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 60480320978986) (lf 828753600028393480) (lf 60480320978986) (lf 60480320978986)) (node (lf 1035947770391609434) (lf 891813892429758502) (lf 1035947770391609434) (lf 1035947770391609434)))) (node (node (node (lf 1597603) (lf 900803495471939608) (lf 1597603) (lf 1597603)) (node (lf 94569476931722) (lf 1035933474257109050) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062963875027648652) (lf 1103489670777962516) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17249018041) (lf 936849886958714892) (lf 17249018041) (lf 17249018041))) (node (node (lf 1302667) (lf 8855301932278463594524) (lf 1302667) (lf 1302667)) (node (lf 1098979476296319140) (lf 1117015865775882304) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023623) (lf 1130512369261789222) (lf 2023623) (lf 2023623)) (node (lf 3350935) (lf 693636808134836246) (lf 3350935) (lf 3350935))) (node (node (lf 10671562903) (lf 8265096202707324796972) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 1117019165116121164) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 630578716770140168) (lf 1876069) (lf 1876069)) (node (lf 900819990092513334) (lf 882802288551657504) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 12013854883) (lf 1008905281033994292) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 1117019166726733924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 7305703361494888349704) (lf 69826438324327) (lf 69826438324327)) (node (lf 702645108646051864) (lf 882806693443436586) (lf 702645108646051864) (lf 702645108646051864)))) (node (node (node (lf 13221568645) (lf 954846692342661144) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 136353132675130) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1130534358420930582) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018081) (lf 8191029990041315360788) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 981870487788011548) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 918844282260521032) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101239449) (lf 1130534359763107882) (lf 15101239449) (lf 15101239449)) (node (lf 3260753) (lf 7674593214670058078230) (lf 3260753) (lf 3260753))) (node (node (lf 828746454143238280) (lf 1080958476085968940) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5033730115) (lf 1008922873220038740) (lf 5033730115) (lf 5033730115)) (node (lf 531485236082262054) (lf 8781316786604770230280) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 900825487650652224) (lf 936857579513495584) (lf 900825487650652224) (lf 900825487650652224))) (node (node (lf 125906229436579) (lf 954863182198292534) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1103463281693196296) (lf 14027399365) (lf 14027399365)) (node (lf 17248952559) (lf 7305793433487435923464) (lf 17248952559) (lf 17248952559)) (node (lf 8264916047727113371672) (lf 7674728336952530599984) (lf 8264916047727113371672) (lf 8264916047727113371672)))) (node (node (node (lf 1188989885655097348) (lf 1117019161626460184) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1450033) (lf 125352782102586) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966728) (lf 134701985955872) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3260681) (lf 936830091722489876) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 810742498040643628) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 1008916274808094792) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 134703329247300) (lf 1826911) (lf 1826911)) (node (lf 918817895927611416) (lf 8191237156723686408214) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 18143888187405) (lf 8855301945472603127860) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1008926170412744794) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081639) (lf 7674539163777948139528) (lf 16712081639) (lf 16712081639)) (node (lf 136352864723016) (lf 7674701308757696561188) (lf 136352864723016) (lf 136352864723016))) (node (node (lf 1324114369164140578) (lf 8855337975369133785142) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 120410416455883) (lf 1103489669972656136) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 7305577262904345001996) (lf 679987) (lf 679987)) (node (lf 7084369463003828371480) (lf 1071965575314260038) (lf 7084369463003828371480) (lf 7084369463003828371480))))) (node (node (node (node (lf 1204357) (lf 8265006119719660945432) (lf 1204357) (lf 1204357)) (node (lf 1515697) (lf 1026920779055136822) (lf 1515697) (lf 1515697)) (node (lf 130305886871749) (lf 1103496267310956556) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 828752500785184780) (lf 2007253) (lf 2007253))) (node (node (lf 112710479093893) (lf 7084369465202851627036) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 8265096213702441074752) (lf 12148170899) (lf 12148170899)) (node (lf 46734747664404) (lf 1130517866685792292) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277083) (lf 891813891221798932) (lf 3277083) (lf 3277083))) (node (node (lf 7822122132367603810436) (lf 864785694911365164) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592311) (lf 8265096220299510841420) (lf 4362592311) (lf 4362592311)) (node (lf 17248821457) (lf 1130514570432561222) (lf 17248821457) (lf 17248821457)) (node (lf 85771236130844) (lf 936849887898239002) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 53330676293657) (lf 954862085505450036) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172895966150788) (lf 1026943868799320160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177933) (lf 7453232278088559411208) (lf 16175177933) (lf 16175177933)) (node (lf 1035951068658057312) (lf 1071957877524906022) (lf 1035951068658057312) (lf 1035951068658057312)))) (node (node (node (lf 1409359877) (lf 7822338305145354944536) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 981894675969933370) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1130488178931875862) (lf 16040730831) (lf 16040730831)) (node (lf 2056429) (lf 8781505939988143390732) (lf 2056429) (lf 2056429))) (node (node (lf 1695903) (lf 1117002669220233244) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1117018064799170624) (lf 1499191) (lf 1499191)) (node (lf 1843413) (lf 1130525563401519142) (lf 1843413) (lf 1843413)) (node (lf 3162439) (lf 101165136347158) (lf 3162439) (lf 3162439))) (node (node (lf 6715326495144419672198) (lf 1117009267363840044) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362469408) (lf 136353133084748) (lf 4362469408) (lf 4362469408)) (node (lf 6778552356) (lf 7231754255613330292744) (lf 6778552356) (lf 6778552356)) (node (lf 1035927978913873974) (lf 107764488110112) (lf 1035927978913873974) (lf 1035927978913873974))) (node (node (lf 8338730055520019054755) (lf 1026919679543509044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 125352782151780) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108085478) (lf 855785093397463048) (lf 16108085478) (lf 16108085478)) (node (lf 8043483061248158040088) (lf 1071957877793341482) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 11074183301) (lf 981868288764755992) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1080980466318344250) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513271053890756680) (lf 1130496975293464602) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17248821441) (lf 828747003763834900) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 8486511165991677591580) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8043735289215570313288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7305703369191469744150) (lf 3318163) (lf 3318163))) (node (node (lf 1270064574820999186) (lf 136350985601068) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 14161584323) (lf 1026937271729553492) (lf 14161584323) (lf 14161584323)) (node (lf 16577847527) (lf 828744803935240200) (lf 16577847527) (lf 16577847527)) (node (lf 918844284206678088) (lf 999913472794427424) (lf 918844284206678088) (lf 918844284206678088))) (node (node (lf 12148056197) (lf 1080963973643714614) (lf 12148056197) (lf 12148056197)) (node (lf 13490495625) (lf 1130488177992351752) (lf 13490495625) (lf 13490495625)) (node (lf 16175177937) (lf 8781532959386884407304) (lf 16175177937) (lf 16175177937)) (node (lf 1116987275788779544) (lf 909831590682116158) (lf 1116987275788779544) (lf 1116987275788779544)))) (node (node (node (lf 13490135177) (lf 1117024659184680984) (lf 13490135177) (lf 13490135177)) (node (lf 1369155863667154988) (lf 126452293746746) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8855446076609906933904) (lf 138001460477984) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195149) (lf 7453223277486374420500) (lf 3195149) (lf 3195149))) (node (node (lf 99516071190675) (lf 819749694074175532) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 8486529204579442917448) (lf 12416622745) (lf 12416622745)) (node (lf 192422991364191) (lf 134704134553680) (lf 192422991364191) (lf 192422991364191)) (node (lf 1008889888743620632) (lf 747682203089240090) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 86322065875085) (lf 8486403092794760036404) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342723) (lf 8486529214475047567450) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892553) (lf 792708304429383688) (lf 1892553) (lf 1892553)) (node (lf 981896878281670732) (lf 8191237164420267802660) (lf 981896878281670732) (lf 981896878281670732))) (node (node (lf 11879637157) (lf 1117004869988352054) (lf 11879637157) (lf 11879637157)) (node (lf 927853687049044106) (lf 1130514566271811592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 7305586270103599759372) (lf 2007267) (lf 2007267)) (node (lf 8412535036313332006936) (lf 7305793463174249873470) (lf 8412535036313332006936) (lf 8412535036313332006936))))) (node (node (node (node (lf 1204359) (lf 1116998270905221144) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 136351656525878) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 137998641659924) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 7305658327697637818380) (lf 7986798647) (lf 7986798647))) (node (node (lf 7526974222789667537028) (lf 864776894657544220) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 954868682575216704) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 1130500274633703462) (lf 14295802005) (lf 14295802005)) (node (lf 3244321) (lf 7231979442191768993812) (lf 3244321) (lf 3244321))) (node (node (lf 7822230220957885309060) (lf 8486403088396713525292) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 69823216705591) (lf 1117009269511323724) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 1103512763877933126) (lf 7181475939) (lf 7181475939)) (node (lf 94567328989228) (lf 855775192826560544) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 1297089473536073752) (lf 8855419039062914973748) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1468229558448218178) (lf 1035951068054077536) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15906480301) (lf 6494019600652427411464) (lf 15906480301) (lf 15906480301)) (node (lf 136354743804004) (lf 7305793449980110340134) (lf 136354743804004) (lf 136354743804004)))) (node (node (node (lf 2483134469) (lf 1117004867975086104) (lf 2483134469) (lf 2483134469)) (node (lf 26391299309580) (lf 109958276907066) (lf 26391299309580) (lf 26391299309580)) (node (lf 14966972615) (lf 1130496975025029142) (lf 14966972615) (lf 14966972615)) (node (lf 140754267570412) (lf 7453376395475658784780) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 14026940557) (lf 8412670146501176623132) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 1035933475868033088) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843401) (lf 1130500274902138922) (lf 1843401) (lf 1843401)) (node (lf 3342663) (lf 936831191234117654) (lf 3342663) (lf 3342663))) (node (node (lf 18143619768329) (lf 8855419034664868462636) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197695665) (lf 8855419056655101018196) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 6124985639985762959368) (lf 125909316706469) (lf 125909316706469)) (node (lf 109960223064122) (lf 122058139484192) (lf 109960223064122) (lf 109960223064122))) (node (node (lf 10773132750418740527108) (lf 1035926878798266420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512069) (lf 136354877751398) (lf 13490512069) (lf 13490512069)) (node (lf 16040902862) (lf 936849886690279432) (lf 16040902862) (lf 16040902862)) (node (lf 702645111867277336) (lf 7674728333653995716650) (lf 702645111867277336) (lf 702645111867277336)))) (node (node (node (lf 1122439) (lf 8412724187497681911832) (lf 1122439) (lf 1122439)) (node (lf 516145) (lf 1035947767908483130) (lf 516145) (lf 516145)) (node (lf 123709085556937) (lf 1103490770692259866) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 7674539170375017906196) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 1117019161894895644) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 8855392028460266979400) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033282596890) (lf 1130514568956166192) (lf 50033282596890) (lf 50033282596890)) (node (lf 3187075) (lf 891813891356016662) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 900818886352912436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 1035944470984310868) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 8191029983444245594120) (lf 15503777959) (lf 15503777959)) (node (lf 981894678989979720) (lf 828755800930730020) (lf 981894678989979720) (lf 981894678989979720))) (node (node (lf 125906229502117) (lf 8412580088802280210486) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646729) (lf 1103473177297993736) (lf 1646729) (lf 1646729)) (node (lf 17248952497) (lf 7674755336560062316552) (lf 17248952497) (lf 17248952497)) (node (lf 8043591147639215128600) (lf 891820490707484740) (lf 8043591147639215128600) (lf 8043591147639215128600)))) (node (node (node (lf 1400971) (lf 8486276978811053899804) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 136355548889146) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 134706147213344) (lf 1745107) (lf 1745107)) (node (lf 3178773) (lf 7305658332095684329492) (lf 3178773) (lf 3178773))) (node (node (lf 117110136283283) (lf 1116992774689177644) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184537) (lf 1026930674659786824) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321375) (lf 138004682702958) (lf 15101321375) (lf 15101321375)) (node (lf 136349643530264) (lf 882790193923620890) (lf 136349643530264) (lf 136349643530264))) (node (node (lf 86321998758028) (lf 900818889976905780) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182403) (lf 1026940570264436826) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876169) (lf 891787497707929608) (lf 1876169) (lf 1876169)) (node (lf 136353133191244) (lf 6494019617145101828134) (lf 136353133191244) (lf 136353133191244))) (node (node (lf 12416589991) (lf 8855392018564662329398) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 1103512759717183496) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 7010456379322219577356) (lf 2023651) (lf 2023651)) (node (lf 900803493190123544) (lf 8191246185913173721150) (lf 900803493190123544) (lf 900803493190123544)))))) (node (node (node (node (node (lf 286725) (lf 1026904284635545624) (lf 7674737355146901635140) (lf 286725)) (node (lf 12416589989) (lf 8855419040162426601526) (lf 12416589989) (lf 12416589989)) (node (lf 43985633099844) (lf 1103475376589717516) (lf 43985633099844) (lf 43985633099844)) (node (lf 2056371) (lf 765688905285763084) (lf 2056371) (lf 2056371))) (node (node (lf 1207006483456303108) (lf 8412526031313100505116) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1080969475564863632) (lf 8855337980866691924032) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728707) (lf 1130496975964553252) (lf 1728707) (lf 1728707)) (node (lf 3227927) (lf 828759098391920660) (lf 3227927) (lf 3227927))) (node (node (lf 117108257235077) (lf 136350985044012) (lf 117108257235077) (lf 117108257235077)) (node (lf 34088820293658) (lf 1080973869248757832) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332689952801) (lf 1130517868430622782) (lf 53332689952801) (lf 53332689952801)) (node (lf 918820095219302428) (lf 828753601236353050) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 12819095703) (lf 8043735278220454035508) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 1080983764853407834) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664420122824) (lf 7674584199774221926408) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 136353670029396) (lf 7453277330577507614758) (lf 136353670029396) (lf 136353670029396)))) (node (node (node (lf 1597579) (lf 8265042148516679974936) (lf 1597579) (lf 1597579)) (node (lf 7181131819) (lf 954868679756480570) (lf 7181131819) (lf 7181131819)) (node (lf 8707800064226900869260) (lf 134702523645972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023607) (lf 882806691430170636) (lf 2023607) (lf 2023607))) (node (node (lf 1187975) (lf 8043645193033766928412) (lf 1187975) (lf 1187975)) (node (lf 101716973740181) (lf 8412724209487914467392) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827015) (lf 1103489671985922086) (lf 1827015) (lf 1827015)) (node (lf 3260711) (lf 7674737328758622568468) (lf 3260711) (lf 3260711))) (node (node (lf 152835740336151) (lf 7822338316140471222316) (lf 152835740336151) (lf 152835740336151)) (node (lf 12886466718) (lf 1117015866581188684) (lf 12886466718) (lf 12886466718)) (node (lf 15504007363) (lf 1130534363252768862) (lf 15504007363) (lf 15504007363)) (node (lf 136351522545716) (lf 936842186350477344) (lf 136351522545716) (lf 136351522545716))) (node (node (lf 12013838499) (lf 1008905279691817012) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 136354475262048) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826572574823) (lf 828759097586614280) (lf 69826572574823) (lf 69826572574823)) (node (lf 136355549110384) (lf 7453277332776530870314) (lf 136355549110384) (lf 136355549110384)))) (node (node (node (lf 9463472261) (lf 954846691000483864) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1035940071326974010) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1103489670912180246) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826907979838) (lf 828744804740546580) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1204243) (lf 8265123215508996046876) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 8265060189303468556360) (lf 101717107859607) (lf 101717107859607)) (node (lf 2039961) (lf 1103496269324222506) (lf 2039961) (lf 2039961)) (node (lf 3178833) (lf 828753600967917590) (lf 3178833) (lf 3178833))) (node (node (lf 12416393367) (lf 1117018063456993324) (lf 12416393367) (lf 12416393367)) (node (lf 140750441873584) (lf 1008922871877861460) (lf 140750441873584) (lf 140750441873584)) (node (lf 56631493189671) (lf 7305577260705321746440) (lf 56631493189671) (lf 56631493189671)) (node (lf 131950724382778) (lf 891820483057057824) (lf 131950724382778) (lf 131950724382778))) (node (node (lf 15369281699) (lf 1080962875072053300) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614601) (lf 16644030570) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129789599792) (lf 7674701293364533772296) (lf 62129789599792) (lf 62129789599792)) (node (lf 774702702684110872) (lf 1071957878195994672) (lf 774702702684110872) (lf 774702702684110872)))) (node (node (node (lf 145137145552900) (lf 8855464059666025971736) (lf 145137145552900) (lf 145137145552900)) (node (lf 516135) (lf 136354475016250) (lf 516135) (lf 516135)) (node (lf 132505178579089) (lf 134701314785312) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178761) (lf 855765297221861396) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 8043591158634331406380) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719513) (lf 1117012567777820744) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331803290) (lf 1130534360165761072) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 819738704393715736) (lf 7305766419586253045782) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 18143888236565) (lf 8265006135112823734324) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 1080980467258097748) (lf 55531042021443) (lf 55531042021443)) (node (lf 16711999717) (lf 7010456377123196321800) (lf 16711999717) (lf 16711999717)) (node (lf 1035937874518523976) (lf 891813892295540772) (lf 1035937874518523976) (lf 1035937874518523976))) (node (node (lf 3691307043) (lf 8412616117599299239990) (lf 3691307043) (lf 3691307043)) (node (lf 1486246157188956235) (lf 134702523547656) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 974899) (lf 6493920523659648335884) (lf 974899) (lf 974899)) (node (lf 1116991673835356184) (lf 909835988728627270) (lf 1116991673835356184) (lf 1116991673835356184))))) (node (node (node (node (lf 1161964990027153412) (lf 83571339903000) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1515685) (lf 1026920777712959542) (lf 1515685) (lf 1515685)) (node (lf 114912724082885) (lf 138001058463756) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056518695862450) (lf 891789696731185164) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112710479126669) (lf 1116991674103791644) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873587) (lf 8855355995265201438784) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 138001058660388) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 7674638249566820237332) (lf 3162395) (lf 3162395))) (node (node (lf 117110136348821) (lf 864785693569187884) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356244535) (lf 1080973870188331080) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510215200) (lf 1103496271069052996) (lf 6510215200) (lf 6510215200)) (node (lf 1080949681804935196) (lf 855785094605422618) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 35736342732825) (lf 954862084163272756) (lf 35736342732825) (lf 35736342732825)) (node (lf 7822338331541218279556) (lf 136354072608858) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320782378) (lf 7010510420318724866056) (lf 60480320782378) (lf 60480320782378)) (node (lf 119856096428122) (lf 909828290939273254) (lf 119856096428122) (lf 119856096428122)))) (node (node (node (lf 7158066364012550996100) (lf 8855337958876459368472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476942986) (lf 105560230330426) (lf 11476942986) (lf 11476942986)) (node (lf 14027448523) (lf 1103490770289606676) (lf 14027448523) (lf 14027448523)) (node (lf 2039993) (lf 999900281742016524) (lf 2039993) (lf 2039993))) (node (node (lf 1695883) (lf 1116998271173656604) (lf 1695883) (lf 1695883)) (node (lf 1098979476296319124) (lf 8486529200181396406336) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1630359) (lf 1130514568285077542) (lf 1630359) (lf 1630359)) (node (lf 3178821) (lf 6272586621870053474326) (lf 3178821) (lf 3178821))) (node (node (lf 12282175639) (lf 8412670155297269645356) (lf 12282175639) (lf 12282175639)) (node (lf 35738356162593) (lf 136353132920908) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778798148) (lf 6124949611188743929864) (lf 6778798148) (lf 6778798148)) (node (lf 954863185889493046) (lf 891809487940616224) (lf 954863185889493046) (lf 954863185889493046))) (node (node (lf 15235080355) (lf 1026919678201331764) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1035953267077333092) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 7674638242969750470664) (lf 7449960551) (lf 7449960551)) (node (lf 7084252369413516525592) (lf 891813892698193962) (lf 7084252369413516525592) (lf 7084252369413516525592)))) (node (node (node (lf 10000375941) (lf 8265123213309972791320) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 112158642372666) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513262256791060552) (lf 137999044313114) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17249018049) (lf 693635708623208468) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570224147) (lf 8855419025868775440412) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322647) (lf 8855355999663247949896) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711852233) (lf 134702523875376) (lf 16711852233) (lf 16711852233)) (node (lf 3342673) (lf 6494019608349008805910) (lf 3342673) (lf 3342673))) (node (node (lf 1269787) (lf 136350985437228) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8486529211176512684116) (lf 5033746499) (lf 5033746499)) (node (lf 16040911075) (lf 675614713043927048) (lf 16040911075) (lf 16040911075)) (node (lf 918839886160166976) (lf 999907975236206624) (lf 918839886160166976) (lf 918839886160166976))) (node (node (lf 12148121765) (lf 1026920777309962294) (lf 12148121765) (lf 12148121765)) (node (lf 14027399365) (lf 1130484879457419272) (lf 14027399365) (lf 14027399365)) (node (lf 16175194321) (lf 7453367386077380771848) (lf 16175194321) (lf 16175194321)) (node (lf 8412490000317058220056) (lf 7674737344151785357360) (lf 8412490000317058220056) (lf 8412490000317058220056)))) (node (node (node (lf 145140366901257) (lf 1035911485635477528) (lf 145140366901257) (lf 145140366901257)) (node (lf 4362477613) (lf 126450951569466) (lf 4362477613) (lf 4362477613)) (node (lf 8265082710607389065360) (lf 138000520839200) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293449) (lf 6125057704176870785044) (lf 3293449) (lf 3293449))) (node (node (lf 83417800140907063963435012) (lf 8855247897879028072492) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 8855446071655795523656) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 134703463465030) (lf 69825498701915) (lf 69825498701915)) (node (lf 954846692946640920) (lf 7674737329858134196246) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 17594132414484) (lf 1116998272784269364) (lf 17594132414484) (lf 17594132414484)) (node (lf 55531042086981) (lf 8855446081551400173658) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175128777) (lf 8781343808202534502408) (lf 16175128777) (lf 16175128777)) (node (lf 109960223506504) (lf 8781505953182282924068) (lf 109960223506504) (lf 109960223506504))) (node (node (lf 12282290339) (lf 1117002670965063734) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 1130511267736879112) (lf 120410282221763) (lf 120410282221763)) (node (lf 64877763379250) (lf 5682272791614206427148) (lf 64877763379250) (lf 64877763379250)) (node (lf 7379517368183718068248) (lf 936859785516154954) (lf 7379517368183718068248) (lf 7379517368183718068248))))) (node (node (node (node (lf 1335429) (lf 8412580072309605793816) (lf 1335429) (lf 1335429)) (node (lf 1450121) (lf 1117019163639726134) (lf 1450121) (lf 1450121)) (node (lf 112713566560397) (lf 1130534357749841932) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 7010501415318493364236) (lf 2007221) (lf 2007221))) (node (node (lf 112711552835717) (lf 8264961085922410414108) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 8486457142587358347328) (lf 12282388643) (lf 12282388643)) (node (lf 5704810516) (lf 1130534359360454692) (lf 5704810516) (lf 5704810516)) (node (lf 3326235) (lf 936849887495585812) (lf 3326235) (lf 3326235))) (node (node (lf 7822230220957885309074) (lf 7527172396562072010796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 69823350956087) (lf 8486457149184428113996) (lf 69823350956087) (lf 69823350956087)) (node (lf 140752589668560) (lf 1103496271203270726) (lf 140752589668560) (lf 140752589668560)) (node (lf 94567328596012) (lf 7674755346455666966554) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 1297071879269613592) (lf 8412697181293080428596) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 8412670172896167501956) (lf 1035951066711900256) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177901) (lf 7674593206973476683784) (lf 16175177901) (lf 16175177901)) (node (lf 136354475335776) (lf 7231979452087373643814) (lf 136354475335776) (lf 136354475335776)))) (node (node (node (lf 2483101701) (lf 8265060162915189489688) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 1008916274136809530) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 137998775877654) (lf 13893198023) (lf 13893198023)) (node (lf 2105589) (lf 7305793435686459179020) (lf 2105589) (lf 2105589))) (node (node (lf 927828394321723526) (lf 900805695837372444) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 34638307581975) (lf 1026926276613275712) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745097) (lf 1103512761730449446) (lf 1745097) (lf 1745097)) (node (lf 3211591) (lf 882787994900365334) (lf 3211591) (lf 3211591))) (node (node (lf 1253401) (lf 954857687458938924) (lf 1253401) (lf 1253401)) (node (lf 106115691389105) (lf 8412697198885266473044) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676963) (lf 7305541231908302716936) (lf 15906676963) (lf 15906676963)) (node (lf 136351656763446) (lf 108863999754272) (lf 136351656763446) (lf 136351656763446))) (node (node (lf 1351717) (lf 1035926877456089140) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1117024664284954724) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436235982) (lf 882806691161735176) (lf 131957436235982) (lf 131957436235982)) (node (lf 8264843990133075312664) (lf 7231979454286396899370) (lf 8264843990133075312664) (lf 8264843990133075312664)))) (node (node (node (lf 13221666949) (lf 8855419023669752184856) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 136353669611578) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858317001) (lf 1130500273828397082) (lf 114912858317001) (lf 114912858317001)) (node (lf 1157561459784024256) (lf 7010456383720266088468) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14161191059) (lf 8855446047466539712540) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 8265096218100487585864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1130511270421233712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342687) (lf 7674638250666331865110) (lf 3342687) (lf 3342687))) (node (node (lf 120407194837147) (lf 8043600170231632674868) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 1035944469642133588) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 7231799291609604079624) (lf 16040911047) (lf 16040911047)) (node (lf 918844284475113544) (lf 1071971067906097184) (lf 918844284475113544) (lf 918844284475113544))) (node (node (lf 15369412773) (lf 136351656132662) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 134699301470216) (lf 13490495625) (lf 13490495625)) (node (lf 16175177905) (lf 7674737322161552801800) (lf 16175177905) (lf 16175177905)) (node (lf 774702707247513624) (lf 936853188446388286) (lf 774702707247513624) (lf 774702707247513624)))) (node (node (node (lf 7379382255801213173892) (lf 136349643423768) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953460909) (lf 131948912394298) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609772716176) (lf 138001997414432) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3244301) (lf 6494001592850987663380) (lf 3244301) (lf 3244301))) (node (node (lf 117108257235091) (lf 7084369473998944649260) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622837) (lf 1026930673317609544) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 138002669437008) (lf 15101321435) (lf 15101321435)) (node (lf 1026904286984699928) (lf 765696601867157530) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 86321998758028) (lf 900818888634728500) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111478853827) (lf 1026940568922259546) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712081637) (lf 101164196823048) (lf 16712081637) (lf 16712081637)) (node (lf 1008918476045942860) (lf 7674737337554715590692) (lf 1008918476045942860) (lf 1008918476045942860))) (node (node (lf 12416508069) (lf 8043735279319965663286) (lf 12416508069) (lf 12416508069)) (node (lf 981897982156300426) (lf 1103496267042521096) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007251) (lf 6125012663782550487052) (lf 2007251) (lf 2007251)) (node (lf 1116992773347000344) (lf 7674728344649111994430) (lf 1116992773347000344) (lf 1116992773347000344))))) (node (node (node (node (lf 1335431) (lf 864774699795087384) (lf 1335431) (lf 1335431)) (node (lf 3020251171) (lf 100064014712886) (lf 3020251171) (lf 3020251171)) (node (lf 130306155323533) (lf 1103473178103300116) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040055) (lf 828755799320117260) (lf 2040055) (lf 2040055))) (node (node (lf 7527046280383705464964) (lf 981870486714007580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557179428) (lf 8265123235300205346880) (lf 3557179428) (lf 3557179428)) (node (lf 1098995421161226388) (lf 134702523793446) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277089) (lf 7674701299961603538964) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 900814490588217388) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 8265123241897275113548) (lf 8523341879) (lf 8523341879)) (node (lf 7181492323) (lf 1130534361642156102) (lf 7181492323) (lf 7181492323)) (node (lf 136350985674796) (lf 882796790993436704) (lf 136350985674796) (lf 136350985674796))) (node (node (lf 1335331) (lf 1117012566435643444) (lf 1335331) (lf 1335331)) (node (lf 179227241021511) (lf 1080987063388291168) (lf 179227241021511) (lf 179227241021511)) (node (lf 1080994217999302828) (lf 828755799051681800) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1080990363466727526) (lf 7674728331454972461094) (lf 1080990363466727526) (lf 1080990363466727526)))) (node (node (node (lf 4630618117) (lf 8043735262827291246616) (lf 4630618117) (lf 4630618117)) (node (lf 24741830492172) (lf 1080973869248479290) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040714439) (lf 1103478675795738646) (lf 16040714439) (lf 16040714439)) (node (lf 69826975227999) (lf 7674755338759085572108) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11879456905) (lf 8486457122796149047324) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 136352327614528) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040033) (lf 138001058709546) (lf 2040033) (lf 2040033)) (node (lf 3162443) (lf 1071939182068498454) (lf 3162443) (lf 3162443))) (node (node (lf 18143619751945) (lf 1117012565898772524) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624272048) (lf 1117012568583127124) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 6493920521460625080328) (lf 15906676933) (lf 15906676933)) (node (lf 109960491499578) (lf 130854232637472) (lf 109960491499578) (lf 109960491499578))) (node (node (lf 10773348923200854310916) (lf 1080962874132480052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512069) (lf 1117024664419172454) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 999900281473581064) (lf 1974385) (lf 1974385)) (node (lf 8855139800492854706200) (lf 8781541985277836836906) (lf 8855139800492854706200) (lf 8855139800492854706200)))) (node (node (node (lf 1237127) (lf 8486511163792654336024) (lf 1237127) (lf 1237127)) (node (lf 909361) (lf 1080983764853276730) (lf 909361) (lf 909361)) (node (lf 132505178579145) (lf 1130512368456482842) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227907) (lf 747678904554356756) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 136349911695388) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 1117009269242888264) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 1103496269726875696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 936849887629803542) (lf 3219847) (lf 3219847))) (node (node (lf 981871590655615114) (lf 981883680853540916) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161633475) (lf 1080980466318524500) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 8781325793804024987656) (lf 131407143526599) (lf 131407143526599)) (node (lf 981894679258415176) (lf 828759099465662500) (lf 981894679258415176) (lf 981894679258415176))) (node (node (lf 125905692565637) (lf 8486367065097252634678) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 8781587002582412951560) (lf 16174948529) (lf 16174948529)) (node (lf 8412526029114077249560) (lf 909834889216999492) (lf 8412526029114077249560) (lf 8412526029114077249560)))) (node (node (node (lf 1663115) (lf 8855211860285916020764) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 16644030522) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 138004682096672) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 7674593213570546450452) (lf 3195157) (lf 3195157))) (node (node (lf 86321931657349) (lf 819749698637578284) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622809) (lf 1035937872572366920) (lf 16711622809) (lf 16711622809)) (node (lf 14967070927) (lf 1130511271360757822) (lf 14967070927) (lf 14967070927)) (node (lf 83572212875288) (lf 891797393312579610) (lf 83572212875288) (lf 83572212875288))) (node (node (lf 10537304204) (lf 8265060178308352278580) (lf 10537304204) (lf 10537304204)) (node (lf 125907840344261) (lf 1035947768177016922) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712081609) (lf 909801896485847048) (lf 16712081609) (lf 16712081609)) (node (lf 1008922873824018516) (lf 828755801064947750) (lf 1008922873824018516) (lf 1008922873824018516))) (node (node (lf 11879637129) (lf 1117009268034928694) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 1103464381473275916) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 7231817308207136849932) (lf 2023635) (lf 2023635)) (node (lf 918817891968040984) (lf 8781541996272953114686) (lf 918817891968040984) (lf 918817891968040984)))))) (node (node (node (node (node (lf 548869) (lf 83569997725720) (lf 8191246189211708604484) (lf 548869)) (node (lf 11879620745) (lf 1117012566569861174) (lf 11879620745) (lf 11879620745)) (node (lf 43985633099788) (lf 1130496974353940492) (lf 43985633099788) (lf 43985633099788)) (node (lf 1859795) (lf 101164465258508) (lf 1859795) (lf 1859795))) (node (node (lf 1207006484530044932) (lf 8486313007608072929308) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1466419) (lf 1117002671636152384) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1103478676735262756) (lf 1728659) (lf 1728659)) (node (lf 3277079) (lf 7231916391796985692180) (lf 3277079) (lf 3277079))) (node (node (lf 117110136316053) (lf 94566456180780) (lf 117110136316053) (lf 117110136316053)) (node (lf 34088820228122) (lf 136352864485448) (lf 34088820228122) (lf 34088820228122)) (node (lf 6510329936) (lf 1130525565012131902) (lf 6510329936) (lf 6510329936)) (node (lf 981870490002604060) (lf 7305658335394219212826) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 14966579351) (lf 8265096207105371308084) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 136354072445018) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 6272640657369000624136) (lf 61030076604459) (lf 61030076604459)) (node (lf 136353670062164) (lf 855785095410728998) (lf 136353670062164) (lf 136353670062164)))) (node (node (node (lf 1335443) (lf 8412616101106624823320) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 981890277923356730) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062963875027697804) (lf 138001058529300) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2040055) (lf 891813890684928012) (lf 2040055) (lf 2040055))) (node (node (lf 1302673) (lf 8412580074508629049372) (lf 1302673) (lf 1302673)) (node (lf 99517816152213) (lf 8486511185782886891584) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023647) (lf 1130511269750145062) (lf 2023647) (lf 2023647)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863))) (node (node (lf 152835740327954) (lf 1117004869317263404) (lf 152835740327954) (lf 152835740327954)) (node (lf 105565935550622) (lf 8486529206778466173004) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (node (lf 136351522578484) (lf 101166881308704) (lf 136351522578484) (lf 136351522578484))) (node (node (lf 15235063971) (lf 8855446060660679245876) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1035953265735155812) (lf 15503777987) (lf 15503777987)) (node (lf 7584211047) (lf 7010555456314998652936) (lf 7584211047) (lf 7584211047)) (node (lf 16644137086) (lf 8191147095726255112234) (lf 16644137086) (lf 16644137086)))) (node (node (node (lf 10000343173) (lf 8855392002071987912728) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 112157300195386) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 1103496267982045206) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826371108926) (lf 7305586274501646270484) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1543675923) (lf 8412697168098940895260) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 8412634141893413404744) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101239497) (lf 1130517867088445482) (lf 15101239497) (lf 15101239497)) (node (lf 3211601) (lf 7231871356900223533078) (lf 3211601) (lf 3211601))) (node (node (lf 10268876937) (lf 1035922479409578028) (lf 10268876937) (lf 10268876937)) (node (lf 1597507) (lf 8855446078252865290324) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7674512142180183867400) (lf 61029808136231) (lf 61029808136231)) (node (lf 16644137018) (lf 936856480001851424) (lf 16644137018) (lf 16644137018))) (node (node (lf 99517413499043) (lf 136351522471988) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646791) (lf 136355549003888) (lf 1646791) (lf 1646791)) (node (lf 7583957040) (lf 8191210127429340741640) (lf 7583957040) (lf 7583957040)) (node (lf 7379472332187444281368) (lf 7231979457584931782704) (lf 7379472332187444281368) (lf 7379472332187444281368)))) (node (node (node (lf 1188989885655097348) (lf 1117018062114816024) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 909351) (lf 1080989262411497530) (lf 909351) (lf 909351)) (node (lf 132506252353737) (lf 137999849668640) (lf 132506252353737) (lf 132506252353737)) (node (lf 3211529) (lf 882786895388737556) (lf 3211529) (lf 3211529))) (node (node (lf 46730922074117) (lf 8264952087519248678956) (lf 46730922074117) (lf 46730922074117)) (node (lf 136902151184567) (lf 981894678385999944) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126020317460381850) (lf 134702926594110) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 83572212318232) (lf 7305793441184017317910) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 18143888236557) (lf 8486367063997741006900) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 136353669955668) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023753) (lf 7231817306008113594376) (lf 15504023753) (lf 15504023753)) (node (lf 109960223342664) (lf 936849888569327652) (lf 109960223342664) (lf 109960223342664))) (node (node (lf 56628540137507) (lf 8486403093894271664182) (lf 56628540137507) (lf 56628540137507)) (node (lf 1486246157188948034) (lf 138001058430984) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 811091) (lf 828743704692031500) (lf 811091) (lf 811091)) (node (lf 810731504266543128) (lf 936857586492899398) (lf 810731504266543128) (lf 810731504266543128))))) (node (node (node (node (lf 1106053) (lf 7379562404179991855128) (lf 1106053) (lf 1106053)) (node (lf 1351817) (lf 8855464076158700388406) (lf 1351817) (lf 1351817)) (node (lf 130306155323595) (lf 1130507969470382092) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040053) (lf 936825693675978764) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 810733703289798684) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 1117004870659440704) (lf 12282405043) (lf 12282405043)) (node (lf 5704925252) (lf 1130507971080994852) (lf 5704925252) (lf 5704925252)) (node (lf 3195163) (lf 855785094202769428) (lf 3195163) (lf 3195163))) (node (node (lf 117110136283269) (lf 8855301941074556616748) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592315) (lf 136352864649288) (lf 4362592315) (lf 4362592315)) (node (lf 15101321425) (lf 1103503967650562116) (lf 15101321425) (lf 15101321425)) (node (lf 136349911932956) (lf 882806692369694746) (lf 136349911932956) (lf 136349911932956))) (node (node (lf 53328528777241) (lf 8855392017465150701620) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 1026943867457142880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 58830449360938) (lf 7231871349203642138632) (lf 58830449360938) (lf 58830449360938)) (node (lf 136354072715354) (lf 936849888703545382) (lf 136354072715354) (lf 136354072715354)))) (node (node (node (lf 1089541) (lf 1117002668951797784) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 136352327270458) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1103496267847827476) (lf 14027448519) (lf 14027448519)) (node (lf 2056411) (lf 1071957875780075532) (lf 2056411) (lf 2056411))) (node (node (lf 1302663) (lf 864776898818342940) (lf 1302663) (lf 1302663)) (node (lf 1098977826827436180) (lf 1026926275271098432) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023575) (lf 1103496269055787046) (lf 2023575) (lf 2023575)) (node (lf 3195205) (lf 6493947550754970746902) (lf 3195205) (lf 3195205))) (node (node (lf 12282159251) (lf 8486457131592242069548) (lf 12282159251) (lf 12282159251)) (node (lf 4362584112) (lf 1117024662674341964) (lf 4362584112) (lf 4362584112)) (node (lf 6778798116) (lf 6493884492663606050824) (lf 6778798116) (lf 6778798116)) (node (lf 981884783653765174) (lf 936845484885409824) (lf 981884783653765174) (lf 981884783653765174))) (node (node (lf 12013887651) (lf 8855464075059188760628) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1080989262411546724) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735147) (lf 8191147077034557440008) (lf 8523735147) (lf 8523735147)) (node (lf 7379400274593406222360) (lf 909828291207708714) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 11074117765) (lf 8412697165899917639704) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 1008922871206674490) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1513271052884082760) (lf 1130493676758532122) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 17248952545) (lf 6125012668180596998164) (lf 17248952545) (lf 17248952545))) (node (node (lf 10134659219) (lf 1117012564825030684) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1117004871196311624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101141145) (lf 138001058758704) (lf 15101141145) (lf 15101141145)) (node (lf 3162463) (lf 7674611229068567592982) (lf 3162463) (lf 3162463))) (node (node (lf 50031738724379) (lf 94566456573996) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 8855464092651374805076) (lf 13356277955) (lf 13356277955)) (node (lf 15504007367) (lf 6124994647185017716744) (lf 15504007367) (lf 15504007367)) (node (lf 136352327852096) (lf 936859778536783904) (lf 136352327852096) (lf 136352327852096))) (node (node (lf 11611185285) (lf 1035927976698921014) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 1103464381204840456) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194289) (lf 7674728314962298044424) (lf 16175194289) (lf 16175194289)) (node (lf 8486276976612030644248) (lf 882809992917844030) (lf 8486276976612030644248) (lf 8486276976612030644248)))) (node (node (node (lf 9731907717) (lf 1080947480969691160) (lf 9731907717) (lf 9731907717)) (node (lf 7583834161) (lf 1080990361923141690) (lf 7583834161) (lf 7583834161)) (node (lf 8855378520966094717072) (lf 16443179040) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217))) (node (node (lf 83418980732527781374738436) (lf 1116991675177533484) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288703129) (lf 1117015866312753224) (lf 106115288703129) (lf 106115288703129)) (node (lf 192420978090074) (lf 138001998348358) (lf 192420978090074) (lf 192420978090074)) (node (lf 981868290979348504) (lf 8191246163922941165590) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 15944663597068) (lf 7527172400960118521908) (lf 15944663597068) (lf 15944663597068)) (node (lf 55531042021381) (lf 1117015867520712794) (lf 55531042021381) (lf 55531042021381)) (node (lf 1974503) (lf 738665108095631368) (lf 1974503) (lf 1974503)) (node (lf 954875280248963148) (lf 7305793448880598712356) (lf 954875280248963148) (lf 954875280248963148))) (node (node (lf 15503646887) (lf 900819989488533558) (lf 15503646887) (lf 15503646887)) (node (lf 120410416439491) (lf 1103490769484300296) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023669) (lf 828744804203675660) (lf 2023669) (lf 2023669)) (node (lf 7527091320773662916632) (lf 999913478834339920) (lf 7527091320773662916632) (lf 7527091320773662916632))))) (node (node (node (node (lf 1597573) (lf 8486367048604578218008) (lf 1597573) (lf 1597573)) (node (lf 1515657) (lf 1035927978309894198) (lf 1515657) (lf 1515657)) (node (lf 130305886871693) (lf 1130485979774369812) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800679) (lf 7305649320498383061004) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552966797) (lf 1116992773615435804) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 8855392024062220468288) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 1130496976098770982) (lf 14295916741) (lf 14295916741)) (node (lf 3178785) (lf 999900282278887444) (lf 3178785) (lf 3178785))) (node (node (lf 7822230218758660702340) (lf 7822320301741961707564) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523358271) (lf 954875278302806092) (lf 8523358271) (lf 8523358271)) (node (lf 1859683) (lf 1130517868967493702) (lf 1859683) (lf 1859683)) (node (lf 981879286095626284) (lf 936838887815544864) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 1297089471455658008) (lf 8486484157588052852788) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1630279) (lf 8855473106447699329120) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 8191102041038283653128) (lf 15906676941) (lf 15906676941)) (node (lf 1080989263955099748) (lf 7674701309857208188966) (lf 1080989263955099748) (lf 1080989263955099748)))) (node (node (node (lf 4630585349) (lf 8412634115505134338072) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 1026930672914726970) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1103473178237517846) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 7674728317161321299980) (lf 2105581) (lf 2105581))) (node (node (lf 9731940489) (lf 1117004868243521564) (lf 9731940489) (lf 9731940489)) (node (lf 531458844581576742) (lf 8855473088855513284672) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 2040021) (lf 1130534359494672422) (lf 2040021) (lf 2040021)) (node (lf 3227975) (lf 891795194289324054) (lf 3227975) (lf 3227975))) (node (node (lf 18143619768341) (lf 8265123224305089069100) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197744825) (lf 8486484175180238897236) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789637) (lf 5682263782215928414216) (lf 15369789637) (lf 15369789637)) (node (lf 136351656796214) (lf 111063023042592) (lf 136351656796214) (lf 136351656796214))) (node (node (lf 29140078338083) (lf 8855473082258443518004) (lf 29140078338083) (lf 29140078338083)) (node (lf 43985364631620) (lf 1080989263351119972) (lf 43985364631620) (lf 43985364631620)) (node (lf 16108085454) (lf 891813890416492552) (lf 16108085454) (lf 16108085454)) (node (lf 8412417942723020161048) (lf 7674701312056231444522) (lf 8412417942723020161048) (lf 8412417942723020161048)))) (node (node (node (lf 13221798021) (lf 1117012564556595224) (lf 13221798021) (lf 13221798021)) (node (lf 401451) (lf 116556688949306) (lf 401451) (lf 401451)) (node (lf 123709085573325) (lf 138001058578458) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 7231817312605183361044) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 1117015863359963164) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8412670170690432434248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51683154083914) (lf 1103490772168654896) (lf 51683154083914) (lf 51683154083914)) (node (lf 3285391) (lf 855785094336987158) (lf 3285391) (lf 3285391))) (node (node (lf 120407060603027) (lf 819754095341912116) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 8855473099850629562452) (lf 13624729795) (lf 13624729795)) (node (lf 16040911015) (lf 7305586267904576503816) (lf 16040911015) (lf 16040911015)) (node (lf 954873081225707592) (lf 828753601907441700) (lf 954873081225707592) (lf 954873081225707592))) (node (node (lf 15369281669) (lf 7379562420672666271798) (lf 15369281669) (lf 15369281669)) (node (lf 1712329) (lf 137997836353544) (lf 1712329) (lf 1712329)) (node (lf 132507057660081) (lf 8191246156226359771144) (lf 132507057660081) (lf 132507057660081)) (node (lf 7379508360984463310872) (lf 999903583229689918) (lf 7379508360984463310872) (lf 7379508360984463310872)))) (node (node (node (lf 1155211) (lf 7822194192156302082076) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 16643866682) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 134704133701664) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 828753600833699860) (lf 3260685) (lf 3260685))) (node (node (lf 99516339626131) (lf 7379517379178834346028) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 8855464086054305038408) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195727) (lf 138003608961118) (lf 123710025195727) (lf 123710025195727)) (node (lf 1080947482513244184) (lf 101165404782618) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 10537353364) (lf 8855337974269622157364) (lf 10537353364) (lf 10537353364)) (node (lf 117111747289283) (lf 8855464095949909688410) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974501) (lf 855758700152094728) (lf 1974501) (lf 1974501)) (node (lf 1026932874287022156) (lf 8191246171619522560036) (lf 1026932874287022156) (lf 1026932874287022156))) (node (node (lf 11208532105) (lf 8265096208204882935862) (lf 11208532105) (lf 11208532105)) (node (lf 981896882577490058) (lf 1130517864806744072) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007219) (lf 6272586616372495335436) (lf 2007219) (lf 2007219)) (node (lf 819738703521300504) (lf 8781532989073698357310) (lf 819738703521300504) (lf 819738703521300504))))) (node (node (node (node (lf 1597575) (lf 7527172385566955733016) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 1117024661197946934) (lf 3959791659) (lf 3959791659)) (node (lf 130305886822541) (lf 1130494775867523092) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 828759097855049740) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046286980976582794) (lf 136349911302172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557179412) (lf 8486484164185122619456) (lf 3557179412) (lf 3557179412)) (node (lf 1827027) (lf 138001058676774) (lf 1827027) (lf 1827027)) (node (lf 3326241) (lf 7305793440084505690132) (lf 3326241) (lf 3326241))) (node (node (lf 1252030384833749010) (lf 8855337969871575646252) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 106115691372703) (lf 8412697194487219961932) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 1130517869235929162) (lf 15504023779) (lf 15504023779)) (node (lf 136350985707564) (lf 891803990382395424) (lf 136350985707564) (lf 136350985707564))) (node (node (lf 2617548835) (lf 981883683269722164) (lf 2617548835) (lf 2617548835)) (node (lf 179227241013314) (lf 136354475098208) (lf 179227241013314) (lf 179227241013314)) (node (lf 1957999) (lf 7231889363602151653384) (lf 1957999) (lf 1957999)) (node (lf 136354877988966) (lf 7674737338654227218470) (lf 136354877988966) (lf 136354877988966)))) (node (node (node (lf 2483200005) (lf 8265096191712208519192) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 136352864206906) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 5682272796012252938260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940553) (lf 8855392004271011168284) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 105561572851776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843353) (lf 1130507971483648042) (lf 1843353) (lf 1843353)) (node (lf 3195211) (lf 7305649325995941199894) (lf 3195211) (lf 3195211))) (node (node (lf 101715094462613) (lf 8412724198492798189612) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231119024) (lf 981901275455766612) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 828743704423596040) (lf 15369543845) (lf 15369543845)) (node (lf 119856096297018) (lf 882809985133166624) (lf 119856096297018) (lf 119856096297018))) (node (node (lf 10773348927598900822020) (lf 136351522308148) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 110514274869385) (lf 136354877915238) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856716849) (lf 1071957875511640072) (lf 62129856716849) (lf 62129856716849)) (node (lf 1116978479695626264) (lf 855785096081817648) (lf 1116978479695626264) (lf 1116978479695626264)))) (node (node (node (lf 1368199) (lf 8855446045267516456984) (lf 1368199) (lf 1368199)) (node (lf 352295) (lf 136354072313914) (lf 352295) (lf 352295)) (node (lf 114912724066449) (lf 1130514567479771162) (lf 114912724066449) (lf 114912724066449)) (node (lf 3252619) (lf 765693303332274196) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 1117024659453116444) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 954873080621727816) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 1130517867491098672) (lf 122610245001371) (lf 122610245001371)) (node (lf 702645114081869848) (lf 999900282413105174) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 981870491076804746) (lf 136351521914932) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235375299) (lf 136353669791828) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 693629111553441800) (lf 131407143297191) (lf 131407143297191)) (node (lf 1008916276754251848) (lf 7010555471708161441828) (lf 1008916276754251848) (lf 1008916276754251848))) (node (node (lf 125906229436549) (lf 864791191127326774) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 1130496974085505032) (lf 58829979623499) (lf 58829979623499)) (node (lf 141303419117745) (lf 8781650052977196253192) (lf 141303419117745) (lf 141303419117745)) (node (lf 8486313005409049673752) (lf 936856486981271620) (lf 8486313005409049673752) (lf 8486313005409049673752)))) (node (node (node (lf 1155085) (lf 1116987276057215004) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 7822320312737077985344) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 1103473179177041956) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 8781397857995132813332) (lf 3227925) (lf 3227925))) (node (node (lf 99516339658901) (lf 864785690750566444) (lf 99516339658901) (lf 99516339658901)) (node (lf 9150449853405433594008) (lf 8855473093253559795784) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14967070879) (lf 1130512370872401982) (lf 14967070879) (lf 14967070879)) (node (lf 774704907143184412) (lf 909811792090497050) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 10671579287) (lf 918833287144243252) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 8855473103149164445786) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040049) (lf 936823494652723208) (lf 2040049) (lf 2040049)) (node (lf 1008922874092453972) (lf 7453250308979743342630) (lf 1008922874092453972) (lf 1008922874092453972))) (node (node (lf 1450151) (lf 954863185017077814) (lf 1450151) (lf 1450151)) (node (lf 44535388921869) (lf 1103472078054785036) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 7305604284502109274124) (lf 2023603) (lf 2023603)) (node (lf 954846689523875864) (lf 8781560010671462629438) (lf 954846689523875864) (lf 954846689523875864)))))) (node (node (node (node (node (lf 286739) (lf 1080947480969297944) (lf 8191291225207982391364) (lf 286739)) (node (lf 1450149) (lf 8412724203990356328502) (lf 1450149) (lf 1450149)) (node (lf 42336164282380) (lf 1103478675124649996) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859763) (lf 855760899175350284) (lf 1859763) (lf 1859763))) (node (node (lf 1207006484530167821) (lf 810733701947621404) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3691421747) (lf 900825487046672448) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1130500274499485732) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 7305703368091958116372) (lf 3293463) (lf 3293463))) (node (node (lf 99516339626117) (lf 7379562415175108132908) (lf 99516339626117) (lf 99516339626117)) (node (lf 32438948806682) (lf 109959619362888) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510329888) (lf 1130534361105285182) (lf 6510329888) (lf 6510329888)) (node (lf 1008892087766876188) (lf 6494019610548032061466) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 14966841503) (lf 8412670159695316156468) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1117024663613866074) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320979018) (lf 6494001586253917896712) (lf 60480320979018) (lf 60480320979018)) (node (lf 1008926172627337306) (lf 882806693175001126) (lf 1008926172627337306) (lf 1008926172627337306)))) (node (node (node (lf 1597587) (lf 8486403077401597247512) (lf 1597587) (lf 1597587)) (node (lf 11544125578) (lf 1026926274868150330) (lf 11544125578) (lf 11544125578)) (node (lf 1062962225558880396) (lf 1130507970007253012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105593) (lf 909828289194442764) (lf 2105593) (lf 2105593))) (node (node (lf 1695889) (lf 8486367050803601473564) (lf 1695889) (lf 1695889)) (node (lf 101716973625493) (lf 8855446067257749012544) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826967) (lf 1103490771497566246) (lf 1826967) (lf 1826967)) (node (lf 3244337) (lf 8191291198819703324692) (lf 3244337) (lf 3244337))) (node (node (lf 100615985504407) (lf 8043735273822407524396) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819284126) (lf 1117018065604477004) (lf 12819284126) (lf 12819284126)) (node (lf 1035953273856082082) (lf 5682227753418909384712) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 864791193341919286) (lf 855780690384781344) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 11476983971) (lf 1117015864970575924) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 8855473108646722584676) (lf 15503843527) (lf 15503843527)) (node (lf 8523751535) (lf 7231916385199915925512) (lf 8523751535) (lf 8523751535)) (node (lf 6715317487938654404632) (lf 855785095679164458) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 11074084997) (lf 1117009266021662744) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1080976068271767610) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 1103512760656707606) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018097) (lf 7674521155976508391444) (lf 17249018097) (lf 17249018097))) (node (node (lf 1812111379) (lf 8486484144393913319452) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 8486421118188385828936) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950549) (lf 1130525563669954602) (lf 16711950549) (lf 16711950549)) (node (lf 3244369) (lf 7305658333195195957270) (lf 3244369) (lf 3244369))) (node (node (lf 12416393365) (lf 1117019162968637484) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 1117015867118059604) (lf 4765294659) (lf 4765294659)) (node (lf 531485236082262086) (lf 8191020976244990836744) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 9329164346) (lf 999906875724562464) (lf 9329164346) (lf 9329164346))) (node (node (lf 125905692565667) (lf 900819985864540214) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 1130480481410842632) (lf 13490512009) (lf 13490512009)) (node (lf 16175194349) (lf 8781505937789120135176) (lf 16175194349) (lf 16175194349)) (node (lf 8043555118842196099096) (lf 7674701315354766327856) (lf 8043555118842196099096) (lf 8043555118842196099096)))) (node (node (node (lf 145140366778372) (lf 1026904286380720152) (lf 145140366778372) (lf 145140366778372)) (node (lf 909375) (lf 136354743484474) (lf 909375) (lf 909375)) (node (lf 132506252353681) (lf 138000118136864) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227913) (lf 891794094777696276) (lf 3227913) (lf 3227913))) (node (node (lf 46732801155093) (lf 8486313016404165951532) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 8412724213885960978504) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 138001461477438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 900803497418096664) (lf 7674728322658879438870) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 15944730714125) (lf 864790091615698996) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 8412724223781565628506) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 7305604282303086018568) (lf 1892581) (lf 1892581)) (node (lf 1080973870792310856) (lf 1071957877390688292) (lf 1080973870792310856) (lf 1080973870792310856))) (node (node (lf 6912663591) (lf 900819988146356278) (lf 6912663591) (lf 6912663591)) (node (lf 113813212455107) (lf 1130507969201946632) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 7010429357724455305228) (lf 811059) (lf 811059)) (node (lf 819738698957897752) (lf 999907981276201030) (lf 819738698957897752) (lf 819738698957897752))))) (node (node (node (node (lf 1138821) (lf 7822284261949826400280) (lf 1138821) (lf 1138821)) (node (lf 12416589961) (lf 1117018064128081974) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082829) (lf 1103490769752735756) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 1071933684510359564) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 819740897981153308) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170915) (lf 918839885556187200) (lf 12148170915) (lf 12148170915)) (node (lf 5704925204) (lf 1103496268921569316) (lf 5704925204) (lf 5704925204)) (node (lf 3244315) (lf 882806691967041556) (lf 3244315) (lf 3244315))) (node (node (lf 6641530511650192507012) (lf 1116998272247398444) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 69823350956091) (lf 8043735291414593568844) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248821471) (lf 1103512763743715396) (lf 17248821471) (lf 17248821471)) (node (lf 136349911965724) (lf 891813891624452122) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 53330676293661) (lf 1117009267900710964) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 1117018066946654304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177957) (lf 7305658325498614562824) (lf 16175177957) (lf 16175177957)) (node (lf 1026943869403299936) (lf 999900283486847014) (lf 1026943869403299936) (lf 1026943869403299936)))) (node (node (node (lf 872488965) (lf 900803496814116888) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 918844280247222330) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1103512760522489876) (lf 14966989007) (lf 14966989007)) (node (lf 2105595) (lf 7674701295563557027852) (lf 2105595) (lf 2105595))) (node (node (lf 1695879) (lf 8265042150715703230492) (lf 1695879) (lf 1695879)) (node (lf 1098979476296204436) (lf 8855464081656258527296) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108007568218308758) (lf 1130517866820010022) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3342661) (lf 747680004065984534) (lf 3342661) (lf 3342661))) (node (node (lf 12282224791) (lf 8855392013067104190508) (lf 12282224791) (lf 12282224791)) (node (lf 4362584096) (lf 1080976069211586636) (lf 4362584096) (lf 4362584096)) (node (lf 55531914428452) (lf 828739306377019400) (lf 55531914428452) (lf 55531914428452)) (node (lf 1008906381418037302) (lf 104465953177632) (lf 1008906381418037302) (lf 1008906381418037302))) (node (node (lf 15235113123) (lf 1117018063993864244) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 136354743533668) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735143) (lf 8781442887394336833544) (lf 8523735143) (lf 8523735143)) (node (lf 7822122132363240767512) (lf 936849888971980842) (lf 7822122132363240767512) (lf 7822122132363240767512)))) (node (node (node (lf 13221601413) (lf 8486484142194890063896) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 1026937269984591930) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1513271053890756684) (lf 1130494776270176282) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 17248952513) (lf 6272586620770541846548) (lf 17248952513) (lf 17248952513))) (node (node (lf 10403094675) (lf 8412724189696705167388) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 918844283602698312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867118911640) (lf 1130507971886301232) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3244383) (lf 7231916392896497319958) (lf 3244383) (lf 3244383))) (node (node (lf 1270046982634954770) (lf 1117024660526858284) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 13624713411) (lf 1117018066141347924) (lf 13624713411) (lf 13624713411)) (node (lf 15504007335) (lf 6493929528659879837704) (lf 15504007335) (lf 15504007335)) (node (lf 105562445430848) (lf 1071967769371164704) (lf 105562445430848) (lf 105562445430848))) (node (node (lf 15369347237) (lf 100062672142390) (lf 15369347237) (lf 15369347237)) (node (lf 1646789) (lf 1130485978969063432) (lf 1646789) (lf 1646789)) (node (lf 132507191877809) (lf 8191237149027105013768) (lf 132507191877809) (lf 132507191877809)) (node (lf 8855211858086892765208) (lf 891817192172601406) (lf 8855211858086892765208) (lf 8855211858086892765208)))) (node (node (node (lf 13490004101) (lf 136349643259928) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446957) (lf 136354877718586) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966672) (lf 16845832224) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178765) (lf 7305649324896429572116) (lf 3178765) (lf 3178765))) (node (node (lf 86321931657363) (lf 810742499382820908) (lf 86321931657363) (lf 86321931657363)) (node (lf 136902151184565) (lf 1008916276150272072) (lf 136902151184565) (lf 136902151184565)) (node (lf 1576329145255452762) (lf 138002266783818) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 1008889888475185176) (lf 8191291199919214952470) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 17594132365324) (lf 8412616116499787612212) (lf 17594132365324) (lf 17594132365324)) (node (lf 97926090784102505085681668) (lf 1008926171754922074) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040039) (lf 747672307484590088) (lf 2040039) (lf 2040039)) (node (lf 954875280517398604) (lf 7674728330355460833316) (lf 954875280517398604) (lf 954875280517398604))) (node (node (lf 1035927981061849222) (lf 7822338321638029361206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 1130512367248523272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 7231799293808627335180) (lf 2056437) (lf 2056437)) (node (lf 7822239225953552613400) (lf 1071971072872398928) (lf 7822239225953552613400) (lf 7822239225953552613400))))) (node (node (node (node (lf 1138823) (lf 8855301930079440338968) (lf 1138823) (lf 1138823)) (node (lf 828759099600830600) (lf 1080963973644107830) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323589) (lf 1130488178797658132) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800631) (lf 828753600296828940) (lf 8523800631) (lf 8523800631))) (node (node (lf 6346382602072256233604) (lf 819740902544556060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 819754100241744018) (lf 1117009268706017344) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14295916693) (lf 1103478676869480486) (lf 14295916693) (lf 14295916693)) (node (lf 3211553) (lf 1071957876316946452) (lf 3211553) (lf 3211553))) (node (node (lf 7822230220957683957892) (lf 8265042159511796252716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341815) (lf 8855392030659290234956) (lf 4228341815) (lf 4228341815)) (node (lf 6913040483) (lf 1103503967784779846) (lf 6913040483) (lf 6913040483)) (node (lf 1008900883859898412) (lf 101166210138144) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 1297089473536073756) (lf 981883681927544884) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 179225227747394) (lf 1117019166458298464) (lf 179225227747394) (lf 179225227747394)) (node (lf 15906676909) (lf 8781397851398063046664) (lf 15906676909) (lf 15906676909)) (node (lf 136354743771236) (lf 8781505954281794551846) (lf 136354743771236) (lf 136354743771236)))) (node (node (node (lf 1409392645) (lf 8855355973274968883224) (lf 1409392645) (lf 1409392645)) (node (lf 26391299309604) (lf 1035937872303685690) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040714443) (lf 1130494776001740822) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 8191237151226128269324) (lf 2007277) (lf 2007277))) (node (node (lf 11879456909) (lf 8043735265026314502172) (lf 11879456909) (lf 11879456909)) (node (lf 4353710854812276670486) (lf 1117019164310814784) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 1745049) (lf 1103478677137915946) (lf 1745049) (lf 1745049)) (node (lf 3260743) (lf 909809593067241494) (lf 3260743) (lf 3260743))) (node (node (lf 13745439023113) (lf 8486484153190006341676) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197744817) (lf 981901274113589332) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789605) (lf 666607513789169672) (lf 15369789605) (lf 15369789605)) (node (lf 100064887291958) (lf 114361557975072) (lf 100064887291958) (lf 100064887291958))) (node (node (lf 55528894341157) (lf 1117019163505508404) (lf 55528894341157) (lf 55528894341157)) (node (lf 43985364615176) (lf 136354743697508) (lf 43985364615176) (lf 43985364615176)) (node (lf 131957436235982) (lf 909828288926007304) (lf 131957436235982) (lf 131957436235982)) (node (lf 8486204919017992585240) (lf 8781505956480817807402) (lf 8486204919017992585240) (lf 8486204919017992585240)))) (node (node (node (lf 7231862348606289805445) (lf 981868290106933272) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 401447) (lf 1026940568519524410) (lf 401447) (lf 401447)) (node (lf 132505178595533) (lf 1130507970409906202) (lf 132505178595533) (lf 132505178595533)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 1117018062383251484) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8486457146985404858440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51683154083866) (lf 1130512369932877872) (lf 51683154083866) (lf 51683154083866)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619))) (node (node (lf 711654513434574986) (lf 1116992775226048564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161600707) (lf 1117019165652992084) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 7674521149379438624776) (lf 16577781959) (lf 16577781959)) (node (lf 954873081494143048) (lf 7305658340891777351716) (lf 954873081494143048) (lf 954873081494143048))) (node (node (lf 99517413499013) (lf 7822284278442500816950) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399305) (lf 1130493675550572552) (lf 14027399305) (lf 14027399305)) (node (lf 17248952529) (lf 8781541966586139164680) (lf 17248952529) (lf 17248952529)) (node (lf 7822230218754297856024) (lf 1071961177267748926) (lf 7822230218754297856024) (lf 7822230218754297856024)))) (node (node (node (lf 1269899) (lf 8412490002516081475612) (lf 1269899) (lf 1269899)) (node (lf 16174686381) (lf 8456585274) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 138002668584992) (lf 6107603027) (lf 6107603027)) (node (lf 3326221) (lf 7231871355800711905300) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670547) (lf 819749697295401004) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 1117018065336041544) (lf 16711688377) (lf 16711688377)) (node (lf 15101321423) (lf 134706147819630) (lf 15101321423) (lf 15101321423)) (node (lf 136349643497496) (lf 855768595756744730) (lf 136349643497496) (lf 136349643497496))) (node (node (lf 10537353356) (lf 1117002670830846004) (lf 10537353356) (lf 10537353356)) (node (lf 125907840311491) (lf 1117018066544001114) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040037) (lf 882780298318970888) (lf 2040037) (lf 2040037)) (node (lf 136353133158476) (lf 8191291207615796346916) (lf 136353133158476) (lf 136353133158476))) (node (node (lf 1368229) (lf 8486457137089800208438) (lf 1368229) (lf 1368229)) (node (lf 981897982089117834) (lf 1130525561388253192) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 828747003226963980) (lf 2056439) (lf 2056439)) (node (lf 864774695634288664) (lf 7674737351848366751806) (lf 864774695634288664) (lf 864774695634288664))))) (node (node (node (node (lf 1204363) (lf 7822320290746845429784) (lf 1204363) (lf 1204363)) (node (lf 7181017131) (lf 136351656689718) (lf 7181017131) (lf 7181017131)) (node (lf 1062963875027697860) (lf 1130496974890811412) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023655) (lf 7010555458514021908492) (lf 2023655) (lf 2023655))) (node (node (lf 7527046286980775231620) (lf 85770363158556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 29140413874196) (lf 8855419045659984740416) (lf 29140413874196) (lf 29140413874196)) (node (lf 1728711) (lf 1103486373450989606) (lf 1728711) (lf 1728711)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173))) (node (node (lf 152833727062034) (lf 1117002670293975084) (lf 152833727062034) (lf 152833727062034)) (node (lf 105565935550622) (lf 1117012568046256204) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 1130534361910591562) (lf 15369789635) (lf 15369789635)) (node (lf 900818890580885556) (lf 936839987327189024) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 2885984291) (lf 8412724202890844700724) (lf 2885984291) (lf 2885984291)) (node (lf 13490512067) (lf 1117024664016519264) (lf 13490512067) (lf 13490512067)) (node (lf 62129856929895) (lf 7305676339897124077576) (lf 62129856929895) (lf 62129856929895)) (node (lf 16644137066) (lf 828759099868315690) (lf 16644137066) (lf 16644137066)))) (node (node (node (lf 4630683653) (lf 8412670144302153367576) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 109959619084346) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 134702523662358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826908110942) (lf 6124994653782087483412) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 14027202705) (lf 1117009266290098204) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 1117024661869035584) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040009) (lf 1130512369530224682) (lf 2040009) (lf 2040009)) (node (lf 3244363) (lf 7674584207470803320854) (lf 3244363) (lf 3244363))) (node (node (lf 10268893333) (lf 1117015864433705004) (lf 10268893333) (lf 10268893333)) (node (lf 140750441922744) (lf 8412724220483030745172) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074083391570215076) (lf 7010429355525432049672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 123154631229498) (lf 936853181466918944) (lf 123154631229498) (lf 123154631229498))) (node (node (lf 11611185315) (lf 98964503085108) (lf 11611185315) (lf 11611185315)) (node (lf 14027399367) (lf 136355548889194) (lf 14027399367) (lf 14027399367)) (node (lf 7584202832) (lf 7231979435594699227144) (lf 7584202832) (lf 7584202832)) (node (lf 702645113209454616) (lf 882806693846089776) (lf 702645113209454616) (lf 702645113209454616)))) (node (node (node (lf 1630343) (lf 1117015863091527704) (lf 1630343) (lf 1630343)) (node (lf 516139) (lf 1026943867054456890) (lf 516139) (lf 516139)) (node (lf 132506252353741) (lf 1130517866014703642) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260675) (lf 792714901499150356) (lf 3260675) (lf 3260675))) (node (node (lf 46730922074131) (lf 136349911859228) (lf 46730922074131) (lf 46730922074131)) (node (lf 136901614297269) (lf 8412697192288196706376) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967331868874) (lf 1130525564072607792) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 774702707851493400) (lf 1071957876451164182) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 981871590588432522) (lf 7379562419573154644020) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8338874188302428700867) (lf 116556689129556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 6125012661583527231496) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1008916277022687304) (lf 855785095276511268) (lf 1008916277022687304) (lf 1008916277022687304))) (node (node (lf 8412526040113556504708) (lf 1116998272918487094) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486237360156401730) (lf 1103478674856214536) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 9445818464107209818288) (lf 6124985642184786214924) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 810731502924365848) (lf 999906881764573252) (lf 810731502924365848) (lf 810731502924365848)))) (node (node (node (lf 42334217805837) (lf 774704906270769180) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817457) (lf 8412616123096857378880) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 7305676346494193844244) (lf 3162391) (lf 3162391))) (node (node (lf 117108525703317) (lf 900814488306401324) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638576050203) (lf 1117019164847685704) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 1130514569895690302) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 819740903416971292) (lf 936833390257373210) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 12819095707) (lf 8855355988668131672116) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 1117019166055645274) (lf 117111478853765) (lf 117111478853765)) (node (lf 1974473) (lf 1071931485487104008) (lf 1974473) (lf 1974473)) (node (lf 1026937272333533268) (lf 828759099599880230) (lf 1026937272333533268) (lf 1026937272333533268))) (node (node (lf 1515687) (lf 8412697182392592056374) (lf 1515687) (lf 1515687)) (node (lf 42336231399437) (lf 1103473177566429196) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 7674539165976971395084) (lf 2056419) (lf 2056419)) (node (lf 981868287690752024) (lf 8191291221909447508030) (lf 981868287690752024) (lf 981868287690752024)))))))
set_option maxRecDepth 524288 in
private def p33255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201462b88f704e6277410891149437084416748f7900a315c3a086030bee25341878319121623dc170911493bb277418583191579277650d830f13b9201610890770e82180c2fb82d1100a09cc4a68a6b11ed201630185f705a21d0440289dd157a29ae18c8ce6900b180c2fb82d10e82339c187830b14351d0630185f714ee24041398a2b0e82444c83b821105a2443a3a0c32302fe20122f7c6030bee17bc53b8741220630c483b895502fe434c19182d304fe07b45398a6b0b6243ea618d1030e8217bc402cc551896432410790eb18622012881c7410bde440c88949cf8626273a881ca770c0617dc83b821105a2273c888910b14551d062f78a770c0617dc881874120ee445c88c8ccf2236441c515511b8c5e0d0288cd11704d628ac17b8a74a20f0c4c88389cea22f41dc53b86030bee18bc19e82d11456443e4e7910b8626339a3a0cc550e82314a884c45f0bbd1d062f78741045a089c628822f04163132882c5bb0b61440e1169083210a314462a90c921d6440c4028c4b186330c409c8bd0a1fb060c169508582fe42148698ccca08301dc113495582fe0c9a2f7c6030bee4414184910b060e0a2c144911720ee442418785ef12aa07cc87e82d713b9255683b86030bee18bc88745ef8c0617dc2f790fd20820b444aa45ef8bde180c4b389dd05b60aa288bc22d2106314288ac1fd059d442e88591150416315288acc4d045e314c889c21118a9442e184910b06320c2c55e91110c5e08441a051118c5e0cfa885d0770612442418790770c0617dc317910b221f0b4419f89dca21b13ac283510ba0ee442c4ee82f71431442e30185f7220d442630185f714360b44883c1ff05ad441610e8304a207083c1048c53045e313283bc17d20ed43fe03b862d21fd440603b862d005e00c46068c2721ff033c0b8815ca1fb0b841758954a1f7168c32b508582fe18bc1349084a1df0a2c18c8302983304e409b8c18a1cb10c42e585b4a16b31442c28c5ca047408c5e84d1d888e0f7468e506fa1ca09a431790b521ca43bc13486030bee18bc169818320dd43e621d90f78aa616e287ac431016543ce12a90f184ae3252877c269216218bc1a190ed864207b483250eb83060b0419350bd816a42f2874c0cf211141d605280a920e9439687290cca1cf0c9c1718322a1cb434c05890e38b7215b42da50e180b6060c1608130a1bf0a2414d50dd8272018a86dc02f0105436634c90d78dae199a86ac62d17e2410c5f750cf8186032486750d3864643461708326a19f422462750cd84b6195a865c0b1064d432617a82e70641431e01880629a2332ac2a28d10a18b1b6c33850c3809a025a858c65704b642c2860c5a1170142fe24c8174a17b01d40218096a17729c42d08a6aa173010c0228178a0ff10ac83f50b78dae1ad283fc0750c5a41fa85ac343064142ce1a5839ca163195c84590af84ca326284cc025045541de03b9076a117195c130908b2132420c84050ad80c6000408e50ab8b0a33ba854c07b085602ca853c6d70d05428e36c867ea11701d4852865704c242060ff8cba8d231b5434846578c62420432b80752116424c851824d214b069c11550a3a126427c67c50a18a820e7284fc333213b0afc1905093996a195c840909319c608fc12e8cc8a117195c84082410486422c664509b8c5e4216193832318270b841a146578cae02a46094657a102426431886571992094412e81f11969304e8409099210a0c8a346c6db0d19195e6099081213231ec116862d047a08ac6498025005200e48448c6102ca020433786570d16426c19180b1030e060c1fb8d231892347c06484d302a1426e8409085213318c484bc24f04a6425603c81a10455424e12b8cb4a1231b643585081a10233e2847c69503294236316815b80ee056a839c6030bee016c02e82d320e5422e12a8ce2a103420c664908b19c60ccc19082bf2101422e84182551991197632e8683023d42260bf9068a10f018c33f86d90cc519ee36d867aa10b0ccc67c508380f2089a840c25d196941fe20783f2a0fb14642c3507ba08612ba83bc62d20ed41e603b907781aa057a83ac04b012d41ce0568326a0e30294193506f86860c8a836c6150c8141ae0e99040a0d318b4833c07702bd41962dc81ab81620c8a0d4c1a90356182a831c12b05a541860458428a0bf05340b5505b8c26416a82ec2690659416e14682aaa0b340d401550578c2e190a82ac191065d414e06e829ca0a3063c197504fa09a182a140c2810165171e2e38638a09b00940138526844b06bc112504b811605da239c5950702107a234c469014e11ca824c61706260ad2823c011004e0e2a822c2a501a2043a812c3552049410e03d843306aa0fda820c61305d60aa281fc0a5014e13fa81ec05f0c3e0ea281dc6b720731b5434245578a9a155c3055037815602bc01550358346069430550338b2216644a0503187ae01ca817c43d01651b3636c86cca05b0334088502b885e11c2814c44b204f1ac436c86c2a04b01ec21983eea0472fc42698bf6a043194431c501d80f60d3c80e501f80b202f41e68072a03b102c21583eea037120c24286090be60aa480cc1dd039200aa80bc6010be618e280ac5990c7113661ee84d8a02711f423f802aa02309bc2e2500f85160c2c180500d834e07ba805c26f046d402622284491645) (ReplayFast.packedGroup 6 0x1a0c03181390002047a001c671030e04e40cc819302c2000c33f86d90cc6018c016802f006a095c66f8503014a02a46048cd319263372001c13903260584646862f00060ac41908671068615743528c4d023e030c0628c1700a20a9c0a3810e991b19c409c855d0d0e198c36c867f0d4a095c62946a58192047a338c003056204e42ae880518aa03243388c8b20821a1a338c23d04ba32ea0c4c1e90272157433886a504ae42b462b8ccf0192421460a867f02c2059436c8189181a198c032894500663232856c2630d4919c60f486710d4b32843528c01224e097c64a46a58aba313c0f48139015205940c986a50d360bfc36a8c950cea089c1168c1d805e0202352c0c90d4919c62ae81390566315c064867102c2320c0c946718566046c85641e982360ca40f482b1064219c41598c1d215b0624856802f00663034646894504ae445a856c55d18ae032409c80652083198c36c867f023d062608d855d03120eac8568d03208233ec1d79080a15b0ec4840c4a319f941062ae8c57019204e405880a5023e19fc36c866f0d2a41040ca850108d60fe420c90db1819410605280a902c605946138c0d0096324e20c8098983b157415883210566315c064813902c230740ca8c838cba1a6260ec55d02ee0ac419082b318ae032408d8189027202c40528501023e19fc36c8663183a0eac2518cfd075e0ec467d8d03083211aa60ec13900d519c619481e905620c8409c855d189e3284064830b06263274405867102c21a960a7865d0d1d19c62ae8c4f113e058c0a38c1c83d304e42ae86710006313c842867f0db2198c0f48c7f0d0f00cc03141e9814a02a4031802d005e30044a280971932090487940038aba095c0018c5303d2313411e825d18a107a609c855d0162067434382650da2318435281e88007095c6418139210a19fc36c866300063024351c02f00c5000e09c90850d0a1b54351867f0db2198c058825d00c609940018033192607a60f48ca58a8216e2649ccc9047a324a338c6710aba05dc641c1391906421433f86d90cc61a1436a86a3027202c4031825704ba09940018033190e07a488585410b723322641c55d04ae0974629910b18a119c62ae817702c204e405880a90c5a313c06490850cfe1a0c36c86d70cc61a3c0a781510ce232ac82183f320fe104c6548caf194a0ec4620c03500c919c62698cb1030e0c34650455d815218b40bf90ad188219c42ae8ca118ca320c8408c95208208ac116802502ba0584881832b1932447c88586d5180219d404051038272320c0c98c150d36440c36a8c1d0cea43fc0408c008abb43ec0c0817f20ee44a465e90fb016217dc30082670aba3322895c25f04aa333a894c18102fe41dc05885f70c02097c1308d070abb16e42ae84aea1bb097c6634c718aba16e2338cc41215a05fc054862d18e2328463281391906420464a9041045608b4012815d02c2437436d867101023004893d10b04b2326286ec6970622064a840d0ad02fe097c6504c83805e00c460090ff183931c6620817f21021ac436c8663190600cc89390dd18e1449e641803321021ac436c866321f6310412f90dd18cd42861338cc8990705fc89381f32142320a893d0fb02fe32ec0fb90a184be3232641d0fb197607cc641508182fe0ac489390a121f6097c84050a1816202b4054862d19fe410c1fb8cfd00520d1485081eea24f43ec0a585ef02fe449c2c282671979449e87d817f0162449c2dc90fb0a8242cc2ae8cfd04be32fa893cd0704be3322620d0ad02fe41dc61b8c4121f6097c61c51258a06114288dc0b1223315542dc50ad82fe41dc88d826322311a1e33586872159446688c817f220231c4891c13900c6448633186d90cfe048a88fc685223b04e40915119a23205fc83b911b84c6310288cc17f015218b4159910118e204e403186650db619c412b825d199e32f4820910b045608b46068025010205840ae5117999e0acc61e5115a14e1a3a643cc87212a32e2160c2c1100908f60d0823ca22706841275111819a4382887c6a90d71442e03a823f044d441e2e685b4a207031c0628c4f20ee30da87dc079214908f603c823d045143b686c8192a193020403290c3a1ae19ca842c0c90239312e0bf8322986741a4067817a98630c3c1964c19a0ee180c2fb814921d20b4260ac193023a429c34c4abda0d2033c83b8c19182a04ec6194a778d9628ae3548676928b01d405b8243218523de2e785b4900b0ccc190474198ae41dc620471985120a722f7c5ef0e8223dc38c8945100a333c12a8cbd214a277612b8ca0939f10f44a6c43b095d240610a8be6900b41dc3178805129a1c6430185f70c620b5c16890a503e60b841268900900b1c6430185f70c620ca448089cf05ae0b448528804939f0ca44ee89cf14ed25361a08a2a92170a24183490192022534187890a9457277451547198c6201e403a824f0e31251647b874118a6096462b48f78e8242148378c52900b07cc12647418bde180c2fb8741100a23dc83b895502fe434c19182d304e609fc0f689490b6243ec4a248f78bde1d0447b832114d70ccc62a48f791ee09cc8418c5103fa097462748f78bde1d0430185f70646060c47b821105a523de19180a921da429432b826118a120163a086030bee253413983210646060c10881fd05a51d063a086030bee)) (q (ReplayFast.packedGroup 6 0x13fc2808a6c97031acc87d86b9213e1af45b4865716df098465d4b69887633b235ec6b90d7a195c1308a458d66427c63d47899a0a331a35ec6010d721acc0018327059217dc1ca843d095d1ae635c86bd04be339a35ec6b321f632ec35cc1f90d671ae40018323066641cc0f4862d0d661af43c48caf017e42d447b80b31956195c03c878b0b0a32523c4c6b903d21acc35e8a450cae000c191833320e618b43c48ced19e6410c05f8cef016601e43c58585197529160018323066628ae47b8cf28f131af435986b900060c8c199907303d218b42ff85f7072a441c32b855f0a8a33cc3c480bf01651af635986b900060c8c0f4862d0c5e110469185130d7a3194658850316de2da43c38cd30b6a2dac2d086568d7b000c191830904ca341c13f85b48d671acc35c865700060c8c199826519391ace00186b906460ccc2188cf30d7210ec0018323066633b435c800306460ccc64e86b9086e000c191833304ba2914677834b19be000c191833303d21acc36d86bd07be0ff465d910b18151ae635c8a2b1a062e0447b818897031ae45158d03194207a431685ff0bee10b42188cfd0abe341c2a28b7b170216842ed8b7c945728ac0c486b90862098c6574c0d8d66300636d86bc87e701ec1f946b994561ae46008cfd08760622600c6b9031210ec1318ca88d731ae4515d10703111ae635c8ca1031207a421b8cff069628ac66f8a458a8217342d84a2b8d661b6c35e83df07fa0974606910b19791ae60c4843701560ec412f8263196a32541a5910b044e0e5c600822d0d720ff451590ac8d6b000c84d41e99a3e1ad46668a4503d2446468390fb1497128c1308cbe83d3333400181e9149642c4691c6030bee0c8c1938333094e0b4a0f4ca450d6a441c2dc855303d2344612b8ca8949729146668d1f21012916666862d00061ad427f8d1f1496344452291192116348a522ca4b1a3e29146888a4b0d6a16d42e58caf04ae3372691c50d1a053446525862d199a000c35a84ff0a02347c1d88d1121f629b4683908b04c232f2688ca4b0c5a333400186b509fe140468f8a45076229b2525c1fd1495330687d862d1a4613fa536c5b50b7216ec2a08a6c991b18b41fbc07b07ed29b61cd902708a1292e68f86b5220e341c13291028d6b347c6668439087a1ad467e90b10006347c6668439223e1ad668f8ccd087a10bc35a8d032162000c68f8ccd085e1ad46818323066633ca35acd1f199a10f46838261199a10f468f86b5149643ec8458cbc9497333421e86b51a3e29166838a4384b642ba35acd1f0d6a43ec6468cbc8d6b347c666843d1a0e10d421c842f0156000c2ff85f70abe1ad45228a43214a442c8754a438c6201f41fe8425148529166608d1119fe089c85d832304f229b2521ca45149616a452146b59a3e000c0a690a10d6a42948858cbd06460ccc65d50a59a3e333421e8d0704ca3002850cd1f199a10f4683843521411ad6017834b07fa020c33986d70d6a429268fc25f1a3d436e1d9844a9a3f099c68f50a587620e5a68fcccd1a3e332403c90a521b5347e21e91191a3e433e12c82631931348e2868cc49a3f10f48834d0584c2348a666cd1f21ba34146668d1f2162000c86783229a3f333468f911704c2341a88fccfd06460ccc6765103800632848818322a16b01ec31690b4a22f097c68f50b5885602fc85a83f69a3f18b468f9043000617dc30090dd222e43ec65e911b864e0b242575117999a437468380030312096c13283231932440e1998c9c9a0f195c68350eb84ca325286ecccd21ba30f687d8c3ca1bb333486dc309031142b601780849a3f134c6668d1f21b601e485650db84c23302856d0a5214309946554ccd999a438a66fc34b07620e62666cccd0156428468290ad198e000c1918ccd04aa337c867c33319e942b60018323214a42b465850a1999a02ac85090dc999b33348714cd385020ccc8394ccd999a134c2fb8601087610dc66984ae999b097c269862d196a333403d8437003a0fda85ac01d016542b6856825d198d42b603c822704ae09cc66f50a1a14a098c6584cd399fe43ac6774ccda1ca134c001862d0c6232d403d843707e60fdc014834f08520964059822b016e32e265accc100f242941318caa8b9f16d46388cd70b9e3452649c5db08e1323684f8cba98f743ec65d4c6b987a32f41308d0698c3126409f84ce989b04dc08f455d8272047a001c00303fa1572624c5ef216a318261ec25f214130de2748395182f17dc30084ae9813435c363455d8aba000c0ff8ccc8d0743ec3414805827230522aec00321f615748458683a25619c612c8cbc8abb446c00141e98aa6335a001c0b103d216d40018183015219c4131825704ba32f42ae8cce8ce302c40f485b50006060c0548ca104be096464a8c990abb09dc11341e98006060c0c4c18904ca099c6504189996a098c6834003800630dc0c482651891062600180a90162062461c8c37044e16d412b827718790626001825d186d000e0c480030162095c12e826518d6319c63d908304ee16d20c4cc65000707a40c480030ce2157415888051939157633881e90312000c0c38cb1219e157462781390162421460a867f02ca1b6460086952216066464a850304c232bc47b8cb48ce306240c380b1216216e408d85f70c02154c25740038272000c34c86d70cce) (ReplayFast.packedGroup 6 0x1b6c35646618db61a7a005c6610015197e32f800a8cb7196c00546598cb2002a32ac6550015089603c822496f716548194b6f80a241121f7c07b07dd027e03a809e813701d404d42ad8c260ab21f8c07b07e10fd603d83f483df01740f7422b80f208aa114c0790451138631684e089c718b427144e58c5a139226fc62d09bd0ea602f83a88263016c098407380b201ca04cc0750131025e03a8096813b01d404e453f8c1e14fa24dc61109350aae30982aa855f184c15742a98c260aa20acc07702b1055e03b815682bb01dc0ae44e78c5a139a107c3db041d2da600190d4827b04f48884abd80ba4032536c00317ed29ae0018bf49497000c5f84a4580062fba521c00317d528ae0018be093bb000c5ee49cf80062f6a4a6c00317ad24060018bd491ef000c5e7489980062f2a447c003178d201e0018bd0900b000c5f348018b2a18e23ffd0ed00c51d060638163029d1b0632986388d6b1664126467f8b32107a338c6630db219fc2ae42c189fe1204272420f82be180c2fb820f20ee1ad211ec6a90d81083e10981e90582057c1998323030e19c411e910b210608b4107800317a22f548118bd7178e032401c816501020544337868b8db21a2a338c20f00062f6c12e8bdc8583057c1608003041e2f3a0afc74119ce057c338815f219d1fee11a803901011d060af821500062f9c12c8be08d7b031409a811c82bf000c0af81f903f62f9235cc02707211ac603b8181043d07a60018be482bf000c0f4815e8d4f42ac67c46858092407a32bc0031201173e02c90308ad7016425e84b900e507a610981e884e302fc21680b2843f02fc21780b283d3000c1318bda8313223c189889882bf084c5f34003831207a413880030d62422a001c18903d209c4001832705920ac4191832921f601ec316821f211a057c3538161018610dc632856a843f000c0c486b904e107a60c4827100060c9c16482bf064643ec31783430c5a1a1403b800302be030c8468161031243a419382b106460ca40f485ef00c218bc3538abd183215ac0bd82610446087c32b87ff0f86173c21e809504f2144c3fd88071a3a2002342c18900060c8c0f485ef0d0a314412a8223043e314c35e85b519a609e438946bd8bee18044e746b9864e0afc0f48c548d6b312c4aa833305a509c60c480030c5a180c2fb8323064e0ca415886b500ee41dc846815f05a6058401280c3066608ac138856a8d6b0624001832303d2313c12b8a6b18a506260c481e90e82315c31680770006057c0678c27026e431c33186d90cfe030c08f4671a1f619c2359c5bd08991ac621b911883131ac461e8189219d1ac635890e28ce344ac33846b1831210f435890770bee18044a646b183d2096462946a78c5a1aca342c1e9189115ae61c880518cd06260fe818903d2000c31685cf0ad6315c6818077211a057c00c80cf0d6207a43a08c570c5a01dc001815f019e309c09b9101086e10ec67f8cfd06961a9a2b5d1070b9e07a42fb8601087a10ec2b586850d6a317a2b5c43b0156097c2b5468583d210f421d84370bee18043428c5d0d6b41dc25746858d6a43ec05780ab000618b435c907702be009406180cf0d7a150466f86b704be1b5461c8c1f0d0a313235ec6030bee07bc0fc82d08d731ad487d81e904be314235ac0ab000618b435a815f004a08ac12f826319291ad60f48263189d1ace03b908d02be006406786b1816602dc0bd46a787621a0e3c480648ccf424433145cf886223da2b5c1e9000618b462d8cbf2132057a0f4c1e90b9e1ad20f4c1e90b9e1a0c35c422787f211b20f4c5cf044e07a485842278b9e333c11381e98b9e07a48728cdc83d3173c0f490b103d21ac40f48188844f099c67141e983d2000c11383270ad6446415f8b688ad7173c2b5866704ae43dc6544667887634422b5d0f919ad089e0f485cf044e1a0c0f4822713ba07a412c82278b9e333c66b843b18e2433a0f4c4410b9e07a431685ff0bee18bc3188395044e177c333908b2126157c2b586a7193215148608b7a8ccf089c33386b1a1f631aa333c227031115ae2de86a6844f089c1d881e90c5a16d42dc856b0ad22b8a113c5cf044e43ec333908b18d5199e21e8227072a000c2fb86012236173c895822721f61aca113c5cf044e199a353c62d17122e0c2d48b7c8ccf06245219092844f173c113821904e343cc12e8c98844f000c35c8323065210dc05583b10b9e1af41158227034208b45158257195631fc01980670cc6199c36c86d70d621a9c66f82710a824412515c5cf19b2321c1a5803300ce1e2633186d90d620e5a35ed0f119711ae62e786b91942095c66746b98b9e433a359c5cf0ce319c465c45cf948a1acc87d805d04d2000c35e86b906460c9c19482b105921e242e7865704c2000c6628c67187202fc09c80c90166305403a816518091e2651582610f1234842168d1a945733142168cbe8f1310c421d8d148d7b291435990fb00061ae4193909f05921af45158657186e1e241308cc0948b2e0435990fb0d72291453691190cae292c1308cc694db291435c86b300060c8c84f83091702110487d81e90c5a18bc2748b6f0a26341c63885b518e6334c2818786948b1ae43598b81148a302c5368c6584c2195a536d09f14da33d2605c6b9072a1acc0018327059217dc30084e9095d29b61d880030c5a))) (q (q (ReplayFast.packedGroup 6 0x1c1c27587108e0b007c0078715096a130c08887049c7b192c3068e3d00ea01dc0bc863922a2453a8a9c4450b7d45463c680a90ba60c9c19e514f8c9638f430686390156028403d80750b0215dc2cd84710e561264210514d889216fa8a5c5cb08e13d7601087358ade07ba397c4470a091cae03d80750e560f541e784208e5702ac050807b00ea008c007872b071e1084213872d8ba211c2395c0ab014201ec03a85950ae6451a37fc7351eba1bfc8a1872c8dff12d439786ff1c961caa829c44306ca3f72725c07500ee05e406e91348e5f1cbc00f800f00ee05840a684b509861cac3718111031a038c7254f5d89761cd2779c319215539461b5852a9bf315b40f74deb8b1e18e238bce611ca205946f246e18dfa1b8403b8717031a3bd23c6c2f70f1937862c88de085ff1cdc6fc82ff1bd53aae1438e5d81c20a72727c2870539387e25980728e1301e403b870904423aac72781351de537ae03a80771bd637e2709c233045e387a701ce1304623d726f0c07b00ea117c21247058e0a1e2c110873780f21cdc6f0816502ce39726f0c73700ea01e46f081631c0538f6054832702bd37d603d80771c791e363a28df520a61c3c0a691430f19414e39a828b00ea01dc175872520a605e289cc47701ce123a754c1b321bd38f623d84e49beb1cd41458317060537ae6fa82b31c7a3aa40b48dea8e9f1d3c89e9139003e02a4098914d2295152e2a5860aa29b130c387828b060605343c6807b00ee120427387a509d2415a8a5c01f015204c426187349beb01d403b8ef11c9a05a46f9474fa272007c054813109861cd418c87a48e6f01d403c80771bea3bcc0b48e4e8e4f1d3c39b830f0e4d3bde28e860a9cc708842c44e078a3214b26fcc07500ee379e6fc8de71cc6059c703474f86160c643a74df99bf23bda8a4c07500ee3bd46fb81691ca1451e2388424a28b13ac26b514380f601dc8a0c48109c944fe3098638a27b01d403b8176a27701d403b8178a273007c054813109861d126ffc16902c637fa89bc2690b8544d623b848e9ca711042e24df99ca605a46fc4de782c605946f3473d89d61cf2899c04f013544c62d4906ca25f0884180512d835a06bc30543e586960e7460683e4a257067432a4c67869a319a894c34b0a8a0e72893cd1107ed447e0ce81b8a2370bb488cc101055d445e05b823f013544560bf8156a223176c216846ca217011c03951078b462c22882cbc512a2440c56047758a3214ba3a8d1050ea20da43ba510586d60d943b0510384de0cb273ec25704b639f2880c02f21f30ff404150f189a60f7a876c051022943ae34886750105053e064814ea1cb1b6433950e3a186020286ec0790165435606c9066a19f196433250c18a461884305508f8866423a724ce490946391285dc17f063d42d625884b9071542be05b809aa15708842d08fb6a14b145c29650a184e60d0a84fc0fd0555426e0e582a8a133192c31c4119819e055a089c1190022044a849c5a10c8111be05c846ea11f0d541d4508d8c5a18e21c9c6470c710e261c480150725420605c809aa0ef013c209834f07154116143829aa067181c29f50318bce14aa811c47b0935407e0ec82aca01b02540bd4fad8702126a7d1c623095d3e0e31182d09efb074c1574da58c9a18e2691c3810a7d3486327827f0685200630788009a3f06442854d1d8212126a68dc5210a3e00aa68ac47b09bd344624084e09a0f042c1564d0581d205b2681c2f5068533fe307863899fb184431c4cf9834208a267ac273067933be223840499db14642c64ce3809e026266fc66700cd333e6678da504ce36ba66ed0a30cdd335e0b4808099a70ffc01d8084999f096c12c8dc6999b010c04c4cc789f6331624084de998305f406a8156997f16642134cbd814e16d265cc5cd050530f60408c3d032932d606c815699630cac3ff4caf85660472655c48109e6137a63fc03b08020212629c15702b6036c26f4c0b981631fc12e8c52995302540bb4ca18066019a64cc02f02ca020a64ac5270c15321e1ac83570c1531fe1088fac98f710b41d44c73842636da638c28d055131ae1e3807298cf0eec1d44c6580b6060c0594c5f805e0ecc2008c5b80ca430c0414c57830a04c22eed0a3211d17562ee85d50c71315628b852e98a73e2c1088c0a843f061c10f4c51830e40ba627c111023203441544c4d868e0e5a625c18300b643d2624c195010630f6862869698730d441c742cb85960b143054c378cfa19ca613d0d9032930561ec80729817302c12b8c14983f10040414c19871e16542124c1584aa3df2605cf8304ba3e8a602c11f2072197a5fbc42d08d52fd62eb85d10c712fc614483008493092431c4335866a18e25f7c34d07152fae014838c97cf0a2c1814be5804a077a5f0c161022d2f7608f911502a12f6e81a81de97af435c0334bd588762f461a683a8979f0d1c1cc4bcb83062f1e066813097130d341dd838e970340e408f4b7d8a7a0e3a36dd0d700d51b6686b80628daf02e420c809a8dab0d341c743538ce2018a1a8c35306a2182a16ac367088a100a166c2cd0bfa0b52369c0c9024909c602f82708da3000c81146cb888e100a32dc6d70cb519f636b867c8cab1b6432a46bb8db21aea354c6a90da51abe35486ca8d5b1aa435746a18da21a8234dc6d50d35196636d86588d3f) (ReplayFast.packedGroup 6 0x349626e84fe8b9b01642ec805f00ba363c692826504ae375c2e68da89a4b132c22487a097bb166404a84288bb311242ec84cb0f411d2e108873184ae369a35fc1470932133a2ecc44307621afc32785c90bb20eac31a8d2517ba349c398874a9a4f017402c8d9704b6361a398c4810e6213746934731815a017c02d80591bba12bc2a286230c3e0c946ac87309a4f132c00e800d1a4e12dc1c785611a6a356e2a2879c9a6b016412b8dae9a4f134426580591a4e35fc6bd834b225230341ef4d278dee06443a6474b875a0ec42218441099601646d98dcf1a6a137425b841f0dd21d2c0c88d7697bb0eac1d883ad0d7e1724692805d00b22f746c682651ba12f762688d2709323574132805b00b2356c6b58d4917ba35fa6aec05d00b601646a68d5f1a722f746b74d25815e02b402e805909fe36541328ddc8d7f0eb41d88443099602bc05680591a4a36cc6e78d3509fe01645f48dcf14da11ec35f84e50c7202bc00e87388d7f134402c8be900ba363426e8dcb06960f7c35f90b72252171c6e84d3580b20eb402d83b11aa60eac2678133028e35dc3c780c5023e1a046008d3509a22f746b284dd1b9635061a583de9a6b02bc05684fe9a5311dc2464d27803a00346934d25803a00341d58d251a4f15d41c74d2587561dec308863914db02bc05680590c5a13fc5364c378e361c8c0db87968f2b1e5469b8d2502ca34d23cac7951a52059c6ae479582d2058c693477b803a00342c8853b07191d560418c3701d91ce62c883f08e3f099412b8dbd0b9a368a265d1550c56132c25a83ab00be016400e800d0e3e36d48a8917e8e3f0eac02c801d001a0ec41d6877a8dcf45fc6da44cb8996160437344cb8c56006400681330f0203743aa9159022a132c39c87190e3d1d562c080ad0eaa04cc315805d00b6457c3948f171d620acc1928f2e8dcf130c3734755a2aa1d5426185810afa45ac373477ba2a236ca3aac64b22aa183402f805d00b6016400c800d026618ac3bd9159059a41cc25a8115097e1d5431c917b0f1e1e546a083ad1b69350602c8db28f2b0ecc09b8ed68f1f017c3c783b107663a723c7c05f00b2350c1d68d408f03016c02c91728eab0064099800d022a016c02c87550e3e039c8b78d3c8ef712d43158059003a00348be8577230216041c787810eba1dec8c2878e8f03160400e800d22aa15dc1c7862b0ade1e048c187288f0311242be80590f021e548c2c3691b6546068aa917d0aee18ac00e800d097e0e3c8c087290ade460e0f38762a303017c8bfc3b107663f628bec62b22fa017402d8ec302723c5a8bec05d00b236228bdc01d001a14ec1c751798b2e18e28bbc0e7092545ae37784490de9456630e82df22b1459e30a85a30c7d45568aa84bf22d6459a8b9d16f22e634f402d805922eb04d46a8517380b645bc8b8c0591ae545be8b781390276390a8b7ce61026e3ac28b6cd57026a35128b5c0af015a13fc315862d0c1a02bc051916322ad45a609c8f388e5b02bc051872ca2cf016453684bf0c1a18ac7f69165814602bc8b1cbf508e1356602d80591ab20acc6e25155898645528b0c31320ad457e3ae86e703221d22723c1390276391a8aec05f00b6016476c8db502723cca8adc59703b240ce81982a8a2b3017402d828d05a5455e02d80591db636e409c8f36a2ab141437751518aee0e3a8a5c0af0146452a8a7c6690d6e0ec41cb800500c906c6302860903612f5e2258bd70d8d452602180b500e5414e81b83a8a06310ec1d44f1f9e3a0ec478f4f5d814e16e2725c34f07dd38f6241835d0c15386e0688013051e043a6f0c171023130661f48cc697bb03240b1813517b9302e2308512930f02542cc8424917310dc1ae83f0910702240bb478b8f16220c3da80e71171220e07080e9107d1e2e3ed888301c6261a3c3c7c100fe1e9a3bec4790ee7188c305477186d21dbe28c852a85bb0b7482d475f8902137c84784ae89ab13542f285868eb705dc0ba804b01351d5e28b852a8e8701fc204473ba0620a7239bc29101f20ab226ac4eb09a91cae2cf851b0b0d1c562cc8095049d1ae600886b88e270c4c1974711867a09a42e0470f9b123e1c1d78f888e173dec7c585851f211c1e38382fe8e1301d403c859703b20942383c07500f209cc0e5824a8e0b072c15746ff8c120aa217fc2ff0e8a0bfc3c684bb0afa1c4c3a1873f015602842c0873b08e2112403a80791c523ebc11882331f82081c7b242ff85fe12ec37f470380f601d4011800f1832108237fc2ff227a1bfc3c680ab015201e438e870f0e0637843d183270f4a16d4779879e8e071de403f870304421e7a381c07500f2386a17fc2ff0e3a1bfc3cf87a50e030a2c37ec319225d1b8611a8e1a85ff12d48a184bf0e560bfc3be875f0f0e1dcc211c47706ca123217fc78d097e1b8417f84b50046003c395838b01560284235914308461bf48298e4b0ee11bf6725875a88471d5c3b784430a090bfe25a86e10c961e3405580a105fe1c1c25f842308e2176c1a144238a0a1c0403d80750046003c22484430e161c0c2b98591071e108a17fcf5d0dfe1d3c054801f001e130c088832705fd1b868a1878d0e9e38f4370878b1eba01ec03c8c0b003e003c26984b5098604448a486fd0e121b72370c705096a1c4437e814d09861b82388c4c30442007c00781110e6e)) (q (ReplayFast.packedGroup 6 0x48c2ae800903ce0e7271bc007037a0eac006805909d2017c02d8019076234f42ec8d730a0639f425e8e37022939f602c81e922f61bcc31c86270f2506f6003805f1d223f94799850300b2017c6da915d037a3cca71bc2a91c6b1824705c5fd095d375e0568651064937260db82a08ef702bc05184170ef611b23d0c7a104de1d326d6c05f00ba3d5c70c8033046a439485645cd81460eac057846d003a00342e64d95801a42046c2c5930c71343602c8d0d14551db602e805904ae09546c246f3803a0034308860f071d001e73f80590de6001c2868dbb00b21db41088dac8eff2fd4236476d80b2017412b8d948deb12646d040078de6017402c80071b76365410882571b59001e0038e7f0de61bd41d580590a1e1db41d6877f028e13240f48be31cfa36ca3bfc059003a00346e4877f03d23a946d94dc980ba016400e800d139e3a946c64da19b42382a3bfc77f1b4201643a54da1893245ea68bc019001a184c68b477f84ae08443bf4d5da27e00640068cfd0229345e30881149a1b02bc02e8059003a323467fc20f14951dfe02c8a2b17be18e23b6c6f300b2001c73f8db9096201640a38bf314d6143c1d58019001a045431c82a3094a12748bd860b1b9a14cc67f87518ea21db41b3877e99ff017402c8d9300361664114825d1b411bd602c86f300be375424e86f300b2017c6da862b1cfe37542878007028e2fb452283ab0032003425884a5022a1e0c31c82a322f6182c6e4853306d21e5a379ce7f000e375c37a84b10de52f8605780a30ba2103423646f3875e0ecc1b08003075602bc051805f00b62f8428685111fce3bb47a58d17028e04e4375863917ea0da423685950de52f8602f805b003200345be8eeb028e04540888f49054e058409c8ea11ee51bd60018e7f000e375c1d5805f003a0034686850d0a1e1bd40a384c91aba0e3c8bd8cfe837b007400683ab071e14a402f805d00320ec47c485d91ec600cc0ce86870cca19a4330869b037a065414c8be08deb39fc6eb80071a1a143c28680030756017c00e800d0dea3a946aed17f1fb91bd60038e7f1bae3434286850f1c6e357425880030756017c00c800d022a044430982a702c218e48bd86e907623a847b646e99d423dba36fc0a3001a006c2ca858f0b2e1ba437a809b0dbe08a42228e351f7208cc7b74e3780060eac02f801d001a39147518499071e0e2c0a38e369d473cdc1d88f329c8b3d0c1d88f449a1b000c1d5805f003a00346868e451e8e3a8c752c499071e38dc1c54ea3828e3ce2722c5111c8938de2ca8e0a9a1b357402f8019001a34348028fe70932051c08a8111054e05847508f749a1b35741d583b11d4614442588003015e028c00c800d00363a946868fdf028e04545fa8639054e11b420d85991ee238dc36f8229042208d41198fa49d4b000c00e800d071e20041c54ea3803200348038fed0932051c2ec81111eee0584750cc270d0d357600183ab00be016c00e800d1aba12641c7838b0c1e165431c85110a1e391409c8eed07623bba722cf5107623d2a6aec05f00b639141d88d5c9c8b39146a18ee69c8b143477481391e8d350e09c8f44979315d423840079d4a2f2402f80591a86016c7228dd7000e1bbc09c8e66800f2f2402f8ea11d4612dc099805f00b2350c3c7805b1c8a017473c83ab003a00342ec8007071d3a965e4805f00b23a84751878f18563a9444c83ab0a1e3a9c2648e7c9d4f016402f8d4300b6391473381391d2218ac37b4ea180be2f24752850d1cff375c26587929a8f11e424d4bc997920ebc1d58d471cfe36bc02c889922c939fe1d88e930422373e6e78e8a9a8f0eac5e483af076236bc02c88990962351c7538ea10a2239f26a3c4b11b5e016444c850d1d3e45ec287863897932f2425d84ca9793375c02c8d4700b22f2444c83ab0f2612c4286850f1a8a1e3c73ed17b0c7139be02c805d1a72095c1088d3a9c93016405780a308e201742ed914b1cfa34ea6ebc5011bad382e00c800d227e04526fec2111b55377609c86f69baf0d4c2824dcf80ba095c73d4daf803a0034308860f071e30a26acced702723cc25becfe514db0ebc7ee45d9803a00345be4353875629b4265805f00ba016c02c801d0032003400d85d906a633ac6da8f891db23f9c8bf8d591d221264267838f0266129424e85290a6a14f43058f6300661a1c0ce86630cca428c3308123037a0ac414c82969ab30d4c02c805b01ba05242ec805900be0d4c6da805b1db204dc6ac475582d21d52693cd271df6059c7054d2782d2058c6fe45cd8aea0e321a9c5cd076617641d584cb00be016c1a98d270d7e357677281391e85349e1a985cd0bb2016c693813b02723922693c05f00b63ad409b8e6686a717341d985d90756017c02d801d001a349c6ac84b71aba0e3c1a94d5d9aba0ecc02f805b06a71e3c7728031018a0d4c7a14d5d94da017c02e805b1aba3b1c78e8e791ad700c406283529abb14f429a860f0a52017c02d80190036001c7248eed1d7a00c4252849d033a1a1c30586650cc206f414c8d5d1dc60ae414b4d5d80be016c12c82111da1001e294805f1aba08b46b5805f0cc619948518661023e000400380c5037639ba6aec05f1aba198c6b5c687218e39ba6aec05f0036428c08f80c504ba08a473f4d5989961bda69ac4791f59349e26581470ded) (q (ReplayFast.packedGroup 6 0x1a641d58c491ba60d4c0ca816102d234e469943538a060d4a69cc05900be352469c8d9e9a93016402f805d04ba363a624c0af014631242384d398146003404b805d00be01646c7823f1a71333e0b480829893016402f8bed0f1f29145fa477f806e020a374c03702ce03b2314c169189106f6302849a800f001c31486e9037a1e3c1d5877f199e39223c8cd47099d1e3e05786e901460eac0de84710c5201640f48be317e906f631481bd00be01643c78db51b660eb46dc478f837a18a4374800700be01643158d450f1e374c28187928f1f06f4314878f028e18ac1d5800709d2017c02d86e9099e125c257861f1a92351402e80591aa60eb42818d8d1ba215143c84d5380ba01646c98d5b1bb5352605785b89a8b017c02c8d771afa0eb46bc474b875a364a38fcda7075a36aa374c6290dd21c7c3a580591a87095c1088d708e971c7c31491708e3f1ba431481bd0756017c02c874b03d22f8c6da8db3075a0d1c6dc86ef0e3e345c697471f8cee02bc0518059003200ec38f826308da36c41fc808302c2059469dd1151ac11bbe02c805f1b6a02bc887839d0a8215143778dbc8e971ba4314874b00b2017c1088d3984ae36a268bc5110c7218d405780a308363654236476d80b2095c3b64c2b875602bc051846d0b1e1d4260bc05b00b2354c1d68d568ea30eac3a8478f80b21e3c6a2477f89d2017c02d8c168e9706f431486e900b21d2c31486e9075a0eac05780a300b2006c108825717be34346d5851117ea18e4236859904521db612e8d988ddf172c2db46e98c5206f41d5805f00ba01646c78d891b1a0eb46c985110dbf016402e8bd9139e02bc051801b0c722fd423682110b32361c114876c8c530eac05780a300be017402d80030c521ba41d986ef1f1239e47638f9d194e051c36f85111e3a04e431c8bf508da082c10883f9083636b47c046ef8c52000c02f877f0dde345c2888c2b19d618e2615c5110006017c69c8c2b0c7134e600181471ab9345e37783ab0c52017c68b914b04ca3fa268bce870006333e0a386de8ddf1ba41d9862900be3f9410886ee96fb04e444ccc2700c51dfe3bf86e9076618a40de83ab015e028c02f801b16fa17442368599045209747d5479b896204423bfc6e9076618a41d580af0146017c00d82110efe174423685990452095c12e8fa08eff017c377c2571f951bae11a80848dd318a40de800700be3f6474e86e90dd63d0c02f8fd91d3a051c02d8ee502721dfa375c05f2006051c02d8ee51c8a140c09c86ee8dd318a422083b48c5306f402d83af0c5235641d781bd0dd20ebc0de86290272017478d821104ae3ca2374c05d00b63b1410882571d9d1b7e05780a30f3611c2314c3b1075e06f41d580af0146017c02e862916fa3e1c36f84710bb6095c7df46df897a1dfa314c3ab037a0ebc1d88629028e12f43754629875606f41d783b10c521b7c44c845f0dd23a7a44cc05d0dd622647cd825704223f2244cc0030f37345c5fa46eb800636bc8b28e9e8dbf0eac0de83af076202bc051877f08e23a7c0de83af015e028c1d580070efe11c42748c9300061bac36f477f89761bda37ac4ed0d521a22375cd1700be016c30f84af092e051c00c800d022a1bac1518c930c3e124423a860a8c530ec41d781bd075602bc051805f0dea18a40a384bd08d62df237ac0af0146017474f8e7708da176c12b8e848c530ec41d78003037a0eac02d86291fba3b9c3158ddd1e891b7e31583b1075e016c77383ab0b06082c29f8d430dbd1ba61d883af037a016c7738fdd0032003428084b1022204540b082a71e8a04e437446299a2e125605780a30efd06f61d5801d001a1bd41c584b7001a0eac00e86f5071a14ec0de862b00b20e2c24c8899092a18a4379800709d202bc051805f00b612c4257846b0c3e188c69c82fd1d4215d42db8da11a8a34ec6a48ccf0b7a1e6a6d0c05d0762390269cc00709d2017c02d83ab003a003437a838b092a12bc2fe8499071a14f41564ccf80ba016469c85451a911bd600384e900be016c60b83ab037a373c0a38499001a00741c7862b0d7e1bd46d0864d0032003408a8ccf05b6375a667c211015e016466785670b6d368631483b1037a373c24c8147075618ac35f82111b42017402d8e6d1cd61bda736c6291b9e12640de83ab0c561afc6d082110762017c02e8f1f04ae3cb2735c1391d9238fe12b8ed29b9f39bc1b083b7037a18a4737805d0422373c71f84191c8339ec12b8e8a9c7f01746ef82571bc5373e1fc8e3f042201746e7840b041639ac7398e5f1cda390409c868703ce4482735c02f00ba3a9409c825700c639ac3328235218a0212752c05d04ae396a720ce5f1d1239b409c90b30cce1a1a71fc05b1c7e08447204e3f80b6017412b8e3e9d430ce431c4e6f8c520ec473781bc8c5306f43148e8780ba017c73c825704223a1a73fc221201d151e2d185469927017c02d86050bf212ba314c3ab037a017c02c8a450932051c37a862906c2124c3c14bc98b460c4c83641bd87561bcc05780a3003a00340de877b19260e3c5e48e7d80b207a471bc5110c71368628884bd1b41324e0de83ab0932017473a80af0146095c2588c931d0506f602f8059037a126469e8e9107623a4a0dec0590756017402d81bd1c6e36e476d8f8d0bb23d948ab8f370066018c33190912146) (ReplayFast.packedGroup 6 0x197623d84e08cab060408c46298c160d442ecc5250055174632785de8b9f0d241fd83de8b9b154c8184495817a173a0d3c1a704510f4e871806286a744b41154227886a34920f1c0d521c106ee3268d84823b08fc051c04f012d02061a38c7f0ce6007685b8396801701241e98072800f016c02c800b0db2001c00e8d4b07560ebc08e805b00b223dc05780a322c60ec402d8eb8803b001c00585cd0db200741d583af023a016c02c88f7015e028c8b183b100b6017476482111c7d007602c800b00b6001c2e6801d1aae0d4c3158792803b016402d8bcd11ee1e3a00dc1690101001e00586d9000e0eac00d801d075e047401885110a02016c02c88f7015e028c31c8d170ef63acc6f7813b0ba2089c314411d80b61bcc621401d8016173402d80590039006e02d800b00b2006c2e6801d8422353c02c805b00ba095c6a6401b87561b64005811d00b6173400380dd00ba0074006801b00620ec4764862b1d72391c37b84c9071e17642948ebf033a1a1c3328661037608b41088ed3045e08a4766411d80b6305c1d783b11dcd00f6308860d099d002e00585cd000e18ac01e81350ded00f62e6862b0016001c37b805d00b204dc6a18d6e80171b6400385cd1a5e047436f81e300ba01640058d6f06a600f41088d86807b016402e8d6f0266031400c811f214e096434c8d8b032a05840b191151abd002e25e86d9000e1734697811d0dbe078c25b84c300160d4c3c9400b8756031405780591af60d2c2ec8d6d007a0674005910f22520e746528d7e83c704cc06283ab00ba016400e800d0cba00dc3778dd91b2635f41a58169092a0fe41c5848b01da19e4851865503c61af2377c65d07560d8409986ef07f2084401b80c500ba016438f8d6f1b22333c1a587550cde1aec69483de8e3f016424a876c8cbb1d2c1d5805d00b21c7c32e8d2b04221d4238fc0591bfa016402e82571b251b7e08e83ab003a003436f84b707151b7e69c8d2f00b21b7c6b8805900ba095c6b746df823a104c1fc8d2f00ba01645e98133000e1256062877e823b34bc0998007018a1b641d580af0146016469c871f092a1b7c396846b07f2103c08e8d310eff05a46a4877e823b0eac1a380af014611ac207805d00b204745e9cd2b0ea3095c696411d815e028c23583f900ba016408e8d8704b6452c6cb47318be617b4257472d82661b7c00e80af191a1404264872d068e00fc39887510c1e30ac71b473187f2103c02e80590e62361c08e8d2c8e63017402c862904ae34aa396c05d00b21cc46c646df875601645e98be1003a02bc64680a31c6e458a24ac5cd0e9634bc38f8d39075602bc0518caf092a11ac3968426892b1d2c28884c91a760eac00d8495197e08a436f476d84ae35c236fc76d0dbd12561d584949a77016431b860f17d2109c3a84caf8756017402c8d3b195e345a69dc3ab015e028c238805d00b22fd4657cbd904ae2f7a3a5c0ad21ce057a38fc6d91a5e35140998007018a1c7c3a583531907320c0cc474b8e96351409980c5015a016400c8d3b195e429c34c819302c2058c0ab8d689a7701646a281331b8603146418d5303251c7e02c8d2f1a721b6438f85cd1a8a04cc00380ad003234ec1d683531aaa06540b0816302ae35926aac0c5190534ee6a2832b00b234ec6e14d5380b200640b08163222a35a269dc329015a0b9c18f4d39842217323a5c05d00b21d2c6c64d2f8266001c0629041218d291628691628ddf02bc051801d001a11ac264838a8cbb1bcc69c45cd800e03743c085cc8cb70fe41c545cd948a01642e68db9000e016c6a880c51ae60d4c32e805900ba362400c8699032a098c0b081631a7636c22e6c059148a01746c486d90b9a36cc1a3865b0dde1a2232dc059148a001c02d8c491aa1047601b80c5199e19cc853865b03c604722e6c5cd07f2001c02c8a45075607a45f18d391a5e00dc02d8d51018a35cc6678d498cba19ca69cc77b015e028c20c846b1a6736942364a45800e00c40318a451a66001c02d866321461b641d88c491db534ce003805b07561bcc33290c5006202bc051877b1cfa11ac1fc84191a663ac46678dec9a67001c3318c59a1463126062811e948b198c85186d9075e001c02d8ed7018a15747984081846a020244cc26f06611b6602f86d91e6622641088f2a91331b6402f805d04ae3c7236cc6d9148a3124003813b00be016c44c8d6b1dd522666248007027600c444c83538a020d4a338c0c5027619c2522c01902c202b40038157148919c633890c6948b058c02f805d1e0a3c3c10882571e111e3e1d591648db31b6452280af01460eac238805f0f1e176c12b8cd48f1f017c02c878e948b02bc05183ab08e2017c02c8a4500ba329c5fa4c0f84ca09747dd46d99892001c09d8031181e1b6434c4c0f8a023124003813b032a017c0038c4918b205a402d8df1018a017470c8e25027600c41d58c0f0ef638cc5f0820b1c72018c70a83492256198a607c05f181e01645228e3698b3058c0b080ad014600640068099081e3164655815898b3017c02c8a450756316468b4c4980be01640038d791892140402c805f00b635540628135023e429c34c86890d522fb452280ad01460064006819502c205a40b18d331ace026404b81590b32134431c850f09da3752624c05900be016c6aa80071af2031409a811f214e))))) (q (q (q (ReplayFast.packedGroup 6 0x29ea8f2c6231ae1478e07a802aa3c30a3c148802aa3a70de48e951d9852647628efc4df20cd1b5e02786d6a3bb0af430551db895a128430551d9852a00aa8ebc42f08d54196832815ea3a7042c8e951d5945a0c644ef51d38e6e0ab4147802aa3a329d42d48a6ea39f110c20451cd82160aba8e5c623090a0a5430551c98c8a41b45bf84eb172d471e07e82ae90170c2c4054a239b623a3409d8f2e93af288c18c89d6a38b0c4c18789d287cb134c1f251c3825e3e8a8e0c30f06012cbe5858443165d46fe06880d30c1546f63158fdca3770c3c6a151b9891213824bfc97f088625d28dbc207055146b600f91aca36b103431c51b3814a0c920f5c1eb05a52f5e1fd8bd6a3630bac69051afa32a0aa28d1c36b234546b60078115227529de53b844ea357253c0db89c0a35307dc16951a785de0cfa8d2c3132205468e1b48acca343167c8c3446188c21154059519f8a3616223d0d1210f41467632782810685466e30f860b0bb3148c2ec519986ea126a2f3c6af0d3914be0db82a1053603742f3852f0935465e82a8872a32b07040e8802aa3270bd469050058c4640128c8c5910851463e24190c0a31b185c775518b94ee112a8c4c6bb0cdd461e70385c1045e4572565c36b06d22b2a859c57d16d52e86048817a972b2e548598ba0a30b12d44c54be580a22f928c1c1910e254606223850a966f039c2f44ad1966e16848a6858115a145f62c08a7ca2f709bc198452f86c214ba8b9c5a122b91cd639a8216a2e310540bb516b836e459614d85e70a59457e2248504a2bb14642c4445d8026009408a445388a611728acc0e71c9d455e1a8838ca2ab166c31c515182ea05dc8a5c04b0229451e058846aa28b120c80c512983221f1a176c2ed213d448621a83f2a23f120c305511188462caa873c1910a0d438e5b184eb167143260278178a18f110c68f50b38b3e2e6284cc0e7053941ce13785a10b81418e31a8342a08338642724f099e120a72817c43507e1401e2238f1ca00b0b9c831500387fa170a198c19106613f2e0a58f089f93039c4164fbb86ca45da26cc47709b13ee61bb853e9f5b185c3204fa58b4245327d0c20706753e062ba86529efb01d403d80a10156451a7bbc521038614fa7bac447089225b27b9c51b0b3e16227b8c4eb1edf168430b863e84070cfc10183409ba7111420447a1a0860fcc6e984ae8e371e8438d4df19be2109a7b6c427017211c27abc35f00553d2e3978b2a9e930d3c1f84f4787ba13527a1c4470b7d3cb627585049e5703fc0bd4f2987ba39b278fc5b11fdd3c762d085be9e370f6c39545e18b42161c2f086409e1303740ba4405888e01fc2024f058b46170277dc4470b893bde13785c09ddf0d3c1fa4eed826212ba775c4eb0c8524de0db89369dd306dc7624ee5927e39cc5044ee38c4214943054ed39c9e2822768c04b016e025a767c38308513b1614f8ec50a5d3b361a78ec980a60e32763c61f0c153b161b080dd09353af625b88649d4f0154752c05109353a7e189832c9d3b0dac1b48ac89d2b01541c74e8b8b52185431f445b88b62f720b7c07f02dd1f9607187e49d0f263c5ae89311cee2d3a742c62105a539f60db8d308ba309fc2e84e7b8afa26f273cc04d013d39de0db8e069ce706dc822447588ea123a737c61f1ded39b628d85a90b0d08ee03f823a8e53001c3944e6b84d20932724c5191ca1391605c80989c830d742934e3f885610dc2ef4e3988560fc2719c4430a1538661aa843307e138560e7824c9c27117c6b44e03885611c26fec18f031621626f8c3f7085610a26f7c18d0a1537760c685069027204c4524ddb836614c268ec3831a39376617082cc9baf18448464dd5800e1daa3a4c0070e91374e05881309b9f419c0bb4d91816236426d7c0dd0e3136b60a5890a9b57009c00a81149b5316a45b8445d88ba02ca324c60d0c9218e26d3c4830055368613b82529b3f185c18986409b33052c0bb4d978c3e157a6cac0e90e313646115802907ed361e18486409b0b05f406a81589aff18ac6b94d2b84e634aa5adcb5b0b462d4a57ec5a10b522bf217cc2f9067d2e562d085a9172935ee2d085a916a935e607480e70f7d35de2d085a9136935c6242860a9adb12140968fa29ad72e742758b84872718341c94d698c9a144a6b3c4772289359630690989abb167c5ac4d5b861e299a6abc27304a5355636f8b029aa703a47274d4f81d2123a6a6c38503b7076c29f4d499d1a3a5c31e8e949a8b23740748b609a87168c8364d3b81d20a7269cc0e701d21eca698c0e9054134be1b487749a5b437c53a4d2b839e094a409c18d1025349607484929a2f001c3b44d0d8892142a0b5c18f02d5335e0c78abe8bd3123c2f4829c999f063c2854ccd886e449a2a3c6150a8d32be7098e02994b0d9c3ab46d980ea1b62374c0c70dd11bae01c86ea89ab168426a477d8c221df2646c033223d31fe05f9110985700dc66b4c17805e4322113c181044d047605b811c97c300dc6674bd385d63df2580c62d02b605fc0af478f80b2343402e8257139d0b7607e82dc8eff01340ef477b87e60fc423d834f09351db60db823a8eab12bc30482d28ea310dc2d9474b887a1cb60c384fe8e3f014408b46f386d61dd2377c6df1602167c58346df8b46168457d43d3805e0f4a36cc059016a40ba33cc0b51999) (ReplayFast.packedGroup 6 0x1a843354bcf875a2f3a2d9c5530b6547760a18131094212b48ee43bb869a0eea87ac0bf21e94ac627083f6a527112c1fc90251bbf13442764d5b802a01ca55cc3ad189929c62a085b694d30d542e64a2782821a1226dc43509b528566ef81ff1bc928460a1920893b7090c36b454b8aa2152a1ddc3bb0b992766044817a939b16443ad49cb88f24a4a488c59304ee4ac238bcab90e2d24166ad8ab091fb276c538830b142923ce5088ab3061629a2478c8f113b20c6451348f186260c3c4e5481b93b60c4c18789cc893f12a424f860a9017202c47988fd06322442405c8f111f60c2c48247f58fce202c40d47e78fce1fd28fbd1c523ed4a8e54b88ab01d225aa94dc7e510913e0e8ec8f829af335646d948bb809e183c30888ba822f014c08b48bb869e4a8a446d2c104a12216027929a8fd300241cb47b78f6e22ec07388848fcf1f9c3f447e59af21f9444652d989fe0b0405952d7817a48ea4e3c313138d29564fe8a5506162a6296ac19123e94b4e0098029071d3b1e23c8ec6a5a3042c89d52cf8b2a0e0491a4d2b8b2e34aa960c00f00424b3a6fac0a9064e4b0200bcdf5002e01d4011801f001e00840888f5902294b3e13b81de858318b405580a900f601dc16052cd9e5e04e476a52cb826e3a32964c5951efa0dec91a4de982ce3802693cd271bd14b063c692c0a58f051408852c582ca0652961c499071d4b0603a807905fe09cc67a8635049d1e36170878ca57f423c63d8424a57b00a40138296a577072c8e352b98b260e4a0dec381037a31fa95bc027090e49be272926f09bd03fe07f900ca56b0fa427a84de83b7165c1c381daa567094405b8098838f14840e38c7ea563072c12652af8c1e17c42f6860d0b0607f42af50c390be111c41c50ada18642b2955d2ab131d4ab62af8582a5570dac4c052a9818a0482333c66724954a9e20780b9085611b2952c1b721493386132825719c11aae84886aaa547104c1c852a18832338a94fc1ef042d4a7646a80e9168d4a6e30786110da94a663f181b710c94a5e45f80e711154a5643480e7136d4a4e25784b320614a4630b83190c814a3e17b8cf4a51b0c2c807832d043239aa945c2692489136e1ad84db07ed1956272865509bd2fae0098beaa50f012c04f51e5a3ca00aa0cbc503032d48b6021922c9df30c6414583009bef10f42da4ab995724a1c6fb4e57819e034c2704df385b631c255cc1691bed28a60b481631be5276e55c8a290632276a518c221145e0f745184e0985c20cea6fdcdfb02ce058c7044dfb9bf605a477c4de99cae37a2726ce4d1bbd4a2610983429caf399c0b28e569c9b39340b28e5a9bef38140b18df6a50f059c77a528580660192941c61120414a06012810ea4ff03240a8527da25a08a293dc53d24b949e6580880687330d2c1cc5277805e019293ac0a5016211b2939c07f0fa149c60ab926b802249aa937c18102ad49b63468696a4d7009c1c652698052009c14b83508d5b1ab433b48d18b024522453c8d10f6e06444535267808a0452932c34f205d498e31a824ca4c3452410b525f8b260932082c105055d497602a81dea4b7478401580f10555416e085905aa487424c1849242a4b3074c92a471186121c4292bc2e306750b6616c905aa4ab0b6463852458a324914296525384f2193c1a052518c5a44fa927c055240511be207846ea49b00c4063816302a248ac032524b86960e5a8b4c0c702a13b7676e91691b75436614483028f27064c86c80648ebb1d743c952498c0e17e416952479b1215146da50cfa19e019a3aec007097e1d72922d15d03660864126524384d20cf2920c597037a14fa17cc64b05f1006e01b801aa47f04d4624514f812a32fa6a6c6510a25348e2cc8d4c98ff165469146d9830e1b621e0c3c118fd1a0e1d98c40800304e48a783b12072157400480010d0548f609f9208a4770114039523988ee038c2475237816216d291ac07500f6109a919d08f18f6107a918c12d05a548be2698d40a3cb47648f2522d816a026a0fcc1f905ad0b4630385f905a148ae3468664892311dc24847e7861e1f9a914c1870645489e26f84e5198e060405951d3870e474a912c17b02ee033c876522380a604528fbd1f715814886241835ea43f0f4c6d8511f8c46447a90ec22b04a147be0ee91eea43708844854f5982f605dc07a8f58a433088411b517589e634428b7d16f1ae645d469e506fa0de28aa90bc38108510c1610c814b06094856117832ca4270de423e849aa42308bc5f84d718c3e35c27acc07700551b867cf86e11eb1480e03d920291e30c4c18788f0a41f0c3c181520d945641bc0af520b89d234428dcc155237130ce31c8c3302ed0b0616084e2a28f02948a34c1f8076307a904c17d01aa04c2903c17f20cd48160bb817b21d2057a901c34f005548061fa851f069e14fa211cb65161a2cc42118b8aa3ff09e4115824ca3d347a447651fd804a4226844815ea28b183c3b9860f23ca45128fdc45f210147e621c83a8a3cf479c4a851f794f60c2c50f51f5861e0cba3b9c28d0ee53a8e7518d72a06f12240aa903723e740bc272503789be13841f88155206d47c60a984e09c7f38fc1f951efa03247848f751d58c42476430551c5a38a47528f7c0f50555271e18789c6a3db0d348f051eb814a0c8a8f4c95d044226f28f3cbc30442)) (q (ReplayFast.packedGroup 6 0x447c8f244d5971e2edc5d98baf09aa2dda244c62d0c16121e244848700554d6e2de84508e3f1c7c08b853ea4574164915934ea5974b2c6d84b9b972a2e6a592c43707e12c4e0bf8cb4913f2b1c58983691649224605280b108e106260c48891113d4d661fd8586a6af06dc86f5355929e25446a189468fc322243dd80e90fc14d4e0c18130a60f0194983866281b332d406c80ad23fe47829a8d03b0d494d3e018813b00c54cae05f8470a64b4cac9924c0d9a823034925447f8c1211f423f91951a0d028e21280a3083d4d3645e877aa697073c97053498e3222729a2c6151dd52d9e2bb8b66a5c71124971533b86d21d5a51fc9c7147d4ce6896824aa66310c42385307a14648fa94dc14d21dd230603a824a8fcb1f9494d88c101c226424c1c14d17cd225e44b8698915b015429e8b88831322440c441bf837e07340154897a14e1a92448c897115a0c6444847d9930620ec07487d8a52f4c1c94b80e301c2263a983c8470f7a03a43f152efa5de21c244bc30f0616225a84cc2892131274638c8e4f13a14bee7468f2f026a3b52960c1fd21f6092a95dd26b09354ade4c080e111694a86131825f1ef5335e42e8817031e1eea457cb9f19ae2372450c7ad114206444574cc182c647d2479c4a719823442478c8f111e5494618790d8a44f17f42fa86030c120d4a06cc0d902b933361ae8ccc9d8f184476351ff87d64ada4dec025137946163279306a2d3166492843df828a0f7a887c2f12575437613c925ea0f300bc033446f885611ba82cc16322d140de1eb92fa9dc705f483c4e7b81724a82729c59323fd02061d68080983b12049134c0b8b2648724dec011206d1dce309877293770a4c77149b38ca2302a37ac6f5189126ae02890589347452425b9076932f443c3368062931708c460e497d88564b024b9c17f21b90cde19b86388dcf1b9c7f24967821203dc2ec40ff81fe26f2474c26d0b4a1702443ce191a2915ee1348e5281ff4cec4d180ff12fa221c22384430af626ea443d33b1346265c99889668fbf164c67e40ff9cf6262c2c089732676221c4d1899712ce26ac4dd84491a3e40443ef80ff11d126ae2bb89ab0b0225cc2b489b30a2e46142954e7b8aee26ac2c08973137f0da4246c48d0bca14aa443c57d1376221c4cb89672676268c66784490b0225ca4cbc9bd0b02130c3ef864b0c1a4d1473d933b134625cc25a898b269246144d585950c7218b44df899709d64ce29a4d33b134639ec4dd8449076e142c09d8492a68b4d242749344a69326fc4be933b134639ec4dd844726923cb44cb534992fa26f499d89a31cf626ec66283db097e12d44b9898b06ca1b2a2e6c3c50b9937ae3078deaa30b0da48c2457b8af625ca9a3c62b1e6d4d1673d933993764d1499c89b2a68b459c4df53438b3233f226bc477226a3f2c26b534185c24b9a99fc51d18fd4cf60c591f49bb307b46ec533b897626f299cc56f13794cde2208512a2f3183c8bc53358b264082999c14b22e94cc6261850b03221f7a997c59704e63852996c389071e013c212532ba6562eec2d48bbea65716842d18bb8a64b2ef45e2859f17854b369668db09dbf3cec76f81391b790b260c182c9178d47c627e91f0a627194489f52c38b4616fa48ac499262523d602992c28f8b4af464342df85be12d447080dd0bd2245216fc57d05be130c3e242df923a0b7c48382ef11e9245e78b8ec30272362247ac64b264a09a41a142df85be23d425d88ff122e0c2c82a42df85be31c2994c6270c714c9e28b8e50a28b0a348a253258b0215bc48c8f0512414c8e18c89028d5b00ec1b786ad01054c862d4919ea6370f441c450d1887a061c0bb9229263637dc03b90d123392b2e5658ad906ce2c5a98fc27d06854c761ea84689eaf042424c8f56a6374c6c98e85711a2d4c762b7931b887a16e298cc1390ffd493609d924ca62f22f4293904d0026043a8d3c64b234d47b602f91eca62b055c0ae818109bd4c4e0298dab071d4c4603e82310dc14c3e00980250221262608380f50bb11f7615390ec8f6f1edc4c480e301d21f724c4c84101c22622986c30b06322a1a1f7c42b07dd4c2e3c486a0a61305dc02581749b4f08847b940d381a6369a983c5931bad4c1668d81d925c14c0e06781589c8b012c7224f139e9a0ffc7064e3b9e9a3c4c0b28e3aa603184c8f0815f0c154bfe5948b31179227c297ec029045143ae01d816521d6054297dc14525ad27362c989cca5f30bc48e34da98b2236925b9cb791b522dca6d0c593039a368297bd1e105590e0e1c1849aa5eb495402882d8a5e7166412948bd804e00540874889917a038c0738888917b22f4070898c93074bcc45b80e113054bce07180e711014bc64a7893f088e2492977c8dd01c22702976c63506794bae76d8e93026e36e2974c18120cd4b9e328833ea5cb164c2cc846c8edb02fc815429f851206dc90d82210eda059c14f52e38b3e16fa970c5970a7d376e327913e98d70d841ed914e8fef0d846ed47f583ae043415647e7883e109c05c80968d231f9c3fa831306321fda1efc04518d500161fe84d302a21a4c348823d0cea0f7c0028082a5bf103c84080151c71379602792029bc7104c8994a15942a379412b82111bc513c628184f0a5bb10cc63352db806a0ecc03345c78b92171a960c40b08d91a861d880668cd7) (ReplayFast.packedGroup 6 0xc1a97cc1d325f14e361bc828f240545163089144a71711e426f84e5256a13f465a5389a46e0c9a9c3c11314294e161938340a7071c045325381814e0a0a9bfd1bf0221121e24384dea6fb074c6f9537b85c24de6139831ea6ef165c810537583aa070c01553738a3e14849015371997a4cc29b7c0f70935049e171831d024e0b329b6c8a70316063c42d4c37870e346a3b5c76b0a3e30da22bc46308ae02ca9b5cc7b08414d7682691be8f971ed441a807f0f954d3682691caa62744b4126530d8022026a982c479095d4c0632e843525b14bde0a9875aa3e312048f85271a04649c432e52d988f6195295ac6110c5a11ec30542c78c120b1c2575203821a480a956c0e103163982945cedb027236e2934c00d02f5496e1ed8d14a49f061c05952158646057a905c78f2462043a901c0f9005513d627a84df256a35341f68e38a3df03dc01551e381ee001a8f0c31d016547662418f82a3ab023c1c651d385ea0c7a8d7c3192319415e184925288ff4b4423f447788ee27ac5868a3d23a62b8c5f3c31920ae13a48d78be6a3a728f418c861709623bac57651af829619728cec651068111de23b8b0d13d628f418c861716fb43bc510c14b2416190a2f5c5a1099511de5868adb15ee27ac51e8ae30c2e0a2c23b85eb0a322c124eac9c71442275251fc03316f928864e3930d1441271e51f830b138e27b2817d34d205d466e86f8a3ca32b0bd467a514588f23e0a13ac2750165447e88f914507fa0fec71151459fb61004713511f9c523fac1ff8fdca1eb481c1a0457b8af62f72873d269071943560c184aea19f02ec03950a9a29205ea82ec17f0eb2144c20d8176a0374c3c156501984fa02ca003c00726b912260038488890f001c2435013800e447a4d5c007135511fe003847e837f001c0df4967800e259a4b9c00712e53d5e0038f569f97001c97b4f9b800e4c12069c00701a5176600385d89f07001c8cd4989800e26227acc00726013ace00390a89bcb001c6f24eaf800e493a72fc00721e9396e0038f829bb7001c8ea4d1b800e346a6eac00725b1352e003925a983b001c60e4d37800e480a68bc0071eb1314600391ee986f001c8a2479d800e47823cbc00723a5118600384608f1f001c8ec4453800e114a3c1c00723391e0600391948c53001c3144777800e314210fc007043d1ac600386b08503001c140476b800e40623b4c007203502ce00380b28057001c0154765800e404a3b1c56f104d1d761b5881c8eb349d428947498b323592399d0d502e91ca613987608e473f2c86c470d8c26405237bc599012a0942265d28b0b8111d62618824815f2b6c8d18af680bf063c411405d800e46ba02dc2f506750036003810723c5001e00684bb000e003426584e90eba017402f805b0c3612bc240875909d61daa02ec4bf001901661d78f9a801b11d4108805d00b21bdc02d800d04ca245a006cd1700b215c4006805b1dbd0036006847504fe02bc2db46f78e1a1bda38dc34706dd1c362608d1688eb11d41ea8d168a87165498944759a2e003423a87230a860b8439987290f2e1c6c61b85710f3a145c3a484b30f0639443bb8bdd1aa61c323a4c7970ae21e741b087568e5315e468b471b9a2e11d4006854305c21ccc82287228a87017402c82170af215c40d98797214a1e7223ac5790ae21e5c3ce800d05d6017402c8217036642921b6c64f19f90d8e2c88cfc863f19441a141e79baa0ab20f2c10b1baa341a072cd731b76140c6dc40df8b22376a056c22122b90066085849a801b1da4259876508ea1e043b481e70f1e1bdc3a480ad00ba0164006878301ce039406f872305b61ccc00c81e5026e35bc159831f1ae90796003805d00b601647578d4b03ca15e41e787971d660d8c86741e7897e1e72006c769097e00343b487650e921bdc00cc1910e5100363b484bf0f061d943a4876908ea017400c800d097e079c72d811505b61ccc188832e83cf1da425f87650e9211d402f805b003200340f38eb51cce045416d873305660cba0f3c769097e1d9423a8019001a150c1b6811505b6079c399436d86da1da423a82110af215fc1058e5f0f2e1c6c728876286db1da43b280070e92017c02c8019001a12fc25984b902221d7482e818f0dee1e0c0718d371cce15e41ea83cf0f2e39a4732836306da4c2a82ec769097e1c326eac6090935324e2cb8cfc8ed3001c3b4878f8c5611d23c0c0070ade15c43b4477387b632aa3b3c30b242a403a3b2c475000e130417d87688ec71ddc3b0c09525e51ca625c875c88eb11d43b0872909821bda23ac019001a04cc23a8763091604543c047638ec21ca4259878288eb1e0406e805b00b2017448b87630e521d243c780ad0f061d943ae81911d62439c2748c9308ea1dcc399832505664b323b2c4b90ec11d8e25987618e52345a3a6c10b0936182415547298e921ca402d805d000e0b3418480590aee16042b787610ec642940d9905d042d1ca62be87290b021d243a680070ece367c2d087648e9b16046ea47298b021ca23a4c749097e1d32864c0532191291e0fb92ac945f291c51784471475291e2218449148d4d669ac85bea6d32e341108a5e9c1b38340b381651cd1383650a81631c194d9e33c867f21794d965bb84eb171d4d8e03f8a14a6c308bc708535f81520c8a9aed013093547961b58408a23f))) (q (q (ReplayFast.packedGroup 6 0x4fa60e98582a6a70bac1548217051e07ba757c7071d5e46c423482eb26a60abc1558bd303a20e2423b879d27cf0e9437353538e0e184c9a98051054a07049f1c0d31f0603c426753538c3e0bac15482170c12156419d84cf027e12bc0c393e09d5f46c417593e717a6160c15781d10e0e07040fb82ab0522181c2fe82af096e351c757938b06761e74148935327c54f9e8d882eb27ce0a3c152821703de46c49f382eb021a1c1c3ce84690ace0e9423b84990dcd4f9e07c810d0e0e41ac8a28582a73f432c8d34ff78c3e17642af4e65a73e47b272ac0351f352086410882f09d6208a300c62d208617dc300850d20fe12bc90481769bf74674515938921990a062ea82811a99221e25188868f431e8401383f490c7218c1b48844800b031c002428189f213dc1404d278a9a127a42ecd2710ba0ebc1d98ff69a4f3fcc6df83b11fe11e566938795075e37ec50a8e6502ca3952733cd7123b200aa732ce65075e399a9f2c027071d4f8e2fe918f074a1d2c98253e1a4aa0c9a82ec18720b91e5e968810b0f2d4f7e6c9894aa7bb109c0458470a7b710b42384dcf912211a401383eb254e373a9eccb09159a111c5764dc3a28e09c26e0c82b103a111c411485d9b820eb46e14837a73e01ec1a78a4e906720dc42e844510654f5e1f680b2a7ab2f0c46d8a7525362e129e7d3cf1b114f4e09b8ed8a7a3447c5954d558dce11da57ecafd1aa9293e3ce8a4e906f110c22488368fd71fe43f59291105d19ae3358c8ca79f3e241d88f8c85df0bbc9e6c64b06854f2e029838ea7930e243735213a4263cda607c3b1181d097612e826504c63eda6c6cb5d06ca2caa071c0e31431016602c8d8c9307236c53a898317094f1e2498b5ca78b009c00a8110a787313c15753c18b2a0ddc8194f9da4ea0c9a7ccce3708c2166a6e8c42d2655364e49887711285363e1a9824c9b1b364c6c683ad1b1d016602c83b307623e6202cc0591f39372e018802f14292bf63778afc9b3b36746e885851b950cf6837833ca77f11242e2517fa21601cc08682ae94db194498f46e78dce45fc5368db8a77b12643cbc3750f2d4eee7f78feb0b0a3eba9dcc38108d14ede2ca8cfca76b181c1af53b38c0e148c2928a4fa4060aaa495ca4f044224aa9d8c8731746063446f4afd95fa2c2a9d7c22112614ea62218b2ca71b4cac1a1517fa2fe0eb46d949e9961627a451d870112394dbe4948b3f015a2932909c3b31e6140b615482ab00a240b28add32525213f4629e938d05513b0602988f5004e0442071cb5d160a038c4df8bae81c72f0c46d8b5d10de038c53a849325360d945c28b2b0c5a150a3fad15b09321fd20ecd15b03b237c69d482ae9aab355458346bd8c5a45e22aacd1b0f1e1df20e3c32b0d7a3b020decfa71fa216142aa8fd6809b4b3c1c0936e800f06f496783810b2a484c6f8804d000e071c04b80a701720fdc23951f388f647cc1a784e4a68b43042ec8dda9f970d4c37b4cc1a4a2330438c427b84f6026460541038b42161a079d2cf037a31fc07981031a35348e691870903b2456c154810126893ee603c807504a1348e0ec8599055a348c3038fb89a47076438482ad1f96181c691488d8b2601e403a888d049d38561348e14a75b346c9a5539786c2408a9b9c0a10505407e1c090228feb1c240ec87f5203e484c1c3879ca68b0ddc3ce47978f2e0aaa8f9c47b23e619723fbc7f723994c4628e8ec6a51f062c40952618e9a4b441bc88a4a48306f463f91ef821203dc68d49f797ba34dc4c3427b8b2609ec913824c8af715ec3b049f593ea27dc4fe934513e53dde5d68ba517922ec26e9c3471f35222603f8dd28fc31f844448844919f09dc2c988ce9bfb184c6d2401988fe0062469c597039e4b849208f770a3e04248f741c983a60722467c24d04a62af493048a998fe4b3c9b981bc902722a40c888d28feb1cdc46792e10c0e1fd23dac7b51bfa204c55147978c124e5a163c5fd058d07263cb92d10391056e0bf815aa333192c94749bd804e26f223ec47d233142e685c8b01008601140bd4f57892e3d5a985c43b0b652e060648b809f370ec49854cb1806632c2628c269262119562408654919f1c247cd48a598a24e523dac8a50f6a064446753ab888a40429d4c053189d1e5e9688796a583012c02292c1042d463e30f8607231e1e729d3c59903961c1484d828f274a313c049921ca74b08ac37b539d8c120a8c9ce5301a5b20fc4058811926010e460298390a7470da41b38830a4e302c493851578c261fd48ab4a4186d20d9c52040918122015a3fbc7f70e994e862308512a31f0e942af51438c5a450c2408f828c430a3431082db03da0b4c309812d231e1e029cfc1d100a60aba9ced199272d4e6e9018781055d4e5e147920307061e72921c5a12486170202ec2f10f3a017297bd2371bee3bb20eec0a525ed01766a5802500b9072608581e5093607740e4522b8a46488288dc4f3272d42be12190ae9fab074488d4f0b84e6474a778c5a11755393621885b49bd33c2c7e88db11faa3cbc74688fd89a648aa40dc81b11f928a67268a291bd23bc29b7c60526de346a9ccd39503a207043f65397a3e212048dc8eeca72b0aa415781070f391fb6006879d05551e1e3c387eca7270144015501b851e406a9c8c365092507260e48764a4b713a492d538f829a) (ReplayFast.packedGroup 6 0x49546aa84ce85db15f426741f195f62c0c6a18b0681c7017417580e3063e4b9c25e82ed0c060c9c15484f903e235343008cfe85db017407182eb25ce0c7c328913d0c264084140905d00ba0bac07184bd227a4e6453682ed004e120c059906b026213dc1d08e0a85db017417580e3097a12c489e939914da009c24180b3026213dc1d08d4d095e118475985f907124882071c2eb00ba038c30182ed0556042c2678d550551075e03d8075223e1d4a071c70701c6017488782ef01c507169ca81c503ae1fb2177c05d05d64e640e58273005247343c840e381c615dc0718bd300ba0bac071926101fa133a071c2eb01c60bbc327834285df017417587690556041c07a80e305fe0bbc42248639c7a10842cd48458c26160c8ec93988ed3038c02e82eb0ed203f40a4833b02520c9a3b4c76901c60bbc26748318c0e17f43049221095e089c0ba47918e6a133a3b4c28f052217f417f805d05d6042c3a688371cca05d490493050302419c66382eb05fe01743a68e65096a473430385fd0b6a291a071c20701c51d7e9658ed48a87150c4a04621940e297c5c6893d1de62e422a1c54314190fb6565876906ce0da422492eb1061038e13f80e2867b0d9c1b4892281c70bac02e82a905fe47348e39395055e133c1478229050a041c134856f04fa038c6e88e6507420d5425184ab0b6e30748d383090ebe1e4404d8d650c42218c19e844923790cf619e83ed0a8621b46ce87711ab22112436c86d17822e0c4a4c4eb1db9218e9df88631dba0cf41f6854306d2438a310c9490c4224f49b48fa89293252449e9369171a2e547d8494986d22934494912f16851e46210879112923cc48de88330a063b724a4d3bf07da2b2c2a189408f2310843c887690c4318843ab8b928f23108488f8b208ed30d9c1b48b1081c70bac02e82a90bfa47348e382af099e1824071475f95fa17044f48b028c432e543b8936e8a872ed49c18bac87db283450b877113f10cf64a4892f0ee22dea071d1a7179612bc0c3876880bb0bac02e865101c60cf407182eb0c0646da071c2eb00ba0c7c071805d05d612c425e8623051a495481681f105a5038e175805d063e09fc02e865105d60d0c103805d05d60c7c139805d097a01741f684b10ca2038c2a18f9d0a2613e49f040e380ba0bac18482a9050a12ec23b80e327be44bc529877114cd0fb617592e700bb0bac0f4805c841f088444e40df82be292c83781f1041d0176175805d0986186c25a80df24aa0a347e840df80ba15f402e861b01be0fb4479875f09fa1da21f6c2eb00ba12d426183ed0e9218846aa8df08c430bac02e83ed0c964e7c9c687070c360bbc8d3827d040e0c9c63282af055241d40c3860920f6108206fc56f00bb46c406f805d26fa160a06fc56d00ba0fb492c92550366188403a807b014202ac238842106c214c43cc405d80ba037c1f64781975244c45db470991ae2ddc533929b141d028e4c18a1880bb028c9a983ed0f22017417583a50e120abc15582910f011c2602e80a305d6153630982c900a20a940e0854d1ccd0b262ac82168147017416483ed05d6374438480a3055e0aac4a282911cca10841aa878081470fb4164805d1ba21c240518c868e13003c03a807b05fe108438486d4990f423c1398ed1190e074c0e886d5084222441384c87a11e0bac1548c871cca4daa051c2eb236e01741d282c90f3a3f54267405da3620b2438380a307da133c7ea805d27d2321a21fc43f0165321e17593c10b05028e2b682c907da0bac64381c103a23abc15586070f3a072c0d985670c3e081c52393bd26e24e2465e92ed01454ef68ff856707b613547039033a7aa2862757c613054a4f8a643c61f05d60abc15486090522133c0809121190e40cc19d4c8783fa37dc7fb4791a78e0bfa164c2c907da037c23c84b705d6184c38393bd09521e4407c93d11d5e26ac1528c86a7a30e949f553c78b323df2164c3ed01be0b249f48eaf9152160a164c4b707da0bac38393bd0f2203e408680df1d5e07f430f833b05924c14819c187064d3abe30f870708f212dc97b8ff687db0bac1f69255051a188c75784c3096a3f4681691a89d5f0fb48d8937d0b064df492a81b30c421e7c70387988ed30c9c8d343ed8ed20fb46aac20705dd1da617583ed236212d4261901b0aee1cd41398768981f2f1c25747698b3635921f6d1b11d5e35541f68769040e423c38382eb055e0aa47328583206618d432a833f0612108c99291c88ed33abc10384791aaa0fb48478eaf04e609f404e8707236211a41758613055217f4732930b24fa4f4499293bb1ece3ec4716823325e10fb61f68d551d5e09cc13e870704d246c41758613040e160c0fe82af05521da42fe8291051e49f426781011fa20d8469b8c0f27b217145844c0f85d60aa42fe84cf055e44846fb846901ba4c949e3870b2776303c6de4fd1855e1da415485fd22420a3c0808d4b0c0e3f449105121827e12ba7e8c435224213f46ea43ed9aaa3abc8d882eb08f212dc13e8707040e160c15782a91fa204342fe86070f3a48843d083ed11e602cc27e93049aab3abc8d882eb1aaa1c1c1d293eb040e07f498582af0552463c08084cea7d74ecc7638291051e4e6a6aad1b127d611a41758567071235529f5ceaf040e0bac8d88469055e12642b38d549d5f46c47579353a6a6)) (q (ReplayFast.packedGroup 6 0x7bc175cafd13aa3f5a0f7c3210ea61da41b0853102df1ed417f854282bb133c2bb82ed001a0c841c4809f02ba0fb419e415d88d200341909209095604c43a9923713aa15bc6f38afd11423d02069c0df01a601141068c4e81a7037c98784cf0c3615dc176800d0642057419e816f03a204440698027071e07bc768809720ea02e490a8f590dce153482641ef8c26003426785770222186c0f7937f0ade41320b7c00d05da133c2bb815d067a4c3c114861b055237c46278609002a012c0b782eb087e12bc63d8dd1059110fe3b68734867b0c844ea92cd0fd620ac41485a1105d0bae2b7893c82df0bb4267832108d220740b7869110663da47178fb51fe61f2c119833c82df11a440e86e71c320c84966911f11e2202c2b789bf10362c5c8d08b1482bb4c3c006902d178e0a94052843e81bf00340ae816f03820744527802701be0aac23e8285013e15f424b82eb228e04c48b780bd08c10bae00681d103a6070410682eb22dd125e34887d1101244bc43742eb804e06cc90484a70f29037e0b781c103a2293c01381d302ba126406f90bd013e025c140859108c6107c4fc90430dcd037e0ae800d0c26037c96b8bf503df0c8440292791202223c0b2818881bf05bc0e081d1149e083424c82a503a6184c4fc86e706aa0d6406f849e82df0034190815d055e0aa406e810d09320a3c3ce857d05d611848a480bd232205bc2b68f5d03de3e141328fd685d70aa42fe857d055e12642ba828f0c0e180c24b80dd001a184c5fa82eb1da237e410b42eb88ee0c848c8816f142e4b3442e883910e621941d284a3110e32943e0415d93d208344f481c103a2293c013876503a600343f682eb08fa45bc04f815d204634dc93742eb93d2074c3b5861f05d51dae4f482a503a607040e8876505d6184c9d9876a8fdb293c01381b30642184c09884b50fda12b444890750ca63184152815f10c618e24f4c2a90c06184c30485fd24fa181c157810d01ba003419089e908c2452405e80bb197a2c0c63f85670aee4c940b790011f6e32bc978416f901647140b74b03997a29b4175405f80be2032536c201231d27a61578499055218242fe828f0e6e4e6c303800d064227a463f85670aee11a42d89325142e29b44ea93d91fa529b61908edf0d2220cc8004a1791e612ac3d0835e93d327a44fcc4b508ed27a615782a9093227a417582a90c0e180c304800d0c260b242b7835f0dce194c8da846893d3182424c860713f227a417549f988d237441f3932a93d312649f3493d8842423c373481d88d20c844ea92cd103a207c6e0882506d63fca436c1cb0ada233a418c61308c2452405d824487db11a48b7869110663fcc71783ed0f951eee9098d728f570294141415d8d220c840ae858f1bce1eac3d687bb106640423f6ca4f08fa027c23480270262482462b80a522fe1e562558321096a11dc3a98d371bd21da63a983610a6223c23a9c3210f2a062442e4707a6da2052229c283253d10fe141873485ff3c9c7a085bd1e7d0bae25a8582858311a43734281a3fe0b04015400d801a130402e423b97160a045b2400d84760032140d23911bd08ee25c805c801b01742bf82eb001a0aac148870703960b6417f81d10f3a074c02e839f04760a0421f8131079e20c221fc5fd0c12061c86a428185d63e84383423b8b0212cc1cf86070c1206cc1408309162615c4300932526aa0f3c91083db0ea647fc270823b09d219148f342818b0215c430093250b8209a419d400da362017438381c1001a0a0407a87ed0ae2072c18e86230216160415281d305d621b48d4830900ba184c25384ab23b6390429385b1198a008c90387692096114c21f476993064c943b4935490db16c410390b08fdb00343118707054a0bac0fb82ce8503003438382a505d6188c4368fd0801b46c449e87ed001a47c417582808ed31da48c387808ed31da459544d58b3e3bc2006c70703a2072c17f81c101a624f4006805d073e27a43f681d303660bac19d8bcb2196135439684af0bf227e226ac4bf07b6135470390a5177128365a38b23171e4c9c5cb49f9879e48824facbcb21961cb425749e98ae2017211dc23b177a2edc5b29327166108ee6a1823a93072cb45d98bbb264e2d8211dcb29047623620b7c8df276205bc598494986d62d824a0c9f51682463459a493d8fda0bac1a1870703a621b40e881110c5e184c49e8e57094a4dfc38381d300ba15c4826493d8686192c0d990331247381c384486d896601723f6c2070e0d1f1e8f893d718391f0e5bf913516ad1f065bf886912922e5a384c709176d1e4646e8b61170e48e4438476b83d2182a1f3c3e706bd1c1e02e83d90e0d1da65ae8bb9264e2eba3a9d03320fa1352383c05d0afe017417582a924aa0a3c38382170ae207ba383d25500ba09cc2b882690b024c942e08601929e2efc53c8a1d0e022f122c7c7c10f861f243e391af0fa5120e1e284ae88c3442c0398045055d0176175805c85df163c29f424586a6092a02ec05d048a083492a4281864e0cea122c05d041a0174157804504260cec19380a501c70514039405d8c260bac02e80e324aa4bd4177913d0ca20c7c973831d048a18c461980b7215e02cc23084f71a990916973831d063e44f416c80f524aa184c810876b0502091453680b309ee3e646a642ef81c60174175905b05ba) (q (ReplayFast.packedGroup 6 0x89c2be8496844f003400b84ff213e17f407e910f25f201ec9cc834f06b6005419084c108ee47dc113885d210205ea113d22d028205cc11384ae8a5b11a423b820d0dcd122600a802900f612241f944ff89fe15fc2b885b089ff005c03d9399069e1d3426782ed092f15bc2d842df96c635745af40a395e22bd457c89e3179229fa034cad715b22b7453e8bc913c1005e00b80a300d20b7c0e58d230b2e041484d828f0455123e6e28ff907623ffa13dcdc71fea0ecc8004069802e130c03441b996c216845b24069802e12f40344105a5660932034c0a30e0a005c0e5806904ee244487d8145042d01a605180692136180c00686530e1901a600b80a30396041484d828f045a003419082df02660a6413d91f7091e0eac0388497264a16c47b58dc7006601a43328661037232340cf8f97157a3eda24bc017001a0c8405181cb020a426c14782df04f647dc2b8848f871211dc234848f087f108c21f8b4e891f3fcc80488af1e790cf68fb80f083e3381c298852d03e20da428b8b5285ff4c948fb810120da2f0c5b28e4916610bae52a89d7061e0c4c4e440a3802e12f405142df83a24462140c5b115fa0b7c7b58fb7046638c20f7c9d511e207bc40d41d98a562b2c6a181d91ca2227a051c0a30986005a080d325177a2adc6cf8a1281e3299c5078baf05160bfa051c017098204040e881d3038206cc00682eb002e11dc8fb80f101460a048ff801f1a95028e05187091a5e2d1c5b289fb167646bc52940f1801a0bac08081b303a611dc8fb80f1067a1e045d7433d884642943ba8bb881e315b4006810103a611dc17581d1038206cc190801723ee1804114848f067a0aac07882811246028a19ed1f7050a0a4419e448f871211a48048ff31f6a3634211892b087f0d941b48b2688470d9c1b48b1885931c7411087448203005c260810082d71c045d7410185520a3c1428017055e0404078800d05d60b242ba847723ee0cf40b542ff94ce44bc4a141bd837a24c20b5c01705d6003415782a90c12180c164857508ee47dc0a2828501ba0c84309838905fe05ac0a59041084505ae1818a63113a05ac516442397ea217217fc00d055e0bac16491f701ba108c051856d239216a43e142c9802e0abc0a282a9051e17f4304810101e2003419091f70592180421f82810ace4f0417f9053224110fe2348fd307db40249ec42c9802e0bac15780f102020aa4147800d23ee0a14190847705920cf6140830ba0661c246c9877103790b26157814505520a3c080800d071211a442e8583074a0b249b98d4a85d712dc00b406d90de202443887d1215621ca00bc0170972005c2c0806c8583179428b848f03b325045ac406f831a062c554406d80de07440e981cb00da005c0068571041a06cc16081d90a5a145c43441d98d220762160c32105820aac8b78291241204c4052809714461c5c0c442c1854a40b4175406f802e160403693c3055e012c80d806f1b4200342b8830b0c260aa42fe8609055e01b49e1804b002e406c0378603048a09a42c08da1001a194c2bc8571058245a450689830b8a111c97f8a8c8583003400b806d055e037480d93c300de012c6d085710b0247dc3c8823b1a861f0a0ecc32103b101be037800d0ae216042bf82c1178e0bac185c8690fe620644398bc910e10bfe81f845285d70c848fb92cc8583029422941d98f6a3cba06fc85f031e2062036c4b3002f005c230806d01be08349e1411195fa3f5a06cc35f0bb2160a00bc0170222003c00f800d06421e6c06c41bd96ba44bc529411181be044400b84bb0e0a072c6f8909b0c060764436800d002e06f4386847723ee0c840b792cd094e1d645e341bd88ee0c8428881bd08ee12ac3734111802e12ec08882ab05220abc0e081d10056181c2fe86030c12074c06f8017001a184c23b82eb095604c416083891b5248dc52342eb85560a148b7849685834824255813122ea0d7c05280970ea638dc20687a08223044425d801683df145c2958ca506d229044f7830b151104460068321022215d42b385b102bb47dc9928fd68223037c760800d08ee037c190801702ba04440ded1f7259a05be43788470ee22192088d30f001a0c84904902d094e2f1c06688f3054a384c05280b10f5604441148453042e005489391f7037a40ca0aec0df08ee0574006847701ba0c848fb92cd108e4e4441c415d801a0c84309902d09562f1c30191f710ba2fd493a40df8962005a069c3af1e65005e00680d301424d7c23080d9002e1d3c05580a909fe037c9668edd0e4e1cfc39e874681bf1b8c37886fb0dca46bc37640d98e9e01d403b916f0d22379c36e40d381a61c140e580d9189e012c84d86030c1217f4418886d274e11a40ec8df1001a0c84267856f01be0cf43738395211e4b04134815d0d2220cc79f85c519ad057619092cd223e23c440d89bf0a2e29542a38b1681bf12ac2d8846906421b9c17540d981a61c1484d828f2406180c0e586090bfa20c443687f5093212d484d8603001a11dc32985830e1a0e9416040d381be034c15782ab041a074414881c103660bb42678577001a0c840ae80d9050207bc04b8945014a32f405c813122de0cf4348816f137e381c42141ef85da0bfc8b78131112207ba17fc3210d22163c6f387bf0f721ea438087a683df0bb42678321095604c491b87ab0ade) (ReplayFast.packedGroup 6 0x36a46d281bb050a0c8419e81bd0afe0aa430486130c0617f493e857d239a0e248d18fb30ba609547e240d39ae6034c79840d980d212ec06c85b1001a0c840ae41c181360294833416b8b6a05aa06cc01701b20aac07a82a903a207042b38069097600342b8820d03c2008c11341e1864221140ecd1f71009036603484bd00d212ec2b3857108ee005c25880d927321e7c3c287710f31036606c800d00d212ec2b3857108ee005c2588291051e181c14286090642187c0118015074a3fdc5368a4703c20abc06e81d9274a47dc16f81ef095e4b3427487f310de3dbc43841efa3ee0b7c190811b2412315c0bb828124420d8420c81ef056e123a16fcbc314f644bc4a842b78c7647dc15b854c85030d3c96f885c83b312ec23b83890dce143493a8c0e81b315c42b3861f00d2005c2a9828101b212f488d40d9897a005401184bb0522180c304861f0962076416f84af0a1e13e489f906702ee107420a80d885bf0a4491b813085030a3c9cc800f044f01d468b41d987120d7421b83f280d3005c034852c82d701e4190879f0e3a1d143d287a323ee42aa088ca8d13e2249473f8b2a814748b40bd406980d2089c0068321002e184c2bf857d0ada15d423b80a3022207642c882df06c20d3c1a6816b02be2fd4212808b05d607bc1408757128e2ee45de870114250bae10691c700150b7e03481d90b22005c0148111001a089c2bf8229014615d42be84770ada0c84309874d02d60b7c175836919f62fd420f83551fe221740e4854504023e4a175cb5d16ae16a45b242df9fea3edc1b481f083b3005c0348111001a089c2bf80a30aea15f423b856d0642184c0ec834d0712057c8e68bf5041a07bc3fb8bb7175216a45d74281a3a229ea0f7cffb20020ec46e341d98e9a05ac211875703931dbc5dc41118ada13fa051c00d0afa47da034c069002e00a411381ef25fa0444006832103920dc41bb80a3044e01a400b81c902220dc43cb81d9001a0c847eb8afd137e0b020e4c1d900d2005c014822703de0444006832103920eac2c0839f264a3fec97e8fb723ce0fe41408ffd181a13448e4428187d647220f8cb5d275e294a0e4c01700d200a411381ef25fa04440068321039215dc0f880a38a86188405184490b7e13545568f77141507c60ec800d06423f340ec822700d2005c01481ef022207243a692fd05be0a040d981f085030034190801703de0abc8e382810116452422942df8e9a003419083691fae0b0616f8d7b16b50766088800d23ee15dc160836103b10b06006801723ee16044ea857711e204443a682eb06d207620f7c1cb274907664788757103504461d2800d002e089c034856f23ee159c2b88477064204443cb85710ade005401380231fee133c0fb91c68223148c9108571002a009c0118dcf10ba08047fb406980d20e7c00b822700d20d343a683a5001a0c841ab81c90aee0d6c0f78111092e057c88781cb213617f441887050aee1d3423484a309be076457c8ae715e62b1457a8f4715bd076606e827b16e644d45a58b510b462d32088c00d002e01a41ab834d0e9a089c24b83a5039215dc1ad910f0e0a0374190815f0396426c2fe883103de0c8425184df022211a4190827b137e0b040ec82de86b7005c03483a5001a07242bb859b0642057c309932885ff3a6c69f83b31d3101a60068227064201a42c0857102b901a6006832102be089c00b861306b607242bb80690712042c313870522a901a617f835d213601a21aec609276901a600b822706b6072431386250e9a15dc234800d004e00a419086130452166c84681ef00d2217410686ff08c101a6190846915fa0d748008ff51f6e01a40518e9d07f628c448941c98b06072497c84ce86b715bc291858f0ace0e242e381f723990bfe17f858106b50d764ea85c886b70bfc2bb8017069e1d341ad800d06ba426c0e58705221e180c2fe883108d20d6c1a787a123e22f1c373881c8b930c8457e8069014641f47fa836b15910d7617f85770b3600a4234856f002e0d3c3a6835b001a009c19086130c4a189c84683f303de1184053885d08a606cc0f880a285ff0d3c1ae8017044e17242bc800d23ee1d341a283210ae24c947fd8ff505fe072c7b5804107b24c746e38f9b20010bfe8fb82ff01e1172600691f7064211a42c793251ff640047fa83ad27b1171e00a802700463fda230c017041a471c23080a5207e3bb22c7c74d0ace187c52391c7099d089e00b82270a5b44f49cc4227844e10ec1d285b889ff072c887857f119d125e03d83552731089e0068321044e057c24b85910a5905ae5338bb7141e05ac4a14497892e003419084ff02be005c1138653227e16c42c7841d0b8e03f40bd45c7802e089c3cb913d27320dc4267458f802e44f4915939889ff089c27f857d002e089c27f86130b1e427c30185c68b1f005c113807b27320d3c3a684ff0afe133a296c5c9227d13fe00b807b27320fac01385b1246e14b42b7800d064247dc32984ff227d14b6833917089ff180c402820d0551089e113857d092e089a1afc0a70b6d089e00682270642057c30985c6844f089c2608017044e471c97c852d096e0e22113c227002e44f49cc84ff2136072c3048607239a0d7c1e784ce8a9b124c4fd44ff801a0c840af86130b8e16c42b8800d0ca60c840af80170c26133c0e49154844f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41490e454d83da149a2a1c835107e0d9441242a9a7460aa2296c0230f8d07ee19180b1064207b42dc908b03f642740f4450f80a24b02286c435205d13fe07b8f56892f00345ed448f86524db2243c63520b911fe0b087d885ff05ec067920683cb11ec26282db03ca0bfa230c95502ed114e2d0935888530f6c67744238b46454a1cfc36b06ce2b720ebc6e703ad0b1e2ac82c686bb34dc2434105809604121adc5ff0a7d0b8e171834286af18148f7849a867b0e1c1bc8554861704240bd4301a37e1c7a17fc2db20450bce733802b0c120e9425742f184e642c2175c0a527090b7e05d825285b722f498042cf86122fc215bd0ad0d450abe0a184ae820b08ac08242ad8c9a4232148c35104750a3e42a83dd107109ee5938b7707ba2eba11dd0351929089e06e8007a03e001a00cc17b003205d200bc04f2439003600b8df303ee005c311828d05b6003416782d3025e0c8a0fac013012d041e0fa810700e5079e050807283cb0364935926e815f10fc05741e1920a2eda0ecc9491659074e23c84b325750746723916c8397252c3b789428383141c591415d90663702086c0330d41041e8f582ce820302f410b40f58a2e1522048c3471ca90066027815c802f00642ba800d002e024417991f6812303d400683210032005c048859302010246006801705e6089c00b82f30122043408388f8821b0434048410784d60cb2080c6571bf9024600c801705e600344ef8a2d0516040404889108203003400b82f31562243c5168ac100322aec28c82210b1216a42b68ab681eb005c179800d23ee006407a89110432005c179800d0202298c504900f1551040600b82f3003203d44888219001a0bc4080810714f6403c50f4107a0aa04343f9410193be2b0477c8a2c81eb005c179800d23ee005c179800d00320bc42b6810114c628245548b8f172e03d449f4101820e04048cb810d8c2e190412d832c820f277c5608a2d0c2e3bac5be8aa08203277c3f99055141101be037810103222352080c81900de22aa078ca85161a1c4c4f5401981e2005c179800d00322afc5e28a1d264a367a00cc00d002e0bcc00c81d301e204042cb8107001a005c17991f7021904068fb8101044d06f610c8f7282df2c1456683dd15c505ae10c919e821b03c4080cd43020103c62b380188123086418040198122003400b82f3264a0c848fb85b1003203c40e58f6b045a0eac14c81ff042a3e5c6e380330cd6019a083ca7b15824a3450f40f1a3ee44148fb810d01e2350c4a78abf143a29e407ac767214903c655b8bbb142646944a340918ae2006600b82f30032160a036c4991d81006600b8215003101a625883888033006403480f1002e0bc4108820b03fe01b415684b10712181c2fe913b174247b42af923722361cca036c6130546042c08380f52796008c90691d8803303c4006801700da072c00c82f3042207fc3b0832108ee47dc21f8f9304ae3f12036c0f100d205ac0068019002e0bc41798613041607fc156860300da38dc0bd841b0b3501b630982ad0c12180c2fe927d23ee11dc190913b10ba154c036816f0122463a0b7d1f708ee0c8421f81bc82d703c407a8107002e0a8c00682f300d2184c0ff816f064205ac8fb8805131238dc30f91431a4e166c20d81770abe48dc833416f8546184c190847723ee20140e0410d928604345588a0f06262eda086cbb322062ac2078c0f1096201a2078c00d002e0bcc10581d108ee0c8403482f123ee20141568609050a03c40b7810d087e0e240dece991b7e04ec79e410d8a22184c0f0870d061503c6006801705e60bc4034820b03fe0744156860708ee03c46cb859d021a45d491b8cb4821b47dc0de81d9021906f64328b4f16ee48e446b40f1802e003417982f1041607441568291051e0a1423b91f70aa612ac1d281bd07122e2402780f10b3248720dec47723ee0c8413d82ff01f203c40de843f1b7e04dc77041bd8b321c0c2148093005503c60de89bf01e107660ec823a83a3005c034800d05e60bc425881d083c338dc286840d09bd074615186131d820c8423b91f7100a349c42e85111c6e05bc0e89275087e2f1c6df8f3d02723b820e8c70d081a19540e88709061640cc11d83690bc606e432041d98c8226fc30b89fa821b21cc7d687f281f321bc43885a110e501a600b82f300d2160a06fc0df0f7901a600b8215002e0bcc00682f1041601a42678653064203e40ec870c81f305ac9ce82ad08f20c8430982a301f204340b591f7100a3e0a034c01705e60bc4267801703fe082c178873700d2078408581e525a211fc68385fd0c0e079c8f682ab811e05ea0f3d2f70abd0786034801704160bcc006832108ee47dc39b846908f20aac0f3836101b20782155c61f100a184c15191570383349c42e4069802e082c00682f300d2341c30186130ca64552034c6530b36375c23b903303821dbc1b380688553207c3ae8824850321bc3b78864844f25445e18a7b158239fc50f41efa412129c32e416b815605aa0f0d26f03a340cc3b7870883832c9c5d9894327562ac2088ce03084d0366777926524e21dea034c1111491005e06c857f001a01a430980d90642005c0af8da8802f003403484bb002e074c23b91f709620c841c4843f1f9905760e0817a802f005c03480d90c9a0aa43018deb239a15f4006861323ee) (ReplayFast.packedGroup 6 0xa2c8978319177907261b1894714de15140e482dd136e0a2414e80dd02ea052c90d8bb886c729bc2a281c905ba26dc14482731e12495c0a583090605072622681c90e3229ba16cc2e1214107265de80dd05b24a545ab854509662bfc35b8b9703922dfc43484eb0a0e141409a8443089205ec0ba8b2917764524771864f11ee0d8a0e4c6b7172e037416c929516ae408c1b081c916521cd403e84b3239e2bfa39ac0dd02f615120e4c0dd05b24a545ab902306c20e040e48ba88d6f037416c929509622d5a2a2c00d136e29bc14488d9053a1cd407085448cab16c47d84545896e21a2226c00d136d10f625f805c8873159c2d842378a7a0e2210dc00d01fd06d633a8c2b032606d410d826b046d0e661a483ff21e246240414317816211ac0dd9274843f10bc927414f828a049e24c922281f7004c94040ef842609f4077818509460bd413f827d01f60eac0a786e704e60c5c09391331e56087a093c0fb05ea09fc13e83ab029e4abc07786e703d2049c19b841d02ee195403b8c1c843f0e242bb8567264903be13f82f501f60eac0a780ef087210f410f8267062d087e10f80ef08720bd413f80fb0756053c3d38fd2843f03bc17a843d1b7a099413381fd1b1503be13f827d05ea03ec1d5814f067e4b9c6ea81812612192c0ba80ef0152128c0fe821f246e0c5e7f78dbd07623fa210fc59d1fee4c920a7c42f029e4b9c99540fb85ea09f413f80fb029e4b9c260902a829f44f410f40fb829e03ec17a82131ae5053e07d82f5029e084c2518db485671b64868414f81f60bd413f8df7029e084c6de854503fa36220a7c14f0266058419483990d6e1a6c0c941858eee01d4868414f81f6049c17a8c7281f7129c17a80610292049c099816104fa01ac33290c5030a0c5c07d807702e21ddc1598f35029e440479b414f84ca07f470040fb82ee0c5c0c2813300d6198c851814f024e09f403a90190eee10e407d8efd0d4a3ada07dc27305ea01840a480fb04fa026c099806b0cda1abc33186bb21223ccc79d83f906960e641f0859f0b0a11348418f22862f04cc03586690d360584194819285f316ac1f042b39e9e383c01790f91ea50616099816106520bd40a7827d25ce375421e82b303fa20d20a7c12705ea04cc0b083290162061c0c08185094601ac334869b03263cbc194806b0cd21a6c0c98663212209fc0a78eb71d6a099c1cc8a711d75053e194806b0cd21a6c0c986630d16428c77a9085062e053a159c06b0cd21a6c0c982631e5d049e17a827304fa09fc03d84352032061c0c0818525ce0be40bb8de308de210c10381fd024e1304159483580d619a434d81931e32099c79042b3908a128c41a82b304c63b0a159c2b31f123c5c0008f8c906b3d7c019883485670acc4f5484580c2128c02cc05904c62172421c2130652058417a807b086a40640c38181030a07f40998d511086358c1318d5e9087225c0c98d7504c635ba0f5c02b0f1e07aa41acfcf1f9a374c7e94779a23e1de2399c73311d920ae7b38fc3046a38b23b4cb090ed228ec261882b00ba25d441a87188ed312ec57584c310562a0c0c88769065d20fe18491988ed328ec2bb8af516160c3c541805d12ea130c41584b515b2039c89c8dc909262b8448e8769159520d607384b515b120ce8838afe906303840c6905e83cf003c0f348259116437c44e481f961a2a141878a3c85a3035425741f98bf2181c0fc82d0903b4c8c47c481b9b96018a409c87306322022405caff161a16a458247f798e2488a3fac17b02ee033c933448f8266229c247818d15491fb6409818d251e2a9a00bc055002d1fae03a807b08491fa66db8dbb09a635823ecc1a1001a077a3e5c5a10bc2191426992508f8f167c26547c39b5a45023dfc1b70f7d1f060db8c548f7f00344ab47b98fa2088440447a9880240a45e747a787623f3a3d0c3fb21b51e7685190910fd2047a3cdc01127c91e5e7348d7d026e3ae23caca85116220b495689768f2322f490545b7886216da3c2c295209d1e0651f8c3e8ef74a643e8427184e2157a3bac7e10fca168c3db42c985921e7a3b5d0c310e10f9e7068eff1c1a37fc72c43a387460f9a3b4c62d0e911d9629a91ca8ebb0d7c2384759837e092a384c6230e1118863258620813b02743e8405b8ca218fc32084e90612144c02d8441226d027641c8113252e02749b187bc8ea72f0c8f3919f1779115e22b84248e9b30dc1ab47478a6a0d5a39fc1df24ba3a921c2c377070a1e3a39ec5a317611cde46d80e916b91cd65ab80e911b11cce49880e910f91c9e2d091528b0f1dbc6358586811b02340604111822211a2391c4a105951c4e43e80e10fa11c367e489768e130a549184705927e1f440c6887c8e070424864849a863b0c7419f46ff852a033437646fb86be0a0a1f6c3ed173e4ea458446f188924b0a376c1ed1d091b9602881de8dc735dc07f46ab8d561c6a36ec07900ea093a185c08f06151a866fb8a468047003c011838f24691a4605885b88cd7381c07f466180f2230232bc24d21f6085a302c095201a18140bb465582f605dc07792068c9b0c9c19f463b86be4cc22f2c5e500e518861398d028c0b033c91146018416355a2f2c0bd20c1174e391871883c72fac9358de4827b04f40f181748b93187c257860503fe365a2e3c14d1acd163e5f5925c820b)) (q (ReplayFast.packedGroup 6 0xb4c305853913f230e2228c3bd1c2e064c7c4810d1b12114424481191f1a13a42de90790cda1abc283844a89130fe408683bd1c2e04647c683fd1f1610049328f8688a3362408c83971f190ef608c8f8d021a064c7c480b51b123c5c1cbc4a700023b0a0c9c4a3021b043408c8f8d1f1e056e2818f16821b3e3c0ad8f89021a385c78b81930b7a06846c480bb1efe09547bd83970d8e1b1485b90c5077a492c7c543bd82323e341cd86eb212a3d521cdc3f908022c941a78f86872f16f408c8f8d014e326c225845107f20ff42dd83bd1f15068608c8f8d0b7a029c0d086c70d9e112c1fc83fd08023e2c7c38ddf1c95068603085bd02323e3405280a11936327485b90d724ee04cc48b813b0ee239d4066862309422ae41cb8f87068a12644d587f6832704647c685bd1f2206847c5834b07fa112c36386c50326300417c41a19f223c5c2de81191f1a068489286c70d86064c36685af09e1068608c8f8d0b7a029c2d285a70f523e1c0c986c70d9e112c27783f909a2392a0c9c5bd216e0e6a086c15b1f12064c7c580b51b1204647c685bd034204347c341a1806a2f5a086c0b71efe1fb40278f8b016a04647c681a1021a0fc6120853d0fb104366c4810d1ea906861a585bd0f11064e05b8f7f02323e342de81930cc619b484886af0342112c9ad834507f22c947c843bd91722c943a88551091106862de8396832702dc7bf80a704aa3dec0c983f1005208aa0c9c0b51b1204641de8f8c82b704647c68f8f02b63e2c1aa81a11c2e02d405b8d891efe096c0c98f910d8e2c9486b83bd882621120d0c1a10ce619dc86b86af03263dfc05d83bd1b1106867c7815b1f160d54050855b1b1202ec7bf8f1704b609547c88f7b164a0fe482186eb17c23d5473a8e5703424e4a2adc15b1f1604647c685bd077a198c33686cd0d5e4a4a1dec0610b7a0ef20adc5bd10861b1c36290d7180243140ad8f7f016e02ec70b8d89077b20d493b415b8b7a04647c68c9b193a096412d82551f0a3e447bd885d1c2e0ff43758f550342056c7c3805520f236241de87cb1e2d056e2e78c1f09a2134c0b0815b1e050ef605380a1069a0ef401583a9207a156c8df485d816a36247c881191f1a0eec422d2db1f0d210e2de81191f1a112c1fe83fb1c2e3e1c05b8f7f04b6210a0c9c5bd02323e34228935b0b76064c7c8484387763e422dec843014e43dc42181191f1a029c64d8c9d1f2221147c785bd1f0e319c1a68d2709563b0c42e88631efe02dc70b8f17122e140c2ee8e7500a621b443445dd82d2177491f486d814a02843c7832690d3099c7c24863a44e1fb242ec0bb0f4d16f64228f8f02323e341d98d89017602d47bf8e171e2e16f420081af0a0629da422c4a310870eac08c8f8d279e3e2405d83ad1efe3e1c3d7c01b09b7096c7c8401b81763dfc08c8f8d1e2e02d470b801b0cde09647c286770d5e1aec2d987af1f1e136c7c58d4109a21d2c6fb8501107b16ec22744db81763dfc64d8c9d09b61fb612a8f7a8f5f02ec7bf80b51c2e04647c68f17003616cc33b86af0a06113c2dd8cbc89b7489c26d854b1eb916ce08c8f8d014e0fe41fe8f491f15006e02481af07f20ff47c5834f00360e2c24c8e74835f1bac1068f5480371fb400d853d1ea9046605c80bd1c2e36240d786a30f5e3e4405e8d891e2e02e470b80bf1efe029c33290c50232210c73a883d0b9616ca41ec3ab1b1200bc387849900a6096412a8f851ef620f47aa86eb0ff60fe40b08165208e4454781483d846e14f41fc87d9045a02120c9c55306bd04660c981191f15064e3d78f91107a0efc53441199e2e02fc7bf80b91c2e02f46c481af108639d441e83bf0cd21a6c33290c5014a21140c9816102ca04647814845817e3dfc12c8e75035e02f46c480b91c2e09ac13683d319a61da48288f870926119c24c8ad2908719948628169003630ac4c58f55045a33e47bd483d9f121ebc7c8866321220e5c626924b068a3e1c7c5840b164906be05e8d890172385c0178f17017e3dfc05280a119363274099891702761dc473a80cd09563e2441e80670cc6424412c8255189a0e5c7c28f7b1f0e0d1439181af00a600aa41ec0bd1b123c5c48b8133027639d425580cd0e1e12640069222906b12ac48b47ed871a23d41fc87cb97c239d23d7c0bf0f4f096c7bf47719e2e362448b813b178e39d2383c83d031e1eba2c3c5190b0d1ac62b78b4085e315bc2be91990b620bc20bcc179043236b22fdc7ed19ad123e24787068a8b0c3c3e545118ace15d42d8815f03f7180c2fb82f121620c8c19081fb042243f20a9c60f012a054c902901482a715142ba900d1952033c28881530c5e183c240835282a732a403b85fb039e1d843b881530d620fa413a46b1930e1ac426f47718aea1514654900d019e144683380a5016236444c38511130e453c1bd84708a1318f428447358ca64d0a226c44d14dd1ade86f81b3065a2fc4134821924bd16e66d7900c8a8b073c37b444d977a11340e48ab7061e174c46c81c919822ada1b1c36922ed072653781c9177615d41b141c98b7607221b1c1c917720d8c5ab857f17521dc457f436386c607260e48a1322b62ef21b1c1c906c609e42c985b90a8a2e5a2dcc6112042057c86585b9216115160e48a1306c62ef418c8617230a3bac5bf4363928e07245098bb914de) (ReplayFast.packedGroup 6 0x3dfc0d68c1687972b6c4bb8d4f116103f607e805d150a2bb466788b0877b03440108f87193632741628bf51f190e6e0c991251f1d03460108f870012133c0a28d89006a3c5c09f8ec301ba00e41cc80650cc6428c88e800d01a10e660108f8700360b1438793db1f1903467278976804300847c480090036048c6c480d107120e6409f8f171d8600040cb8f8c8733002400d812301a20e2401c84cf0ae611a40b2c15d1f19048e0a2800a81a303440108f89001232746c481651f1a105c1cd8c611d86362401c84191c2e102c7c5834b07f20e641ce86a30cc6428c35d812307c2186428d85ab0a910e6e2618627227e488a1cccd89005e00e44cb416580423e2401c83b11e2e064c0008f8f1d86140c09f882281a3033476180cf1e0600e43528681218a002482383f90f3600847c480d1099e051478b8d8900023e3420c8c991c2d034664d8c9d0c3614d48df402180a6002464d8c9d0daa0d341c583f902ca3c0c0108399004a03440668ec3073614746b8439b869a00e484791f917aa3e2c7c786a509a61a0460083e304561c2a1ccc00d022d00860048053069a0e2c36a83990042007c964856120a50e661cc800900a61b5429a8c9b193a12a48df43998012014c36a834d114a00ac68d811502ca3c0c01c801b193632741ef813f1b123b0c5c0836f0346127a1b7c669007206be3438f5482cb002402986d500ee033c68d834d071616540b281710ace4afa0b2c0530daa0d341c58595001a1c7a08fcab9007610043554009896605947c68009096a12dc0d74009896e05947c684991f0e0b142458039003648ec6c480350d06198c33290a30d3e1c6c1b78f89001212ac08f8ec2858b006c1d683b31f120f7c6c441af89323e1c01c84011c2e45246c483b31059059601c801b035e059416284b317ee475c7c78d15206e1c3c25b88208657492c7c442c5835e006c21584b308d505961e581af193632740b241af87f2122c24c8f87206e362400d8c9b193a3c5c16281af0e1e10b48b142c5806a00e403286630cca428c34f871b06de3e2400484ab0aba3b0a0d7c03500720eac1df80651f12199434f871a835b08b411882351ef633e47aa41978aea11a20b2cbf508d104662588112821b0f648a4403980723c5a05dc34f224d02460668126807304cc00d80391b12024476181351cea011460a40a1819e043c08a816102e2122c70b84010d59024601c8d89026602447c6801b00163e1c25583d9041a084c7c491491eaa3dfc70b82350101024604880770072362400d82131efe09647c28c4b09b5024601c8d890266006c04880a100223052050c3d9094e3e3c73a801b00163e1c01f8f0302c6326c64e91491c2e0e647c582131efe09647c2818302621c8c66684da8123033409980391b12011400d800d1c3e499a01cc061122e12ac01c4087801a044a01cc0611f1204ec73a8917019a04cc00681271f0e1c3c01a8cdf1899006e05080a5003617f478b80391c2e02d46c4808702c20244099813b0ee239d4146804b0f21024601c8e17016a362405b8f7f01223e3c78b81191f1a140c2de806b0cd219b434d86af033209b489240878072385c05b8f7f016a36242de80870d32435c12a8f7b0176310494280651f0e3d5401683f08177006c01c8e17016a362405b8f7f1e2e09547bd81ad035e035c052813302761dc473a828d009608a4044810e810f00e470b81af016e3dfc05a80911f1e3c5c08c8f8d0a06006c0528197032a0cac0998f85058a1dc201cc0911f1e3c5c08c8f8d0a0616f41de844b0d8a1b24862869b0176065c0418039005e3d546c482051efe09ac04340bb873639d478b80bb014a05840b2810c877b04647c684010b663e1a1cdc1191f1a02447c78f170a0616f401b816903423e1c2d9918b010502ee048801b0c12134427080bb02c2006c0528cb4817702ec78b414f89563b0a05dc3bd1c2e04647c680911f1e006c2de80a50a0602ec7c2839b1d8606847c384ed0d9e1aa4853869d247e065473a814f122d0686200918b183d02ee0488f8f02323e3428183bd1c2e11440ca819706563dfc05d8d89122e12ac0d08f8888a302447c781191f1a140c2de86950d3a1b3435784ef224a18f42dd8cbd1f210ef608c8f8d01223e3c00d80a5016e3dfc78b8503035e0e6c7c2832b032e1a5436684ec8737035c162813109da04cc354869d032906be08c8f8d01223e3c78b8503016a245c0ca869921ae0e6a048c091035e0e5e2518f88835f0e5c7c380b5035e385a048c3971f0e04647c68d89094602447c4439b9b1216f4035439782323e3425183971b12064c78b43979f1202ec1e887af1efd053e00680d1029d064e25183971f1104369818f02803704340c98f89077a385c228801b035e3e1a159d0b7157106be08c8f8d080202ec7bf85bd05663e4435986c5218a06ba159c1191f1a10041cd8f850b7a0acc3a585010913112c8138ab8873702ec12c8f7e856704647c68401068e16f426882b31e0613746068f8a856704647c684011e2e02ec7bf85bd02ca43ac35682590186031c2458f851cea0acc02292c68037114405d8f7f077a385c08c8f8d00360ff47c5825b07363e4200dc45107a202ec7bf83bd1c2e04647c681931f1216f42448f550dd619dc35786b300363e42244c451021a16f464d8c9d07a2012425284a7093a))) (q (q (ReplayFast.packedGroup 6 0x240ba82b3048e01ec00d818101650ace0c9840f1f1a00047c383ad1e2e0fe47c785030911091e0c9840f1f1a00047c383ad1e2e0fe40048e75007210d41f48f8f043a140c0ca844b02c2058c3618f030f3a3614761419383263e3478b80011f0e002473a82470946129c7c48ec3075a3134156d03b247d091e78b81931f1a00047c380391f1e140c10e819502c219e46c4868300d2198a10ec0690d29064e78b801b193610ac0638355077e4094953819317ed078e26883f680d300047c3909121462ae40ad8f88800301a40008e1683271ce4156416584263dfa076c66700c9002e7c680091cea00dc01c800b1b1203b47c590e5220103b600080ec801703b47c680091cea006c0058f1702823b0c0b28037032503b67c68f870072317c6c481e301da3e220f1cc1f056619ca0ddc56d211d064e1fe923f19ba020a076c0091cea00dc01c83c709563b0c0ad80c50d02431433d8c1f010603b47c383f9091601245f7416580023e2a0adc0091cea00e425580ca80d3104c027834f007242d41e7907703c612dc2ba92a702c900061e7834f001239d401c801b000201a42558ec318921a0481c90c50cd249dc6c4804900163c5c25b865b17c100060008f8d0816031c78b4001803600046c481bb096e002a000c15b1f12000476184a71f1e3c5c0048e7502d2140c0c9400180023c5a0ddd0771c2e056c1a78f8900360124039838b07f2002473a803902823c5c7618be10f3a19ba0adc34f0882002473a801b07564f3c02489a3001612dc1c58e171e2e05041fc8be11d8619cc0a7d0a7247d01a62518f8f075610cc847801b029e4094268815b1f1a25f4235856100d1056e0048e75007212ac761815b0de9053e1fc84131c2e053c0048e750072312434090c517c23c5a0dacec301d7002473a80c502d200dc01c923f0d02429c81c90c50cf61a645f080ed01d60fe41ff848b1f0e01241e6838b068a06d432f41a187ae002473a801b081e06bc70b86730cea05a433e90a70d36054423881bb03423c0a0ddc0091cea05a40a883d700721ba424586a51d86050417641ada47e3b0a0d0c0091cea00e400d8c491d8605f475940c78856006c64d8c9d018e06b46c483d708da11ac0d08e17008606ec04d41ad9f12002473a80610246198c33490910d3606b40b081691c2e39ec7c3870f189906b6215801b02a20f542354151807214040ca412380124d3c73a40c7801239d401c8f03018e058c0918d890062087434c869721ae1a340328151035a1c3a10ecf89024636240048e7500623c0c0b1842b0072006c0ca850108d60eac1e480651f0e198c8488c4c82473c0c215800900360f5c23581231c2e010c0ba8098835f002473a83f9081e2f8470b41ad89a240720d0c5011e2e002473a8039003605a40ca86991d66429c0be80ca8247002473a80370a0200e406381671e2e4b1461e8697045a1a340a8874109a208741f792fd1ef5038e00d80790eee3e3c0048e75007210c478b89731e06058c269819524da4162065cc491d8502861fc83fd0716013c70b40878d0630243d04021801a043a004c009004212f425880868043002428080390036058478b80a11f0e00847c681950d32435c3418d8907b203f2010c0a11f0e008470b8f170012058428080390036326c64e90371b1200d40ca869921ae01941d5870f17ea10b4236841b1c6d02860108e171e2e0584004801b0142038c2808039032a1a6486b81af0dae276c12087ed1efd028678b81610012140401c81950d32435c06580a11b124f3c03540cb8036032c071c1231b1103461fc844a81973c5c0048501007205840ca869b093222b41b740218012058428080211f0e032c6c48f1701a23c0c03b80cf01c6064c1d593cf069a23d445284bd024d064e01c8c2724ed038e0108f870012326c64e8499079238dc20b853b0711034603e8d98819700847c380a18036048a01dc7a71f2100860b080090a02006c010903701fa3e341d581a0804300ec1b081610a0200e46c48c5f1f1a3c5c0ca8c3d0d321a5c86b90c524ee020c38783f9078206b47bf400980120f54010400980421304004405f9b1200e436d40099f1a00841d580090072006c0658f8700be36241ef80451f1200341a39267014203347818ec326a22ae202fc05f0072032c7c386830cd21a6c78b8161032a140c0c98f8e81973c5c0658ec3001a0242065c02107723e241e880011b11017e004808680433c5c00d80fd019600847c3800901a2017c162870f07323e342b48c7b09864f1202fc03901a2038c02e805f0986032a02fc05f0f59038e06880cb0012130c08940d1803603f46c480cb00423e1c01c816101a23e340718c5f1c2d03f60a2923a81c70b140b0801b193a012c0b883930ed2038c01c801b193632746c480350f260ca41368f7f0506091c99440d18196006c64e80d11e060e6c07e86630d760e4c815846908e211bc7c7842d1f163e241fc922e872727341c940fd80423e1c81b8d89006a00e464d8c9d01fa01921cdc17701a300847c390371b1200d40b08039193632740b88e1701a2020c33990d724ee03f65fa839881a3006c1fc83ff228e3acc7c540cb80423e1c0048039193632742678145027e3c5c6c48ec3006a03442dd83bd00ca198c33690a30d5e1574352839b01963c0c7c680fd079605840b885d51c2e) (ReplayFast.packedGroup 6 0x1da42d08641061e1fe2123c57d0ed1090e2be882c847f14449db41b183623a7a113c43d027d047e1d6811e83eb148c1d141078c3e0bca023c047020d064e15784ce80b707d40d08577032615d42588a3d161a2b6c144876905320a743868567089a20cc30a91bb00b62a120c9c5750ed22c3451e8b050512168411f88b11a76081414e8adb044e064a11fc5750ed22c1458685a1147a16fc1f681530ace247c10ecda7089908166608a8483eb06842bb89ea836b02e418b8eb283432bdc2be81a114fe01744b78a3505120a740d08a7f00ba25bc57b81b515aa039c23a41b5896a2bda0d0c1a1146906c61438257209106be1708cf483431da457b8af9061e2bcc2d0856f20da2bc20cdc9a70333068407f81990336267c28c89a90b42132c3b7859908a625ea0d6c9a7035a15bc4d041ad934e26a44b1857d134a46ec0b141a18afa26920ccc1990342269407f89a10336267c8d088e4834315bc4d3419b8aee269a0ccc57d134d065e83e85bf07f614aa0c9c2e10ace11a41f68f1e82c7298c2c0816282f318ac749416394c615dc0b141658af640341b080dd0e75058e5318a5f146615bc53084b52676002a0adc3892379025e04b88f882a3038446a414fa29205da09fc7e3096a1f8c2c087d5029e04fc3ed414f8aee1f8a09fc9bf0fad048e582816f1cda2c3208ec8db119a0f7445a40ed851e21ba075c00d12ed038e07f85a91389034628f853e808726044e280431335032e41c92730f79031e4818951061e243a050c60f1cdd024609f8090812f1efc50740878b42161a03cd297270d01a68a487f480cb183c9bb405f86124d02021cf2901fd00ee02580cf02e2043a01cc09502f21bda00ec029002a077a00dd2471b79002e5a3801b152215f42b7857700162cfa00dcb470d620ca400e801b168900762be8b4680372a4452691bb1691002e5a08b49168a006c494800b168d006e00692a51309002e5a085a30c2a361c8cc4009a2ca19aa000cf17001239d401c801b008600ec7c6800b0a06385c0328f8700d20fe46718161032a1a648538001003a032a000c04300763e3428180390016385c0328f87003601a41fc8ce302c2065434c90a700be13a40008f8b001239d41a680a11a2a05d477181ac80d300ec0058e1700ca3e1c0218f8d0a0600e40348ec3010e00741dd8f9104b609847bf8f7b00f204742dd8161089e179c0ca401d80be00ec0058e171f1200749e78141229100760008f8b06960072043c03b0016385c0328f87009e01d40218f8d0a0613a400080091cea00e400d86990d8e06540cc844f02c2058c13680971e063dfc11f824301aa36141ae81b109bd01a601d800b1c2e01947c380431f1a140c01c80691efe021c8538699032a06640b0811d25420cb2043c009247e39d203cc03b0016385c0328f87009e006c64d8c9d04ce09847c28f7b222e08fc20e8337050501a60048e75008600ec7c6850300d2113c0a786c680d3002473a80c5008600ec7c68503007209b464140658076002c70b80431f1a140c0008f8b00720fec0438d8900ca0eb47c482131efe096c7c8815b0d121abc41e930a80cb0d8422586c90d3606540b0936680bf010c01d8f8d0a0600047c5803900ca3e2402f8f87010e0f1c6c440658756019402f8f8680cb00047c5834b008600ec7c6850307f6112c00e86c680bf0eac01d800b1c2e010c7c685030072006c1e8805f0d321b1c0348194807f10b401f8d3317ed00fe20d92e5210100ee0048e7500ca3e1c01f80011f1600e401d8ec300f236242558f890e1e03b203cc03b1d86059400d825904aa096c7c28f7b1f2201e4625403b80023e2c0328f870692002473a803f0072031491f8c05018e36240758e1701c63dfc01d80d081c7066c1028f55033e3dec11f822881a300047c5801b04b2095412d8f851ef63e4407184310a020f5c23840c7a07219a4091403b8bb6172c01d4065801239d40328ec3247e40e433480c7269e3622063c19300cb289c0688f0300ca1344771406589563e240328a271b120344781817d00ee002473a83ab018e00047c5801b269e198c33486bb0d3602cc6a0815108620fe47c8846904b6176c7bf40d19b12002473a80011f1623f4021406581a23c0c03b819702fa01945138d8880cb00047c580091cea00e400d803100ca198c84880b3085a0caa0cbc0091cea00e476181931b1200c49834193879200047c5801b00921a140da8e17083212dc2b581972635034602180011f16002473a84d3249a41646c4868f0d0a429c0a081ac818f002473a816102d239ec70b406982c2034467140439f1e128c021806900164f3c70b82131efe09647c286d909b501a67c780690036326c64e842f1489010e0218f8e8017002473a81690015010e2518f8900023e2c00480431ce901a62518f8900023e2c0048e750756010e253924b055a3b0a000c0690086385c78b80091cea05a4005842b00023e1c01f8039018e0fe40d08d890e1e316a034cf170086385c0048e7502d2002c215803900360efc255815b1d861a042ee90c50a0206bc23540438326103c7c68f1703ea3e3c281821d082a0fe40008f870072006c64d8c9d03320ca403486630d861a0c225844f1b120eac2dd8043229215ac26186c083eb0e5c16282b3048e01ec00d80b3030e3e1495082591efe08fc0fa8228858b)) (q (ReplayFast.packedGroup 6 0x18448608057008612d43118fb901260944126827301be06140648309143506168ea849a81bf005c3be854f0c4611e43088d47070618a41088708819312c404cc06f065e2aa45428e331519024e02c84790c2226ec1154059802e015c02184b50b06164c13b824d04a6452402c81e905c2057c83281fa80b3188c23c86110efa44b429383510935015e02184b500b2164c2c181ed0126010c02c859908f2005c3188611218212c425a8ec901321df42c9854b00ae011410a81e70dfe3fda02bc4690192084413981d712ce015a064c661042e259c17080568127010c02c84b5012502663088479002e010c02c8631096a155c049c5930b05016604c8043002e188c23c861101261df406480590352153202cc0c90126037c02c80170efa010c29384790c22155a02cc0df00b2188c00b82d701261df406484790c22149489683a9049a02c40fc832281bf0164311801705ae024c3be92490c22037c98240c9802e024c3be80590c4618441ac93050192492416b80df866a48a2064c6110126005c02c877d096212d431c90fb24c607e406f409380b20b7c24c84b10562253452188f70082024c0148345243a43fc40386d301921a0432c819d033e273c87d89dc812707a423c8093030a057c0dac18721a506160f4862d0c4611e425789cb2086057c86682bf19fe28aa049c1e90c5a188c04984af2086057c15f89cf19fe041e12b8a2a812718b42ff86230946057c15f874b0abd016624c84b1025e04b402180170c4611e430880930212129c06c80590c5a4ad48a184df0cba39046f0912d04a103665ee914f0ec210ac2ed932a80b304b4049810908f212ac16f80d921c20b0c7dc8043096a005c0af8611268a33f42c185d7089a016409140d9825a3ee402184b5002e11e430881e9268a160c13b86568127024c04cc01300964872049c12d0041010e28884b1008612d48bc82e11f01010e2888597096a11e40e78043070e12c42ba91790936012c6ab86528087005c288877d0a3e165c0e78fb90aaa1c248bc81fd039e14841159262802f181c00b934b096a12cc02140538f76370c0694043802e11e424d84b700860374029828d05260a5400b80931c32026425882850a1e012c13b8dd1223e0a744c0404381ba0a341498295002e014c0498607050a180c308810f227a221c25584a3020e010a049c599246a024c25b8d470056043c1aa914e8133005c14a8293051a180c31184790c220b9c10580990126351c7e5810e81330844105866105ce0b840298017051a0a1423c80990ada126c06e88870087113414e8042813312c42c183a50f1e0c2c02bc3c707da01bc2854053802e12c402b8053057a0aec15c8211042a082c71a84e90132164c23480590ed20f1c3978acc8133188c23c86030c22363a02bc4b7002e0a54149828d0c0e11e42cc92350126351c015810f244232a41f583b880a712dc00b8295051a181c14286030c4611e430880530b2609dc02b91490cae452444681b3037e48840da809880af09dc2c98353049d014e00b84b10526181c311847908d2160c0f6855f0456014c02b849b0526181c311858303da157c11584b7002e0a54146828508f2043c89e817709fe0ee421b91f104ea092c0d9820d01331b9c1de4057896e005c2588295051a003c00a81cd0eb2084c373805702120b6c1d14053802e12c423484b7052a0a4c14686070c0645243738cbd00a6012c04790230745014e03a84b708f2184401580992442126c0c2843700760f041664017852a0a4c30386030c4611e4308801700a601d4015833d069a0dcc06c84b505b209cc17086350c9e0cec91382cb049a1a8471a40d9852a180c0298075067a03642be84b1002e0a4c015837306ea0d842b6844d0eae047608e81a081b312c400b8293052a014c03a802b096e0dcc1ba807d06c20a3414280d9096a0fb420482fd1169036600b8293052a014c03a802b069a11e406c91f123864ba485f40d980a6022400b8293052a01d401580d90a5a419a08ecab1171e2c9c8638ebc81b3005c149829500a601d40158373096e180c19e828d122a05d2029c4b1002e12cc25a849902f60a4c14a8d370c0e188c9c5828d08f24c5402981b3104a082c38b405386c2487460585990656047200bc361052a0a4c303862308f2076c258809300a601541bf804f002e302c25a832b02f603649c59315023b0fb41f388b511aa237408e86ca812711e42cc80930706014490e43c7973a2e8c5918b9f0e4e2bb2163c293052a00ac1d282c71fed0f062538d1107e613fa0c2c6230596061425743bf8676194a1dec29b12ed0ee614a92e92386419a16fd14905be01ca1d1cae3048625dc51e8aed106222c20fcc33703f1037e13b865280df01bc06f439b85c21bfa0a2c145001a1264089414585ce009c26088f5028a183c0f487648733183c1c2853920250e5e94b829c8727308c6128638871f437c157438b889237ba1b7c219271d0d761c4838f009e4bca1a4d209178e04c498681728657105c23443178e22190217ec8391cba2602179c00d13810b16383880e85672e545c942af855e200c40484bf096a090c4df87fc855f15dc40442ad801a0bf2147c2e503d109b695282678aee0682121c829105a20bc121864b05ee15bc2be88270ed218549214243905e20b412186150ec5090e417880d0486) (q (ReplayFast.packedGroup 6 0x353427a8e39097211b40148e52837705d40a5886f001a04fc3e8921b101101260d480c91032003409f80490e521f440e481bb10c9072606488190352194430788010b2a42342ff885518fe14fc42383611a5106fe1ed83610cfd06ee9ab82ae835306cc0c2c00d071e04fa0acc289072d053e2ba8865107215b4226857f194a090a024c00d009200342589296823f03b439580d281930324439411d8b3217aa083d07d24b618fa078c77320f90326064880881a7159c22640c9801a04fc0648cc10f790326187800d0ba604fa042c2392006162a03fc981111601fc4764081883a05dc0bd80cf024d01de73e81a080db039c00540598c22133a02bc5a3062d014e2c89108809304fc38c82ae8057016c4bb4005802e014c00240259da6066a002c005008612c425b806e800b001401584b3002e009407884b31d9a12c47028043002e08b4024842b08d211ac05e81bb01a501260248f36804b00ac7028005008612cc00b822d1e6a009479b83fd159a01260248f3301023cc425b806c809301243dd80fd0426015a024c34d1d91009625984b108d218446378bf4800b00ac02184b3002e11e425884b7055a01bc7308e0500923cd4012926f002e12cc02184b1096e0ab40378e61005638140028f3300923cd4012834b006e08b424580771e62016479b83fd010a19cc85b839d0eae09ea02cc2ad228e1a14098916f00b101de70283ff023e3cdc8a381590e2e22d2012c06f055a009400f8011004e49ac5278f3107fe4adc41c4049802e12cc021804908f23bbc24d4049896212dc03782ad03de408c0e98beb1a6e20dc024916f0f2a217c7198838800b12c42598017045a12ac2518e19000a2fdc05f8057a3663c9412c8f2e800b3cd47588e61018a381401b80051e6e0ff40428673214e3124092805721764bea02bc31b06222a3a002c7171cc23cdc79c8e051dea001479a402b808619e425980170056391402b84b7093212c403787bb0191015e00b80528057005c0158053896e0ab2015c4b1008612cc00b84b70cf200ac03784770f76034c05c8bf6805719e403a926b17d639ec0278ce3005602941a6813122de090c0378ea28087014c0ba84b10966014c23c870300ee042c07b80dd096a005c083832100ae04742cc85971bea160c8a2828507da010c14e80ff1e3a2712083c107023a18d41398340823b01dc02984790e06042c07b8017029e0614139811c830b37d42ec414f896601dc02b8499096a005c6fa81c8823b005c23c86110c3e3b1c14b81a32625041e24c84b1096612dc02984790e0602d403b810b096a005c30882ad23ee3f346d880c907660ebc7e98fcf11062fdc21684a909461f14958914e8193090c5428b0d15da460c4f540b580e602d40bb407780a612dc259801708f212c424c862d0bee220c0a7807713ea057a03bca43100e18b40b083950956128c8218b6911ee1b448a7927f17ee1a4c535823d0b9d014e25a80c9021605c407b810900ee12dc259801708f218440c2811d0c3e17640d490cf03d23b1c14b81a3225a3f2c128859708ee439c25881bf00a61b9c1398e19223e041c5468b31036226020d4c017030a04740d48321039a47dc67341cd80ee032408480f70bb2187c0858171002e11e43088ec7052e068c99c41a992aa0cea08ec11d00ee12cc0d481c8837f12c40c2811d019205c407b84b3002e224423481bf20d24d0c4aa83be8393234c2c141bf817e11a42cc8110835312640644185896e005c15680c902e209cc4aa83410c6a180208ec2770192164c0b89096820f277c3f98191141103260648107004e04748c2864f04f243d2091c073016a05ea08ec4790936041c1a6837908fa005401384b30192017425a80170b0612dc90486110c3e4c140c0906921cd041e25980c908f2126c25a84b1096e005c80682ab071a15d40e784690b2e482416f83ed0ace072406f824310e6217c378887081bf07443cb40c9896e005c90484b30192005c25a84b7055a0c848fb8ce7020e403406f4107896a12c47c08c9281bf005c19084b5096e0ab423c849b02c212cc116838d030a0124710875f243d032625a84b7055a12c423c849b06c2482423e817b00fa45248b782431072473c42f4099a226094a02cc2ad01da01bc79a404393a22702010ca0f171e2ddc5db91af14cd005e2598043096a008400b80990b06015e32787de802f015c105861108f2188c00b804300ae008425b8047052201643be90351c82453c25a823b06b208340fb858317ea0b4c37384a71a2a048c2264059804212dc02b8043002e188c23c861100b203243be8291001a4c5c24d40c98c46082c023c04703d10166010805d00b2026631782d880b312dc02b8043002e188c23c86110efa0a4498b8d468043015c0e68057004207b4064402180b200842cc80170c2245143f586dd0baa12c47be402188f2005c30880592182188c02b84b700860e3424d8099135644f40104099802e12c40f684b7096a03dc1cd8623025a0b5c18480988193082c384405980ae083410581e880af12dc259805900ae03240af832303f615b491b40c98c6209cc126825321f64524049c107139d015e02c80570086005c31184790c224304049859909360e3402780c904e60912064c05708f2126c00b804306c21df428a84b1096a14ac08e409380b2005c3be854f08f2) (ReplayFast.packedGroup 6 0x28da0e1c247005506ee015826700ba25e40b7cb071cee24820b5c1bb033503ae8a4923b02f500e618785d2805703ac01c88b1005628f440f85d280ef31fc1c081d50386478c9ba4039947a2c34102802b80ba25dc01c88b104a6247c0b58adb00ee14a40748e4f005627aa0b5c16b0ed2094c48f805d12ee00e44588275034200ac4f58e4f1d56411406e8079036603cc2648acd07da2bb42028743272e05ba015c05d056200aa13ac05d12ee094c8b5891e84a7094c582426b9c9e038411f4253807222c40b5876900ba25dc51e8d9515b62c342d09291002e27aa11fc4b700f100e651e816b0ed201744bb8039123e08fc58282459b4e034a11fc23f123d00e6582805d12ee0a240b58769048a0a7486f80dd036600e4128847705c2010c0e642518ace4cbc0dec1bd0899091602e8977147a1944582824500be0b6448f405f8512017c8974245960a28f40b5876913d62c3411ec6170632424a0b5c23d123e00340b58976847b003411e8976847f4d5c0d0423d8aea06840db919a82d72c1451e859321be06cc13b856d049a1134405816a84771cdc14e415182a2066a118cbb323564292115d3491115089e53381b712b903b637080ed26c23872112c77f0dca2852111c2ff02ed07e674a835c81df03bc68141ef86820cfc3c6901883cf14242df41e585ee34820eeca9703ba15bc54941dd95322a5c8be81dd152a168c0f284bb152d07960ee81d7152907762be8a96835b002c8bb81ac80cb144403240478c06011c64541db8b2a485a0ebd14d0015074e3078300839b11a41c483ed015e3f720e4ca2f02c5071e5958925044229220dfd16f029201e20ddcf7512fd06a62618226832b24248948934830b24dc4ca417d8aee21320b6c57716e9053e2b78994823f34ec59d40f9971603e42c08ae481f32e2c2618b8b10ae12d42bb8b79001a26741b18b3c81e303c41198235196d03c66408231190903b63708c5104663d6a06ac7dd054e2f9201bc13b02d20f4c01b87ff04d605a49a786690d36065428180ed006e05a43ff832d042203e40b4934f0cc600dc3ff80d52146098c12f83111ef23c1c95480f11d9503e60b4934f0cc61a2c01b87ff061a1d0206ac26302d24d3c33290c517c20fe433190a307a608b401b87ff0006037418892a901f208b411280d5045a069a07cc07d02e63ab478082c302861e1a06ac1c7192e05f406a91dc81e30b0c50840ed81da05a41e980370ffe08b413580f1065a098c12f8001034e3e7a078c329045a02fc2ed828281db05a41e980370ffe08b4135832d04c6097c00081a71f5d032e5998b3b0c960bdc2b78b35254a428449340c998f602f46ad40a789620bcc5b080a701ce12f403c40b79c9e2872053c4b900ba270453c8d4d0ca21e8c2588b61226a2e1c66291f11a2210ac0a581cd21b1027646e88db0b42237a03cc049013a21c403c876b10de3c74439409d829e01e603c886f01922064439809d0c9e029c4328561089a146c2d4823f0f721622053c00d027e01e40648819013a0abc14485910c9e21bc28c80a7202e3ba476287d1036609e43b040a790de003409f80790192206404e82af05121ef414f87d121be461413c81b310aa0dbc35a409d90de003409f887101f202744328e770b7e1dbc83e87d1088206fa04ec0f910e201e443780c91032003409f86f9070202740a983570fa231fc15787b919f20a2489788130fe6159c1708654813b21bc024885f00f2003409f800701ba12cc12182a125c606cc99f844c80f300340b6809d10de1ee4157800d027e01e41ed88471216052c8a0885509a6135a04ec0c9103201e404e815301da4cbc10c80a6813b027404a807907b632fc1b08280813b01e443780ed013a029e404807907b600343e1813e813b088c1574079813a086443780a710e215d403c40a7813a08644378ced1ee6034c432409d8192206404e88470092029c0d990dd016e219413986b5049620e43b5807d23c902de0648819265e0272053c09d014e03249978818814f032440c809d10ca09cc4378847001a04fc379883905421c5494b409d90de1ee4437800d030a1dec2c6851b01a501e66768864809300340d48049023e03c407681bb0fa2032c25892970226027403c80a7013e02dc1f980131d1239c4114822f1d0106ee02480f101da215441c811f0f7a06a406488190376072443281d30b2621c425982d50485074e9418b01055e05344038c5d0cf20fd4014921c8393165c2628065240217fc52581db05bd06ee08f800d02db04fc94b8719101103c608f804901922064006862d01e221c42ba816d0ef6461499a857f252e044c1c480af185105b607888710aea2194006811f009220e443786f303ca211a078c8730c5a21bc06488190ca216840b6917901e221920b6d333023e012406587d110721ef4006813f1a0a05b442380dd08f6126c26283611112090a08fc0490192206432881bb023e1af44de87d103ba072423d84f5001a04fc3e8886f0192206437c82af051244bc0e6c30920320d020e4c00d027e21bc8a8814b24360aba08fc1bb0aea21c4024811f10dd06ee25881bb01ba21940248839108e0dac0e480c91032012400681bb1b5613cc6558e391a9907262488854837721bc024883902ea052c0dd89d90086211c0e484d910a907260648819009206a427984811956))))) (q (q (q (ReplayFast.packedGroup 6 0x2b601e80350c6618dc2ef806701ea13042558143015903d62f685f3188a120c398800707760ecc621406b9a12342c1d88be880cf184431b803d006a15fc2b6811b0e62423c31985df0776107c307860d015e00f401a86330c6e177c08d87310776334412b8ca303fe33a201dc57f000d00d6104812900d603d401a81d50c1a04ec03c40358076082c01d8129026e01ac07a860d0c22184c12b8c63006a31f460d8067022619940b090c50ff62ffc8a580cd038630d206ac571000d00ee07a805900d500d630786110c2600b40188035005e00cc60d8ca317fe31f408a81130076035465486b8841304dc0dcc4c1000d04de09b812980d603d4094419784ae32b209bc197037203d409b8cac832f01ac07a83b3076204dc6518ca70776065a09bc25700d703d40dc803d19b62f7c64b806b07660ec46688cd507763382035c1b9007a336c5ef806b0cca431433180f5192e001c09b820902c2332c0a38243190a00cc01e86110c260f3c1e28cd119aa307c1a38c072256030c8a54243807a082c6654209826e18443098113007a051c6654137807a30840dc8cdb17be04dc0dc803d19b62f7c0358663214600f46658143187648fc6344137826e183403c413780d61994862803d026e308409d8c68826f04cc01e860f0c22184c6d5811302c204dc603802f183e020c66883f9072104de09986110c2600f48a580cd18d204e461d406b807a183c308861325b6334409b8ca120f2019c0358c85180e00c40998c21199603546d58113012a0e4209bc03d25b63344307861107560ec466a834d110a4f2c610881b095604dc61d420783fe33c207ac1ff007a03d4665825b0b6233da07ac0f5037215642b881ff015b02b400340f1807a03c46038bfd045e300a0dcce4d007a06e4665820584b633da0dcc03d03fe06e46708c9683ab095c63141b984ae065e12d8cb282df00f45ef80f50253095c5ec40f583fe2f8a055c25b1a1d02a60dc8b5c80b3095c000405794f629e42d08a74807b01640fe821302de15c4003803d015602c41d38205042203d201ec057007a37d480c403d82de15c4003821303aa015c01e82f5097a22440948cf0807b02a40b785710426015c13e8633007a1404103821119122f8c0cb833f18da05846328780832f18cc30686110c6e184c089819680af05bc2b6805682532f8c00083b119d6154c1328cf680af015c0b78059064a061c0c182110ae2084c094860d187e2f8c63681c3827201e2094c0070c1e184425e8891025205243988cf1074a2f8c1d993cb19d1015e10880590c1a015a02cc059025e05bc2fa81c280b3075402c41ed87f22f820eac56d02dd01660b785f50c1a07b42b890050412016431981d50a25082630786110c6e02fc10280ab004611b2102c5f10bda397c13841d582de17d425381c384221bb20b7c60d0c1e05bc1098211040e160c6448be300660f541e783c519d633c46e98ce8834306842d4859f176906ee5d284d5174d068639e8bac82df084c0b74197a52e0e4a0b7c2110c1e184431b8be30bb615fc678800707660ec46748ceb07124b74442842481eb2f8c056ccf1076233aa02bd1f719c900ae2cc809507d60dc42134007832e00ac02b800703862b5c59b84c30485015e015800d000e15bc4b8400780ae02b400386150a8200ac2be919915fa361a056c007040a1da40568a81237628e2056c541040a2bf400386150a36162412f864080b711a47f7400780ae00ac003805b04860bc4015860d015a192c84680f900ba25e467e80f480b718840154007800e130c0154007950e015c02d8007015a090c0b78321138e339c402820921720b7a0b7c05700b627b40068979050e2a1c58380ad00561924577816f0c8e1da47b9829b043206cc735833082df00ac056860d211a33f407c80f5a2722b72003c00701ea0682003c007001a25e2003cb07005615cc3b4854115fa16c402d89ed1166146c1438e4f0b1234ec06e80e104322b74121872b000e131c1ed8acf08d22bbc17d84472775016e158800d12f2016c07acb0700ae02b4015857d0f8e1da202bc057005615f4474876880af00ac0b7864b00ba03d44bc861505ee15f402b8768832f12d401540f582de00ac0f282670ed2065c49085a30c2a190413180f4832f09b4015416f920e07540d0800d254a257a056c02b0c6202b495c87690b2e05bc006897901fe16842cc896d032e0682056c0ad02de00344af895911c225e4187820522061da20b7c253037605bc0dd80ad048e241c73b8a80848f00ac12381bb04ea00ac2b78919237623fa13acef7036e437c2d08a38837718c401592b90b321da413a81bb15922ba42b786ef1e8506ee1408599159e00ac25a84c30376090a140c51904ea00ac31892b90ed216642d08281158641f42b78ac71d16151c2758c0c850300ac31892b90ed209de2d081978a32065a0ddcadd073e45da056c635015a00ac17b90a0815b06ec02e80ad01fd09d625d802a815b07540d080ad0376279c739891a84a707540d041c38ade00aa0ddc1bb038508162be802a837706ec015805d0c6a0bdc0ea81a112f239dc850892083ab15dc01541bb8056099c05681bb00ba00ac2b789e512e2185c73b9093107e24620ddc6350056185417b9242815b18d416c802b0aee06840e181bb0ade1b7c1728635062e185457d8919015a) (ReplayFast.packedGroup 6 0x46c00384b501e2110c0558469019614a41b3815a8197023425a80c10236001c06583650aee2cca065c0ab011a12d406083f902360bdc06540f1815a023425a80f10182046c02e800703363eec00540f1811a130c078808d096a20ea078c0ad01820fe4046811b000e122c1b280f105ee0bb4065c5770712032a078c4c30119032e05680c107f2046c00384691fba110c2228b6a8183023425d8169015604a404684c3018205bc07c40c1811a15bc2bb84c302920c2406080f9011a15dc06582f10e9103060788a03018228020a4c08d023603c4003919901f205bc06589ff137e27ca065c11b00ba05248ac80ca82df046c003885310963e94428416d8dce001a094c169011a046c0038b0f137e04a20b4c4b501190526078814912a504a62bb8b1c80330e249358499003103c6046800d0ade15dc0788b71132a2964094818521bd04a6094808d05ca192c85040f181f2023409482e50afa15dc325800d01e22dd44cc90a1254a24e2078c11b001a02342bb84b5098612ec00380f11326295c5999099109904a601a808d00d715f454f8129153a046c00384bb00d62a6a0b2c379070e1e3a01ac00d0069053e0bb8305049d00d601a808d029e00d4046857d133203e46a18035061e256a0a4c8e301fe1c044ad41378b4203fa078c5a30eae0da40eb4035811a130c078916b011a02b40b490b3026e02b40a48035008603c40b4800b01ce45dc150836b0366059458d4169829200d402180f9011a02ac0b48ad1167105a659b8136829302b41948195126a023425f80071a1a15f449c4147861e1ada09bc0f9006a00e415740f181e203e401a803914ad04a62b7808c8237160404640f18aee0232056c4bb011902ae2be808d8156023458f80ad16ee00d408d836b01e1046e0568b770ede2e12078c043167502b62ba8b8701f202340338b1e811b02345c380f114ba00d4056893b0b72046a056c0ad14b9023601a808d16ee054c09480f90b2a0dec5c285a1127616ec52e8221026e159c2d89083199104de00380230b4204dc8108aa1061e44bc0a1c5e30c8104a607c8b850b4200d40468b7702a624ec09485151cc62972094ca5d011a2ddc2ca853f036604a209bcb6d0892169c2df40c19a8603e2046c0f9006a03040464129801a437c4cd411f8a2a14aa08dc00d133503060438b84809311140034035809212f401a403b86d200ea024c0c1006a01240be80c1006a012426380c1107600d402487b1001a04fc692858101eb0da400340c182360304006899b026603d4006847f018217a459d411b896200d207ac8cd018312ec01ac0350afa030201ac03515422974006899b01ea2332060c11b0182296c01a8a9f1196063c8fa80f88183030401a8aa1006a00340608a25114625841448d3b096a0772060c11b023e226c07c830f0182233208fc18f023e03e401ec32f007a11240f3411f831e03e48fa8a5c823700340cd803502c62a6c46180f5998203e2060c8c90b42190430a856f118d00f62c08006806b00d4055803d001a266c4668a5d0512005c08f40ab81562e1c52e80c101e315d45bb40c1927602b60069357133502ae49d800d133602ac5bb8b850ace11346d38a5c815706dc86f8a5c807b00d401e8a05119a0034135899a811b00344cd916b127500f601a800d007a266a035c6f101f1019e2bc80070846034a029c579000d00f64668a051aa62cea01ac4bb09861604003800d096a00d40cc88c3001634941b48b66806b12d42c08007001a00f401a8881031a34340f28998806b16040038053116e0d8c01a40538b02001c0c6805303ca0e2c0b640538b02001c68681e506c62ce201ec0f9096a1604003856f05da213c3788852806b15dc4624029801634e40cd4023805208540114029804600f4665820100b1008e011857f0069008e0b780670946001c307860d0c22008c21f80070c1e18441c480288047001c01a803d0046014c1d983af1a2633542e5825b1a31014e0038029806a00f4055806a8047008c01e8cd50052095c653402983fe33aa011c60f0c2218dc0118007006a00f431983b1015a117c02980c1265a00a401e8cdb00ce0964680877704aa02341148cc2818331d401e8cdb00ce183c308834f11764f2c74a8c11018230b46478777027605a46588d00815b02b400383b1007a336c1038196815b00d42e5841900ce10bc3068611099e129c307879b007a18cc30980ad0e5a4ba40bb8341022e052467081ff05ce28a40c48c9e815b1064205861100ce183c31b8023006a13f422b406782361844307812901ea17cc2f6860d00ce00d41c4845f03260d3474a84190daa004c01e81f90d7e08a407880ad1b96133c09984ab07f2018c15b866317f6316450a412980ce046c01a8129026e001c307860d0c22117c21f4137806a019c09b803d18d2172c12d8c78826f03d408d860d0c22133c0a3803500ce00f409b8c210b96096c61741378236183430884cf026603d42f985ed032612ac056803500ce00f49a786632146312461d85cb04b6311a094c03d015733442e580aa82370f5403340f580ce00d401e8ccb0b960812056c067007a2f7c01a85cb04b62fe2033c0ad17c602b40338bcd09562fb45f9803501ea2fa41d6803a81eb02b40338bcd028618cc3068611079e03d2056c035015a00ec319860d0c220eac07ac513099d)) (q (ReplayFast.packedGroup 6 0x642d0907d07ba04744c040658aea27042b38065138a00ac226898104da09c40cd8f1b195509c622392c284db3ca401a426ba0ee4eb2133c653023501964e2826700ca25ac0a984bd111601e499e895c84cf15d44e0802b04ce09444b542678aea144419486531001098e8af8006849f04dc116823da3d200ac127802b23d2159c11e425f8ace0062127c137233e1132124c2e11a41091e297801884872604952892484830d9c003423da2ba006211dc62b1e6508c6144828713a5088e4768e4f11f1086e4c081b71249083e0a584e2811b0fe41ed83dd006a4b6404642078aea00620fdc76f005507ce703802a82ab4f24003414da4a6193c2c9814d0aea006413c85930b3a4914015414d83f6046a095c1550069014e2b6844c805704ac029804300a600ac55d8bc311b629d4187905109622e72029cb5d00a6003407f87370bd104ae4a58a7500562aec5e1830f065a003409580fe80a7086c5e1802b157629d4187820e807f45ac00c402b80562e7425c81f2805700ac01a803f11b607cc53a8bc30966171c5ae403f843600ac0298021173a2f0c6b5803f177e29d42dc8f4a807f29d4015803500a62f0c327857504f200640a688db004200fc3ef8193173a2d74595836b001a03fc8bb91af00f20b8c50c414d843600ac01a8a75029a014a0f9ca75005600d4029805d01fe07cc103802b03e6193c003803500a600fc3ef819322222d72103c8db029b053482b90d883e729d402e80ff0512081c0f98b9d096208ea0f9c20714ea00ac0f94207977e001c0158053178600845ce8d6b22bd00ae103802b001a088c07f402b94ea014c3cf8231047a00ac02e423d80a616e407f423180a6090c5df820700422e745ae8a751656111c00680ff046201f420491e5003215e405742319b5e05ea103c05314ea2f0c00b8be71431014e00680ff1296014c00c81b71a59014e2ba8bbf00a6081c1188bc280a715d45df8bc300a60c24118cd4301a5014e9a08575173a2f0c5df8567089a1bc402942238e6e1c6453a420f8ba629d20f9c0351786236c00680ff0b8e20c411f8b5c838b253c4a585a112a106ee13f93250ace003413f8137015200642f480e7037301e44df81b8826f271409b89c080b70fb402d40d18b2a0ddc06841a189620e042ca908f07424f74239417da37200d204cc1a1037500ae01f8599012a0714015817d013107c6271803483db38647d141e783ce00d20f0c4df0069053e32e803481c326fc00340af86ca001a049c73303e247a4074820f0e6d02368f99022811303fc476895d048a270201fc03f0c5e0854850403f807e18c4139824d21f6024a01fc20d03d2057c3168223066607cc12090f314550086032804326f23c2c139919d027a0bdc32882d9001a023489e84b9071201a40578a4303da05bc24384610112023c059800d00d20e2417b80af148613dc6a6803f086217242c140198042098c01081e101c22ac400c8035046212f489c807881c3235c118823d096200860a78079171e07845588bb7049e038400c93650966001c010850505c211246908bb281c308c40a780e100f108f65338d95169d053e53382310512053c2608bb726ca001c5c781e11562457c8c98bb2829f053c46b84b704790786118832903c2299c2e98bb71982235a070c8d701c2091a11ecd3b169d053e00c800d135e299c0f085d28033003400c405f8b22193c08d4019829e00640a789430652017c5db8a0f001a26bc1438baf0dfa299a0a7c23d001a053a11ec62d0f3202540c98599047a01740e2802b0672026604c9268847b403406e8248838b017401581c4829f26bc593825f0902299c11e8b8f04862ecc13982f50676418c18490d9029e052c03e842909c9097e03c89af00862d3c07382468487193c121401994ce2e3c4a189af0f320a2400c825f175e44bc18482e118320cec8f8901884bf283c4d7828912862edc37e8bae847b299c12f823d176d097e194805f141e00344d78287011a19445d981ed0b26494c13c8243176e0c2471f827b0c2e336412b82b480bf2ac49bd805e84a7420c65d405f956200344a189af175e017c533423d975e08f49bd8a0e8257484486f40198032099c432824f15622c9c86384b3000d006600c8bb7141e185c18c850121de28840104019964e04ac432824f04a60b8423c84b31a42126c00c825f1765099e4a1812b1562283c00689af0ece437a095c2dd135e0b9c38c80dd02f648b409581be84c712c45a7425f88f61cbc2748d1507b61b2c1b0849b04a703740858719135d093e5a7800d166e26ba124c9af048f1c6453342438b26079a118c00d135d082600689c4840f286453a8319178508167ef8fdb09a63c32101cf4304b63bea011c02326b900fe011803e83f3008c3c241ed80464cd20f3c0232119079601191da83af008c9a641d580460cda0e1c0231f05066601191dc832f008c24f41958046376a0c9c0232029062601191ca830b008c8df417d80463a820b7c023204105a601185d482b7008c124414980462fd2094c0232069046e011863881f3008c30540cb81960a82078c9c5176e254473b8bc28197393c04b40c181fe26bc8f48cec815b00342df82308157008c7538496811b008c3288599201a405404a8ca923fa43a4101921c80d743140f64035811a02ac01a806a815702b406083f9011a) (ReplayFast.packedGroup 6 0x17c05a40fd81fa179431a931e816b030489e80b504a612cc08f858308f2042407b81e912ce070c0ca82c703ea16d205ac0b508f2030412984a70966047c08480f70c4644f40b8904b05c234840f5858303ea47846ec4171818202d412984b3023e03dc258817103020a14834827500be109c21086350eda304a05ac4790182094c259811f01ee12c400c8623002e44f405a817103020a14834827104ea02ac170878308d20fb488f821b84363d9205ac0c104a6129c259811f096e01e4084801901ba02d41708d7904db090406ac0d51301094e24c811e848f0b4c22640c1896e047c2588079002e11e406080dd11da072e38c8902831b142c136893e8183094c123888b138a06346ee910d09d207841ed80c0823f072c25a84b1023e094e00c819b26ae058a08fc4b5023e00640e58479096e01e4124852f040727144ae92d512d5072e25a801708f2126c1b081ca823f094c25880170032188c23c84b3096e126c006836105ae23b438e893f051a0b6448190df054e080c001821b1a3a11f43c7811f01f10b6603c8def10f90b5e0068017047a11e41234253802e006423c894f001a094a16ad35700310a86150844c85a71d5c00c42bba2ee01e2150c02b264a467a136caa911322e7a129c52f138101ee006896a80cf019c00c407580ea01ec3bc403584a206bc01a41b5801a01920d7c26d04e237520b4cb2d164627c47b88b3082cf11a41f6811985a63faa083c4bd00fd03ae4a78dc91381035638c8a4880ff12ec053816701aa00340758651036a01fa075c4bb02d212ec053800d0286014c1708d2101d64c942d881191d2d03ae006805305421c644818567044d029e06a81671a9a110418f82e10286003425d86510056041c05381af136611640758dfb100208e678e80f0835f041c0b380d5063e0b848ce8d4d20e2432c25c846c820f035418f82e1233a059c6a68e1308ce255408341438976194411c81af06120034032814d00a61c6414e8a7b00ae050a11cc4bb001a05a403241b586120d020b3c16701aa06d48ce416980a605ba0b3c31f01ab12ec03c80d502d212c4139827f001a014c2b38167005608f400c8719036e294c3798a4882d312ec029865102d212c427c8513042209fc03c833f246e06ec0c18edf206e3a5a0f7c0f5003106fe09b81c5036e0b520b4c00d097619440b493a1001a12ec0b482d882df08c414e416980a61c9438c874482cf24c447690991205035625880d482bf3f84074c2951fd1035613f84bb264a16c422680d501d2113413f80530e3229e48b38a7a81d313a413f8269001a12ec02985c1178a029c8368113061208446a440d584fe09a425d800d138a3c144e0409b81aa150a049cd3d052a3a42029c4bb0962026c00692971e1603a4015823d012615d400c915d001a038c02940e9813600340af8167013603a444e84b1001a4a5c78587330056024c990844d26ae097a0b3c9c501d2237a0afc4b10136003494b8f0b131e22fc0af826914a605bc0b3816882df026c00684b1252e3c2c399921b005505a639980930471057e00684b10136474c94b409b81ba05ec010865103de144c05c816902ea057c0b7841b097212ec25e922d01364a9c93a801104a60d240df82110575094e0ba82e1037e0a1425081e082bf052c2f7907f02be05fc86982531c9a1a9a0f7c0dd02ea19440c082db05ae13dc0f742dba27a0b8418f82d989ee406216bc0dd12aa05d216ac02b038a486402b416982d203740ba865104fe0d0c8ce818121a505a606e8175004205ec6b491fb00220b54844816885ab35a406e817b0042384c916920d029108d67148fc1046a3d9209acedb026a3cda169cfed09a63c42165c14d00090b0e30f8479085e10b425b8eec857f0ab424c81be857b20744a842bb820e25548ce422391da1c4c11142b989d2078215ac37d27710aa64c0916b124908f609b823c815f04dc8c3407f815e35a4057857500320194154807f130211042328241081102be03282a91302062c4b589c511da222c4e08d43089a0ad43a184b11302263c95580af0aca006215ac651266d0aa60c5896b0ca21c944d98e130a26110422a82a912ae478415a82691c110ad62e289c08553271430b81370c81062e03288ed0316270488182a91389062e4e2818b065e0aa6187895c83170194154857500320ad403f89811116062c09f84cd048210242208d68856b0aa415a89c10572222c0c584bd027d0ae6032889911d90ad670982a985522572155c25103c10aa6445819b031e47d44e24007876a001a153c3b7000d0a7e1d68006852b0ebc00342938762001a148c3b3000d0a362248006850f13441f9428589a2419a01ac4e100690a06272803484f7139c01a427987d200d213ac4dd006909c627d803484db13f401a4251890200d2107c62d0069011e2fb8046823b15dc128410780421d6a064c3c30191035629482a880cb00ac4e285ad01aa27040a6896b00ca00644e28107006a2574015830f0c8241f42f1864509a6483a083c02b01aa27040a6896b00ca00644e2895d061e41f432083db041d03560328019138a16ec08e802b026e035422686150eae09c408392aa841f19142f184e9041e0c0a06ac26d01a909c62cc84ca84db27142dd813700ca0064015907d07b6454c3b78f1d13020d84220867e823b00ac4e28065006a))) (q (q (ReplayFast.packedGroup 6 0x46ac03a8217017e09a465c81bf1fad01d60d3809f1f4d016e2c8846300e6016c1b682ad23ee0c842ed8fbd042e069c12a8fa680b725342ed809720de2012013c4b5002e0b2c00c84b3004e0904154404b896e003425a801700ea01fc025805b0146053405040a3896a005c00c8013011301e411181b70111028625a80170032004c015876f06c2351c06e805f0446032c05791aa80bf05bc032405b83e60062025c4b500b6003400b804300ea12cc009804b00f211e40508c91042a017c6c180a31ed20af412782310535028e78a813d02723afa050cd1d012e028400c907100e629ac015805f047246aa050c1ff04223e5412b8fc6812f025c00c82bd036e089c18c89c48097016c03a800d096a005c00c8cf31eca012c021805f2356420c7d7809f80563c748f3404b8096037425a800d00ea01fc009807902de02260cd8def111501de1b081fa80eb004c25a82ad013d016e00680258962009406e804a809b3b940cd404b802e12d423c849b06c201160fd8018804b005c25a84b7004a00642598013008a0304025876f048e03f42a0895711da257414584090a0a14c4119800708060f94183404b93e226047398924808b005c25a8019096609b2012c4b500f2005c00c84b30026010c2588025256e09040fd402580ca00947278def1129009e2b68246802f12d42598017096234d42ba83ed08d2004c23c849b096e14f403c8045016a0ab402180272292084c11a8f37127e06444874045896a005c25b8079096612c469a857507da11a40098045008605d4051920901bd01162598017096e12d4009804508f2126c2588d350aea11a41f68535042a29ac2b3844d00ba01e406f920903ca035c0cc80a519c60f9c46f80d50455011625a8017096e01e423c849b0a7a12cc2588d350aea0fb423480272292084c79b8d2b046a1c12013ce931b7204ec79b40178aea12dc00b802716de01141c084b5096611e429b820d041607a40cb80a1089a16c499281f70095009e02283810b2a4b3c25a84b7002e0144259804d0bca082c0f48027089a01dc0fb81a10b624c94025c15f0035011625a84b3009612c41f68469008a03dc08580170026016c03a8cf30a6e08349ba8181257a065a02dc20b002d012e29e8016808b005c0228e79096e12d406e84b3002612c423483ed016a017402d4045839e005e2ba804b008a12cc25a8089115216541c080f309624cfc63f80d100f2113428a85f9246600ac98284e9002e11cc1ed8194802f004c25a84b3070212c42ca923301d2113406e902b017234ac00b40e9855a01bc7988f33053e0a5405a90371ae5038e4ab89c522c225aa044c4b1096a0224009804b096611a41f684b7016b0ab40378f36813f0c848fb8fd2811312d4044823e811b08641504089896604cc25a801300ba012c07d80dd00b64a1c2cb810480b734ac0b780888097042c06e84b50086004c0158567089a146c00bc16f002d011624c8013019a12cc25a84b1096e48f42538bc7029e029405880450c0e31fc17792e10eb60a1c0b38e1b05460a5a022c05b03ca14cc009874f019a016c0f28d1b009612dc5e38521247a129c0a780b10a3e078c901874d096612c406e8427228e15d425a802b0966004c1f6822b1c7602340b44027802611e430f9311030a04a41528296802f00ac476895d01c6398a009c0b50aee12dc05a801307020df4013801700fe0b841249083056a0fb47d78cf305920cf429a8188802702d40098079004e09242b382e1008a003423c849b021e04b4384820108724c9476f405b8c620d6a022c0172106009c17084b3016a15d42588017002610e42b393251f623f8402d82c90b2a01342f28077034203a46de4013816a15e400b8109005612c405a83870026009c114809f00a2012c02285951d9e4cfc213811105c211341ed827d01da39b44a840458962005c05a804b008a004c1148387004e11a41f682e103023ebc70c911f038d027e04f80b4821315d405a40d580564adc0468e6c804f02d400b8027096212dc06a804b0212047c091844103b607b2091c06f0aea063206ac0b5004e027e1c38d46804f02d40138d350962047c04f857507da11a425b913b08f2126c03c80d5024629ac0e8812d0679035605a80270962027c89d84790936059469a811f0aea0fb4234862318ee1d1c07c409f816a003408f84b7004e12c469a806f0aea01e423483ed1cd24adc0a8918125dd009e05a8567002e035407b81c3013e12dc0a284b100de02d4067812d004e047c006847903960a040e084a318f607ac0f6c57507d907ae7a88f4d09a63bfa0e0c06f1ada13a42ba846907da3d1478981c0839711e428681ec8387035407b8145016a12dc03c811f002e16543f3856707b602d42ca802b0962009c22692331ada13a40cace6d11be37745d140d5896e047c05a800d021e15d406a92cf0b2a490425881b30416011c13341819fba36e414a8fe481ab02d42ba80dd0962005c25b8079001a03540c0896b033627040c8918083031c644818163145a45ec53c411f8af202d600684b50962006408f80dd002e02d425b807902e2080c0cd41719b9224fc487890325aa254207ecdc90395030649f8dc9033502d600c8623002e11e42588253096602d41708d2108d20fb46798fdd0156090410d40b585c2030412984b3023e042425b80fd03d2) (ReplayFast.packedGroup 6 0x954167833a8077002400b811d0055004e00480130ca201fc8e980ef0a2609a40dd84410b86005a009c013009200ac022803b002e16ec009824500b501262b380170b76113499292c30ea5011601d801702c629ec14685051e5a13a412881e107b600ac2d085e104b2170a01dc579002500e60b184471491004e0098019036e240c49890990371005e00b85750072005c004814d001a3a1a01cc0170afe15d401c401785e629e45b0806f14f2005c01d85b905e500ee01d801914f200344e091ab21bd00ee00b8bc502a6159c226803b0055005e5968b610056011400c86f3002e00348d54017801a005c5b080450032076400489c122ee050c03c857105ea073200bcb2d00562d8402280190de606cc5e281d9001211349928017233e00341398309043227049319195057501160158009008a4cbc2b3808c808b2f14069803b929e4c841108a78802f1134992906c801300ec00b800905e6351438c8a788073038400c4009802e00240068088801300ec00b8039001201140068136808b08240228017061e1914274800d03150026015800900b2168402440599b2a29ea024c3150c82178c69d40098056237c44e809d061e49442a285e10c8a052c1ed800880732d94529800d03ba005c45f8cc1131d005e01d805f002e00e45b28b3114f62b040248951005609bc03a8085001a06fc02e404994f600344e290df03660124134802b1c9200642cb8567037a0932024ca7b001a271438c80dd21be06cc3d2817b02ea01f4047814b121600ac26c812b1c9200642cb8d1b0a7e0d842e08585080d00e6006802b0092005c02c89810072292202cc059003209dc02f405980be16840248065002e01644c08a49124a0a242cb91c1043238542e040598b4201642df4049802e017c0ee8a8d145a00344b5909900f200ac2d085bf200e01242668aa880cb019400b8a8d00be01ec51690df036e019a032c02b20e6017a02bc0f50a55005e0068057002e16e403240178056003402b805f007601dc110823d010e022c56080172015022e045851904bd022e02b805f0b42398a043c21d005501de015803b038a017c02b8951121e00344768545018e09442f083db0572191203ac02b0442479c618890e80af00ec02f80751206015c77b8a2c80eb054c00c8a7b00be021c015405f80762f1401d82f300762afc01c8a78808b00344ae403b807615d4022403b801a00ec4b58a2d00be00ec045890f03ba01d403b8a8c811700ec006896b011628b2044c96b03ba22ac6ca8a2c8077003401d8a53131e0224498808b8aea0b52044c14716c901de1b5820680eb0d840a9845b03dd00ee2ba803b003101be6ca88dc80bf4a8c38c405d848a006202cc5790091013614993d31d21012e08c820505221fa2021c1190fd20a4c01fcfe71e1e134c7f1402788d20fe405f8283045a0ada012c29f052236d200ec0931d1d005e0db825e801313a40f84005896a007400284b300ba019400481b3002e004e8b28018800b12d425b84b1003a010c00484b300260ab40378c6f000a08340a48d73016a0a4c1488f331e6212ac15f401d896212dc00e820b001100760048479002e003425a820d03d200942b6844d004e02ac2c880791a420074259801323ee0c846d8803f093212b43af403fa4663f3414a8fce804f12d40098025002e00240068d21003212cc2c7824323ee0c841208fcc804b003425b84b50012005c00c84b308f2009439f81a50346009c1b08d4701f600fc02d80591cee00aa01fc361001200fc1058017096612d46798ec70b0500fe25a8d4700f212cc0098891011640dc15691f70642025a013c009002e12d40d9804a804b005c25a8009003212cc23483ed0b1e0094120820b1fb9009625a801705520062004c00d004a013425a803f008600340328027001212cc00984b700f2017c97780b680bf0a340a88ed2807f12d42598009004e0034012804d007e016e4a7828d127d00fe00b800d096a12cc0048027004a013401f805983360a344e0404d899201fa012c4b70049001600b84b5000a12c439a4025896a004c02680430049013625a8017004e002400c84b3002612c4026828d2356270486f8a78809714c400c4027896e0034025864f00121104009827f004e16442e8856d06821a44193404b802612d400484b323ee0c842b682ad00f2012c109820100b23ef2025cdb1012e0a4414980b11f9a319c7e74009801a12dc004805b096a004c012c2ad23ee0c84258806f1e5d002625b805b004a012c2cc84b10011012e25a805b0026012c2588d4701ba017c004c017096a004c00c80890011012e03f804b00b6009420c8361002e12d40098d5700320224298405b804a012c25a8017003212cc0098479008612dc68e805b00ea01dc045c017096a027c02184b3002612c46a3889101ba03dc050808b08e20b0c22693250159028600c842707b600ac0788519020603aa04fc417083610342588d4701ee12cc4488635002611e40bb828503c21db4175902a80eb12d400b8043002612cc0258025096e11e468e805b00f2006403a8417083610342588d471122037407b8177050a0784274817101c501d623c80251a3a12dc02584b300ea1a142f24075802612dc25a82ad0966005c0258025008611e468e805b00e9025e7978db1259a04ec5e38e8c80eb00648fb83211ebe)) (q (ReplayFast.packedGroup 6 0x3c4b2408b801e25a2044c00f1029021e0078aaa810b003c55a407f801e243203ec00f156501ee313800880e3003c9c0406b8c560022011c0090b020024261802280bb026407a82c08047002425d8009001e3cdc00280231d260034038805d058a01ac7ee80f50aee1e2a035c3610012003c2bb856f0f6a1d5c247405d804642a402e8f37000a008c74980711b7201ec7148009006215dc031838900d6199203dc05d0012189c2bb800519e60e2420e811a80bb3cdc0118e93215236e40c084ab0ce23b6a011c009001a33cc03a8fdd0c4a017403885770ade423c002809b0842008c8a54079875200146d5405d801a33cc03a805d02d901d609389150012189429a818480e33cdc032800d00ba36e409d928b1d26024403e405d8402084c02e800080df0334002926680bf0a34597403f801218ac11d8d7f052a3cc201ec005001215dc0058b9101ea00242b787571731008600480210976002a010c00f001200840ee818f09860024006899102261f9473082e91c9e27f2010c017001e07740c78021007900e60078038807b003c0ee91f514a100e63f080388043003c00481dd031e00f2007c00905ee01dc0048581004215dc2be8005001e0034089805f1d2601bc146803f14a2299407a876f14e500fe02f8719007d01be002805f00ce00fc2f4800a80bf00242c0857d000a019c00c800f001a00a43db87e50fc200ee14692c280430024010800500ce130c176402180ce002432588910c9a0024234802106563df420c88910882003c30e803b051e1d24038932b00be14d41c280f9210601bc06d815680bf003c002879b25a6055c114805e80e300240078469004200ec14787490c3a102c20c832b1122110421784312106314c03781d503fa0974000406f8012003c006800500be14f429a80ed03a61c5c43d887f2586158c43c405f86c2003c00680050f364b4c08b927b0e2e03b443b848d10e900ee010832b00bd0086004864b251200242b78021085a37448479063007500864488469001e01bc831840d0eda0082037c06f022202fc9e6800880df2244234800f083611bc05c803b205610b4010cc53004207c2034cf631ec20a546c0405b81ea1d5a025c285090a0b42007c0090c960d0c13980090c960d0c109800909860024007807100ca01a4033864b263e00340028577071201ec08a80cf0eb5003e004807100ca01a403384690c960cfc1a18161000a003c00a802d00ee15dc0fe838900f6012c5e5806f1af2016c0b68001052217341328dbc80df00141c4806708d20ca40ae809b1b9a3d1498c8ee680970024032800500d215dc1c4864b00e2019c234931f0ade0cfc18e828f02da01d4847859b00f2012c037407b88d201ec8b7807d895605b203dc469000a057404d8fdc80f3002430e859b00de0a1406d81f880d300242c080090c960d0c19f800d000a01dc03481fd00f2083c147895519fe432c0ba8dab03c501e600485770c964c7c2b78077000a01fc30d800d235a0cfc03e817f00f201ec14281ae80fb003400281750046454203dc0090c960cfc0bf80b300f20a14128827903c101e6004864b067e05fc0eb864c80ef130c00440758946087c0b64071a326019400280a705d901be004864b03cd01b62bb800880cf12ec00440658b02002201fc0090b02001400684bb033600fc146806500ce16444c68595135a03d43b780fe80cf002400684bb0b0200fc2be816a80cb00242c0800d0976066c01f828d000a15dc2be89ad131a03d4004864b1a52079a029cd3d05263a4201fc009098612ec2c0857d05ee019401f8d65001100fe004805305ee192c19f81830612019c13e827304d215bc2be8577094e128400684bb033617140068721136a270c05986151dd600fc0f0406780120bdc831405f8012130c2c091490afa12ec02f40658c6207a4679914900bf1a1405e811080a7002402981a90b0212ec30d864b0afa0bdc98f913d06860cfc10981fd00b6087c4488dd10eaa0c9a02ec2571f81016e00493470c564a2a02cc4eb04a1014e00481a905ee0024261800d000a044c2c084bb22de2344109906300a61a1405e857d0221014e004813502f10126004861b09d213ac257908f03c10116036819a807f09e42cd403b9eda11a2010c021040900e600685fb02263982015c86b09d6216a009c00900260e22010c7e9052a00fa00cc56f0011005e2be8008802715cc2344009800a003400480170b7608f40da8009801200ec0108903008a005c529802b04e6047400c8a7b002645cc0d9821904961ad403e8a490072479201dc03b0027008452980131a62227201dc021008a058c00b8299044e08b42bc803a808b041c00440218512008414e80130012014c94e402180260a640ac8049002e008402289308093008400b80131b2a21f4022d0df036e130400c803b851a0122010c03b0982006400b85bb051a038405485be8027005c0048013004201140b1874514f601640a98d2b0072023c796850504a213a40f0817d0af209aa02cc013008a294c53d80090042058c00b801900b2292401c850509d2016c27583db0555016e1b586ca80b3004c00482730b32025484b4045802616e4754804500260024010827300b20bd403890630cad016600b85bb00f2426400580a91e862c62022c013002e16ec004802104e6133c1f685c505ea) (q (ReplayFast.packedGroup 6 0x340b682370a7a015496989f703bd001e03b800b00ca00040d98047000a00346d590ed00a2007c0c4812d090a396c0048fa3030e027a000c0030002001c0f4801700ee0194002800d00f6003c22e807502da11a40c98229012e366c12a8da2802300e40148775051a36f431d8022801f000c0008d3d00f636040f48007002e01dc0328005001a01b403e81930022003c0fe81a71b46366c11788e7011a039c3e6400f8002005c032800b042e01c405680ab004e027c16684a7001d00460008007002e000c0088217015a006a008c00300023604003801700ee001400681fd1b46069c6cd822f00221f3c49780e711d50046006800500ee004496187d312662cdc477401180ee01940028025051a02cc3e4400180ee0014006800b04021c24933800100ca4524109801302f60042009c2571d05004600b803900ee0194002800d00521dd4043400980ca0d6463d90310946005c0018034800f000c008800700123602008c4a30956002c216843b015e0b34100800f800601946dd80e51b7a36c431e803c8013002c03284ab000601dc158800d17a201e41d48345000e36cc6a88d3d0082031409286810cb206740cf800121f6366a003c06507520054006807700f22f4484784a30956005c002914900e60324210835f0152008c0ae805f02d6072497d8d4901ce0c3c0514003802e000c032800918f6001400680771b5610b422084ab072a01846e8846908e245bc1fc85b7017204fc157806d21be06cc003805d00750026001806500460a44004801700ca423c2518005055616c469482c11fc1002603280230522000c84784ab000a01dc009801702ba01b45c480bd009e002401c8757051a2162004c00d01021092001c00300c201dc032800d001200c4007802302da01d4029400f8016005c0178033006200b4001807700ca00140068469001e106420b8dcb1c223df422e83991229003e001806100ee0194002800d003a01a4024807b00da11740ad82248013019400882950526008c00780090276001405981910926028a009c00300c201dc032800d00ea45ba004c00300c201dc032800500160024006803f0026102c03a8f3522de129c0978f390556134c0258ef4801f019400882950526008c00b84690b6e00840af807b008a096c0078fbe8043000c0328011052a0a4c0118077002e11a40318665218a198c85180370086129c1fc800d027e0014015808302c23494010402b80ca11a420582ab08321aec2db83f900ee38ac7138e2d00560d2c17c404387f201dc032800d1d623b5c03a84191c862f846f6403780c201dc032800500160ac400692a9223a048401f8e610186488a008c00b056200442538ed922463cca008c06d001635b47f3806100ee0194002800d009a3fa40088f3300ae3f6402d80370092452c021801c806f019403d806100ee001400680370126117402c405b802e11a202cc003032609841148faa80873f6403d8003006e04ec02480430135015e799807700ca001400689150712106474880371c490046001806100ca0014008404d800601840328005009a00460b6801100f60e24208811a809b019421885cb0eb900460058d6d00c201dc032800d004605b448a804d094204bc008404d80163a441588ed9009a421c95440499c460a54712404580060a5471180438836046a01dce2d10560ada01ac0e5016e36f2008d1df0021002e00b806d007601dc0058019006a04c406b81e9209a079201ac03b00ee482425384ab00ca019c00580a5016222440b680350176010a008c04304f5002e01d814124120034037810d00ca0014033817300720044011828d0e2e002a008c0651122125400880b4801700340cd800b0f664564449403b80da01dc022801700ca015c00c806700920224047803b012101260228065001a04fc02b800503621fc407087ee808b019c0328005008a012404a800a8093016402b8065003206440248506808b016403280570032185c18980450092190a022c00d00ce0014022405980ca019c002801901460164053805b0131016600280a300ce015c00b80650032022c02480bf0182021404e916b0a2e01fc7288059014103060328262817f098c01c408b801a022c3718087851a16fa022c19b008a393a03ec46902a9015e05f807d00ce019401e801700ae2ed41468d1e80af019c032801700be021c03e803d017e06440998057000a030402c80c711f627f407a87c0818f39cc8ac893280b3001402c40c1800a003408987e51cc1017e01e846900be008a02cc067001a016205fc065017e01dc43340bf80ee0014070884880af0194043800d1362145c006800500ae2642043c0650032021c05ec00500ee21040708860811b002c5aa892d051a008c0c98468810f00640068bab1372001405e8b5880fb0064006800500ca01dc051807d011a021c04480bd81ea45da03ec0050146016c03e4097817e025a01cc00d000a01dc01c409581c2281a02cc0950c0a489406c404980b2012205bc03d0566168c5cd40b3801a02ca05ac0770261009e238932b0201003e00780268167003c0d64047801e011a057c00f035502b600786fa8157003c3d540a9801e47aa004c61d0011029e0078aa48147003c0ee40a1801e2a2a04fc00f064502760078aae8133003c5514097801e0a0a048c00f102d023e0078810811b) (ReplayFast.packedGroup 2 0x1ac03380190002083400b800300ee0194002800d000e34f40088003002e0194004800f1ba2002a007c00300ca002425180170b6200d2004c00100ca0014007816d001214f43cd400f8006005c032800708d2403404b800b9b4616dc12d8dbc8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33255 : (runProg 6 (evenMask 217) (s33255,get4 s33255 0) p33255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s33255 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4819 u93 93),Z7790,(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5483,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1937,Z6052,Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R Z6933 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4944,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1228,(R Z5594 u117 117),Z1228,Z1228⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6354,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3424,Z7112,Z3424,Z3424⟩⟩,⟨⟨Z480,(R (R Z5231 u93 93) u117 117),Z480,Z480⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5701 u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2454,Z6582,Z2454,Z2454⟩,⟨Z4076,Z7321,Z4076,Z4076⟩⟩,⟨⟨(R u71 Z746 71),(R Z5371 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R Z5831 u127 127),Z1755,Z1755⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6796 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z4578,Z7581,Z4578,Z4578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z5509 u93 93),Z1032,Z1032⟩,⟨(R Z1972 u110 110),Z6126,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3059 121),(R Z6992 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4979,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5630 u60 60),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6416,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3495,Z7149,Z3495,Z3495⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R Z5257 u127 127),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5732,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6688,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4304,(R Z7422 u80 80),Z4304,Z4304⟩⟩,⟨⟨(R u65 Z843 65),Z5398,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1802 107),(R Z5851 u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2827,Z6824,Z2827,Z2827⟩,⟨(R Z4722 u60 60),Z7636,(R Z4722 u60 60),(R Z4722 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z5532 u93 93),Z1108,Z1108⟩,⟨Z2030,Z6200,Z2030,Z2030⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7042,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z386 u80 80),(R Z5020 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1373,(R (R Z5652 u60 60) u127 127),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6472,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3670,Z7216,Z3670,Z3670⟩⟩,⟨⟨(R u108 Z581 108),Z5300,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5769,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2613,Z6740,Z2613,Z2613⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7460 u80 80),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨(R u84 Z892 84),(R Z5415 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 Z1850 116),(R (R Z5870 u117 117) u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6849,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨Z4769,(R Z7692 u28 28),Z4769,Z4769⟩⟩⟩,⟨⟨⟨Z141,Z4889,Z141,Z141⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5567 u93 93),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2071,Z6292,Z2071,Z2071⟩,⟨Z3327,(R (R Z7072 u28 28) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z452,Z5196,Z452,Z452⟩,⟨(R u84 Z1425 84),Z5684,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u110 110),Z6530,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3984,Z7257,Z3984,Z3984⟩⟩,⟨⟨Z652,Z5344,Z652,Z652⟩,⟨Z1712,(R Z5786 u60 60),Z1712,Z1712⟩,⟨(R u116 Z2693 116),(R Z6769 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4490,(R Z7523 u28 28),Z4490,Z4490⟩⟩,⟨⟨Z917,Z5444,Z917,Z917⟩,⟨(R (R Z1894 u5 5) u39 39),Z5988,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u57 Z2939 57),Z6889,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4796,(R Z7747 u28 28),Z4796,Z4796⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4824 u60 60) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1010 84),(R Z5492 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6060,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2963 121),(R Z6938 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,Z4949,Z287,Z287⟩,⟨(R u57 Z1242 57),Z5598,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z6362 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,Z7122,Z3430,Z3430⟩⟩,⟨⟨Z484,Z5239,Z484,Z484⟩,⟨Z1553,(R Z5705 u60 60),Z1553,Z1553⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6602,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R Z4108 u117 117),Z7346,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R Z754 u80 80),Z5377,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1759,(R Z5836 u127 127),Z1759,Z1759⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6808 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4632,(R Z7590 u28 28),Z4632,Z4632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4845 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5516 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1976 u110 110),Z6138,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u108 Z3116 108),(R Z6996 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z324 71),Z4988,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1336 u94 94),(R Z5636 u60 60),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6424,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3613,(R Z7173 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u107 Z526 107),Z5270,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1606,(R Z5745 u60 60),Z1606,Z1606⟩,⟨Z2560,(R Z6716 u80 80),Z2560,Z2560⟩,⟨Z4322,(R Z7436 u80 80),Z4322,Z4322⟩⟩,⟨⟨(R u65 Z851 65),(R Z5402 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5855 u60 60),Z1814,Z1814⟩,⟨Z2836,Z6832,Z2836,Z2836⟩,⟨(R Z4737 u93 93),(R Z7644 u28 28),(R Z4737 u93 93),(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4867 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,(R (R Z5540 u60 60) u93 93),Z1121,Z1121⟩,⟨Z2047,Z6232,Z2047,Z2047⟩,⟨(R u126 Z3302 126),Z7050,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5032 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R Z5659 u117 117),Z1384,Z1384⟩,⟨(R u108 Z2281 108),Z6492,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3692,Z7222,Z3692,Z3692⟩⟩,⟨⟨(R Z593 u80 80),(R Z5307 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1666 1),(R Z5773 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6747,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4422,(R Z7469 u80 80),Z4422,Z4422⟩⟩,⟨⟨Z899,(R Z5421 u93 93),Z899,Z899⟩,⟨(R u108 Z1855 108),Z5958,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2909 116),Z6856,(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨Z4777,Z7707,Z4777,Z4777⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4896 u60 60),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z1182,(R (R Z5576 u93 93) u127 127),Z1182,Z1182⟩,⟨Z2077,(R Z6306 u80 80),Z2077,Z2077⟩,⟨Z3355,(R Z7077 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z459,(R Z5204 u117 117),Z459,Z459⟩,⟨(R u84 Z1429 84),(R Z5689 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,(R Z6538 u28 28),Z2401,Z2401⟩,⟨Z4006,Z7269,Z4006,Z4006⟩⟩,⟨⟨Z663,Z5349,Z663,Z663⟩,⟨Z1726,(R Z5819 u117 117),Z1726,Z1726⟩,⟨(R u116 Z2697 116),Z6774,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨(R Z4506 u60 60),Z7534,(R Z4506 u60 60),(R Z4506 u60 60)⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5451,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1899,Z5998,Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z6894,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4800,(R Z7753 u28 28),Z4800,Z4800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5498 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1956,Z6082,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z291,Z4953,Z291,Z291⟩,⟨(R u121 Z1271 121),Z5610,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6384,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3446,(R Z7130 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z488,(R Z5246 u127 127),Z488,Z488⟩,⟨(R u23 Z1558 23),Z5710,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u108 Z2497 108),Z6632,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R Z4120 u127 127),(R Z7357 u28 28),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨Z777,(R Z5381 u127 127),Z777,Z777⟩,⟨Z1763,(R Z5842 u127 127),Z1763,Z1763⟩,⟨(R u126 Z2812 126),Z6812,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4654,(R Z7596 u28 28),Z4654,Z4654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5524 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z6172,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3197 126),Z7008,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5000 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5641 u60 60),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6440,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3642,(R (R Z7192 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z540,(R Z5275 u60 60),Z540,Z540⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5752 u60 60) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6723,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4350,(R (R Z7445 u28 28) u80 80),Z4350,Z4350⟩⟩,⟨⟨Z859,(R Z5407 u127 127),Z859,Z859⟩,⟨Z1825,(R (R Z5859 u117 117) u127 127),Z1825,Z1825⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6839 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4743,(R Z7651 u28 28),Z4743,Z4743⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4879 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R Z5548 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6248,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u126 Z3306 126),(R Z7058 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5037,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,Z5664,Z1390,Z1390⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3756,Z7241,Z3756,Z3756⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5312 u60 60) u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u65 Z1694 65),(R Z5778 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2644 116),(R Z6754 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4470,(R Z7480 u80 80),Z4470,Z4470⟩⟩,⟨⟨(R u84 Z904 84),(R Z5428 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1859 108),Z5968,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2916 116),Z6862,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4782 u60 60),(R Z7735 u28 28),(R Z4782 u60 60),(R Z4782 u60 60)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4901 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R Z5580 u93 93) u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2081,(R Z6316 u80 80),Z2081,Z2081⟩,⟨Z3373,Z7089,Z3373,Z3373⟩⟩,⟨⟨Z469,(R Z5208 u93 93),Z469,Z469⟩,⟨(R u84 Z1434 84),Z5693,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),(R Z6550 u28 28),(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,⟨Z4024,(R Z7294 u80 80),Z4024,Z4024⟩⟩,⟨⟨Z683,Z5358,Z683,Z683⟩,⟨Z1739,Z5823,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6782 u80 80),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z4524,Z7543,Z4524,Z4524⟩⟩,⟨⟨(R u84 Z997 84),(R Z5462 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1920 u117 117),Z6008,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),Z6910,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4807,Z7769,Z4807,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4836 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5504 u60 60) u117 117),Z1023,Z1023⟩,⟨Z1963,(R Z6112 u80 80),Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z6964,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z295,(R Z4966 u93 93),Z295,Z295⟩,⟨Z1288,(R Z5616 u127 127),Z1288,Z1288⟩,⟨(R u108 Z2177 108),Z6408,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3471,Z7137,Z3471,Z3471⟩⟩,⟨⟨Z492,Z5253,Z492,Z492⟩,⟨Z1566,(R Z5715 u60 60),Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6650,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4240 u117 117),(R Z7414 u80 80),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z5394,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5846 u127 127),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u126 Z2818 126),Z6818,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4688 u60 60),Z7605,(R Z4688 u60 60),(R Z4688 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4857 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5528 u93 93) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),Z6188,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7016,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z5015,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R Z5646 u127 127),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6452,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3651,(R Z7197 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z551,Z5289,Z551,Z551⟩,⟨Z1650,Z5765,Z1650,Z1650⟩,⟨Z2596,Z6735,Z2596,Z2596⟩,⟨(R Z4374 u93 93),(R (R Z7450 u28 28) u80 80),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5411 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1846 108),(R (R Z5864 u60 60) u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6843 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4747 u117 117),Z7662,(R Z4747 u117 117),(R Z4747 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5561 u93 93),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2067,Z6266,Z2067,Z2067⟩,⟨Z3319,Z7063,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z5049 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1421,Z5669,Z1421,Z1421⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6512,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3866,(R Z7250 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z647,(R Z5328 u93 93),Z647,Z647⟩,⟨(R u65 Z1701 65),(R Z5782 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),Z6761,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4482,(R Z7502 u28 28),Z4482,Z4482⟩⟩,⟨⟨Z908,Z5437,Z908,Z908⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5978,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2922 116),Z6869,(R u116 Z2922 116),(R u116 Z2922 116)⟩,⟨Z4791,(R Z7741 u28 28),Z4791,Z4791⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4932,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,(R (R Z5584 u60 60) u93 93),Z1223,Z1223⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6346 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3412,Z7100,Z3412,Z3412⟩⟩,⟨⟨Z476,(R Z5220 u60 60),Z476,Z476⟩,⟨Z1439,(R Z5697 u127 127),Z1439,Z1439⟩,⟨(R u107 Z2434 107),(R Z6568 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨(R Z4044 u60 60),(R Z7299 u80 80),(R Z4044 u60 60),(R Z4044 u60 60)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5362 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1746,(R Z5827 u127 127),Z1746,Z1746⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6786 u80 80),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨(R Z4548 u60 60),Z7567,(R Z4548 u60 60),(R Z4548 u60 60)⟩⟩,⟨⟨(R u84 Z1001 84),Z5470,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z6026,Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z6923,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4814 u93 93),Z7779,(R Z4814 u93 93),(R Z4814 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4820 u93 93),Z7798,(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),Z5485,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6054,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),(R Z6934 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),Z4946,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R Z1232 u87 87),Z5595,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6356,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3425,(R Z7118 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z481,(R (R Z5233 u60 60) u93 93),Z481,Z481⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5702 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2463,Z6584,Z2463,Z2463⟩,⟨Z4080,(R Z7322 u28 28),Z4080,Z4080⟩⟩,⟨⟨(R u71 Z748 71),Z5374,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R Z5832 u117 117),Z1756,Z1756⟩,⟨(R u116 Z2713 116),Z6801,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨(R Z4582 u60 60),Z7582,(R Z4582 u60 60),(R Z4582 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1038 23),(R Z5511 u93 93),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z1973,(R Z6130 u28 28),Z1973,Z1973⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6993 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4983,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1317,Z5632,Z1317,Z1317⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6418,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3503,Z7153,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),Z5258,(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5736 u60 60),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6708,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4306 u60 60),(R Z7429 u80 80),(R Z4306 u60 60),(R Z4306 u60 60)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5399 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,(R (R Z5852 u60 60) u127 127),Z1803,Z1803⟩,⟨Z2830,(R Z6829 u28 28),Z2830,Z2830⟩,⟨(R Z4724 u60 60),Z7637,(R Z4724 u60 60),(R Z4724 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4864 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5537 u93 93),Z1114,Z1114⟩,⟨Z2041,Z6202,Z2041,Z2041⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7043 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z387,Z5029,Z387,Z387⟩,⟨Z1375,Z5656,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6474,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3689,(R Z7217 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u108 Z582 108),(R Z5301 u60 60),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5770 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2629,Z6741,Z2629,Z2629⟩,⟨(R Z4412 u93 93),(R Z7461 u80 80),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5416 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1851,(R (R (R Z5871 u60 60) u117 117) u127 127),Z1851,Z1851⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6851,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨(R Z4770 u93 93),(R Z7696 u28 28),(R Z4770 u93 93),(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4891,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5570 u60 60) u93 93),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2072,(R Z6298 u80 80),Z2072,Z2072⟩,⟨Z3351,(R Z7073 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z453,Z5200,Z453,Z453⟩,⟨Z1426,(R Z5685 u60 60),Z1426,Z1426⟩,⟨(R Z2345 u110 110),Z6532,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3992,Z7258,Z3992,Z3992⟩⟩,⟨⟨Z653,Z5345,Z653,Z653⟩,⟨Z1720,(R Z5787 u127 127),Z1720,Z1720⟩,⟨(R u116 Z2694 116),Z6770,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z4494,(R Z7524 u28 28),Z4494,Z4494⟩⟩,⟨⟨(R u23 Z928 23),Z5448,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z5990 u28 28),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u57 Z2941 57),Z6890,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4797 u60 60),(R Z7748 u28 28),(R Z4797 u60 60),(R Z4797 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4825 u93 93) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5495 u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1951,(R Z6064 u28 28),Z1951,Z1951⟩,⟨(R u121 Z2964 121),(R Z6939 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z288,(R Z4950 u60 60),Z288,Z288⟩,⟨(R u57 Z1248 57),Z5605,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z6364 u28 28),Z2136,Z2136⟩,⟨Z3441,Z7123,Z3441,Z3441⟩⟩,⟨⟨Z485,(R Z5243 u117 117),Z485,Z485⟩,⟨Z1554,(R Z5706 u127 127),Z1554,Z1554⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z6610,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z4112,(R Z7353 u28 28),Z4112,Z4112⟩⟩,⟨⟨Z770,(R Z5378 u117 117),Z770,Z770⟩,⟨Z1760,(R (R Z5837 u60 60) u127 127),Z1760,Z1760⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6809,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4636 u117 117),(R Z7591 u28 28),(R Z4636 u117 117),(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4846,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5517 u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2007 71),Z6142,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6998 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4989 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1337 u94 94),Z5638,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6428,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3632,Z7176,Z3632,Z3632⟩⟩,⟨⟨(R u107 Z529 107),Z5271,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1614,(R (R Z5748 u60 60) u117 117),Z1614,Z1614⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6718,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4332,(R Z7437 u80 80),Z4332,Z4332⟩⟩,⟨⟨(R u65 Z853 65),(R Z5404 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5856 u127 127),Z1818,Z1818⟩,⟨(R u23 Z2838 23),Z6834,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨Z4738,(R Z7645 u28 28),Z4738,Z4738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),(R (R Z5541 u93 93) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6236 u80 80),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u126 Z3303 126),(R Z7053 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z402 1),Z5033,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1386,Z5660,Z1386,Z1386⟩,⟨(R u108 Z2282 108),(R Z6494 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3696,Z7227,Z3696,Z3696⟩⟩,⟨⟨Z599,(R (R Z5308 u60 60) u117 117),Z599,Z599⟩,⟨(R u1 Z1672 1),Z5774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2640 116),(R Z6749 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4426,(R Z7471 u80 80),Z4426,Z4426⟩⟩,⟨⟨(R u84 Z901 84),(R Z5425 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 Z1856 116),Z5960,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2910 116),Z6857,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4778,Z7713,Z4778,Z4778⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4897 u127 127),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u23 Z1184 23),(R (R Z5577 u93 93) u117 117),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z2078,(R Z6308 u80 80),Z2078,Z2078⟩,⟨Z3357,Z7082,Z3357,Z3357⟩⟩,⟨⟨Z461,Z5205,Z461,Z461⟩,⟨(R u84 Z1431 84),Z5690,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2404,(R Z6542 u28 28),Z2404,Z2404⟩,⟨Z4010,Z7273,Z4010,Z4010⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5350 u60 60),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1729,Z5820,Z1729,Z1729⟩,⟨(R u116 Z2698 116),Z6778,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨(R Z4510 u127 127),Z7538,(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩,⟨⟨(R u84 Z945 84),(R Z5452 u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,Z6000,Z1902,Z1902⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6901,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨Z4801,(R Z7754 u28 28),Z4801,Z4801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5501 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1957,Z6100,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6950,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z292,Z4959,Z292,Z292⟩,⟨(R u121 Z1276 121),Z5612,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6400,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3449,(R Z7132 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z489,Z5247,Z489,Z489⟩,⟨Z1560,Z5712,Z1560,Z1560⟩,⟨(R (R Z2504 u80 80) u110 110),Z6634,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨(R Z4200 u93 93),Z7383,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z5391,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1764,(R Z5843 u117 117),Z1764,Z1764⟩,⟨(R u126 Z2813 126),Z6813,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4666 u60 60),Z7597,(R Z4666 u60 60),(R Z4666 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4852,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5525 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6176 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3200 126),Z7009,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5001 u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1358,(R Z5642 u127 127),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6446,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3644,(R Z7194 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z546,(R Z5276 u127 127),Z546,Z546⟩,⟨Z1637,Z5762,Z1637,Z1637⟩,⟨(R u116 Z2587 116),Z6724,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨(R Z4362 u60 60),(R (R Z7446 u28 28) u80 80),(R Z4362 u60 60),(R Z4362 u60 60)⟩⟩,⟨⟨Z864,(R Z5408 u117 117),Z864,Z864⟩,⟨Z1831,(R Z5860 u60 60),Z1831,Z1831⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6840 u28 28),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4744,Z7652,Z4744,Z4744⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),(R (R Z5549 u60 60) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2057,Z6252,Z2057,Z2057⟩,⟨(R Z3315 u127 127),Z7059,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z5039,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5665,Z1391,Z1391⟩,⟨Z2310,Z6504,Z2310,Z2310⟩,⟨Z3757,Z7243,Z3757,Z3757⟩⟩,⟨⟨Z629,Z5319,Z629,Z629⟩,⟨(R u65 Z1695 65),(R Z5779 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),Z6756,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4472,(R Z7482 u80 80),Z4472,Z4472⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5429 u60 60) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1860 116),(R Z5970 u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2917 116),Z6864,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z4783 u127 127),(R Z7736 u28 28),(R Z4783 u127 127),(R Z4783 u127 127)⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4903 u60 60) u127 127),Z189,Z189⟩,⟨(R u84 Z1219 84),(R (R Z5581 u93 93) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2082,(R Z6324 u80 80),Z2082,Z2082⟩,⟨Z3375,Z7096,Z3375,Z3375⟩⟩,⟨⟨Z470,Z5209,Z470,Z470⟩,⟨(R u84 Z1435 84),(R Z5694 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2428 107),(R Z6552 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z4026,(R Z7295 u80 80),Z4026,Z4026⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5359 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1740,(R Z5824 u117 117),Z1740,Z1740⟩,⟨(R u116 Z2703 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4528,Z7547,Z4528,Z4528⟩⟩,⟨⟨(R u84 Z998 84),Z5465,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1921 u117 117),Z6010,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2952 121),Z6919,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4811 u60 60),Z7771,(R Z4811 u60 60),(R Z4811 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4837 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1024 23),(R (R Z5505 u117 117) u127 127),(R u23 Z1024 23),(R u23 Z1024 23)⟩,⟨Z1966,Z6118,Z1966,Z1966⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6972 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z296,(R Z4971 u93 93),Z296,Z296⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5625,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2187 u110 110),(R Z6410 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3472,Z7140,Z3472,Z3472⟩⟩,⟨⟨Z493,(R Z5254 u117 117),Z493,Z493⟩,⟨(R u23 Z1571 23),Z5725,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u57 Z2518 57),Z6652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4246 u60 60),(R Z7415 u80 80),(R Z4246 u60 60),(R Z4246 u60 60)⟩⟩,⟨⟨Z811,(R Z5395 u60 60),Z811,Z811⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R Z5847 u117 117),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R Z2821 u117 117),(R Z6819 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4698,Z7607,Z4698,Z4698⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5529 u93 93),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),Z6190,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3228,Z7022,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z366 71),Z5016,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,(R (R Z5648 u60 60) u117 117),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6456 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3661,(R Z7201 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z557,(R Z5290 u60 60),Z557,Z557⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5766 u60 60),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2598 116),Z6737,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨(R Z4376 u93 93),(R (R Z7452 u28 28) u80 80),(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩,⟨⟨(R Z887 u20 20),(R Z5412 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u116 Z1847 116),(R Z5866 u60 60),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2878,(R Z6845 u28 28),Z2878,Z2878⟩,⟨Z4748,Z7672,Z4748,Z4748⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5563 u93 93),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2068,Z6268,Z2068,Z2068⟩,⟨Z3321,(R Z7069 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5052 u60 60) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),(R Z5670 u60 60),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,Z6514,Z2332,Z2332⟩,⟨Z3868,(R Z7252 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z649 u93 93),(R Z5332 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5783 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6763,Z2651,Z2651⟩,⟨Z4484,(R Z7512 u28 28),Z4484,Z4484⟩⟩,⟨⟨Z909,Z5438,Z909,Z909⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R u116 Z2923 116),Z6877,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨Z4793,(R Z7742 u28 28),Z4793,Z4793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4934,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R (R (R Z5586 u60 60) u93 93) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2115 121),(R Z6348 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,Z7102,Z3413,Z3413⟩⟩,⟨⟨Z477,(R Z5221 u127 127),Z477,Z477⟩,⟨(R u84 Z1440 84),(R Z5698 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2438 107),Z6572,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z4048 u127 127),(R Z7300 u80 80),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5366,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1750,(R Z5828 u117 117),Z1750,Z1750⟩,⟨(R u116 Z2709 116),(R Z6787 u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z4562,(R Z7568 u28 28),Z4562,Z4562⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5471 u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,Z6034,Z1925,Z1925⟩,⟨(R u121 Z2956 121),Z6924,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4815 u93 93),Z7781,(R Z4815 u93 93),(R Z4815 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4822 u93 93) u117 117),Z7800,(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),(R Z5486 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6056,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z4947,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1235,(R Z5596 u60 60),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6358,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3427,Z7120,Z3427,Z3427⟩⟩,⟨⟨Z482,(R (R Z5234 u93 93) u127 127),Z482,Z482⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5703 u60 60) u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6592,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z4092,Z7325,Z4092,Z4092⟩⟩,⟨⟨(R u71 Z749 71),Z5375,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R (R Z5833 u60 60) u117 117),Z1757,Z1757⟩,⟨Z2735,Z6806,Z2735,Z2735⟩,⟨(R Z4584 u60 60),(R Z7588 u28 28),(R Z4584 u60 60),(R Z4584 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5513 u93 93),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1974 u110 110),(R Z6132 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6994 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4985,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1322,Z5633,Z1322,Z1322⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6420,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R Z5266 u60 60),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5738,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4308 u60 60),(R (R Z7434 u28 28) u80 80),(R Z4308 u60 60),(R Z4308 u60 60)⟩⟩,⟨⟨(R u65 Z847 65),Z5400,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),(R Z5853 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u23 Z2832 23),Z6830,(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨(R (R Z4732 u60 60) u127 127),Z7640,(R (R Z4732 u60 60) u127 127),(R (R Z4732 u60 60) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4865,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R (R Z5538 u93 93) u117 117),Z1115,Z1115⟩,⟨Z2042,Z6214,Z2042,Z2042⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7046,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z389 1),Z5030,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,Z5657,Z1379,Z1379⟩,⟨(R u108 Z2279 108),Z6476,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3690,Z7219,Z3690,Z3690⟩⟩,⟨⟨(R u108 Z587 108),(R Z5303 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1659,Z5771,Z1659,Z1659⟩,⟨Z2632,Z6743,Z2632,Z2632⟩,⟨(R (R Z4416 u60 60) u93 93),(R Z7463 u80 80),(R (R Z4416 u60 60) u93 93),(R (R Z4416 u60 60) u93 93)⟩⟩,⟨⟨Z895,(R (R Z5417 u60 60) u127 127),Z895,Z895⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5872 u60 60) u127 127),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6853,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨Z4772,Z7697,Z4772,Z4772⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4892 u60 60),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5574 u93 93),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2073,(R Z6300 u80 80),Z2073,Z2073⟩,⟨Z3352,(R Z7074 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z455,Z5201,Z455,Z455⟩,⟨Z1427,(R Z5686 u127 127),Z1427,Z1427⟩,⟨(R Z2346 u110 110),(R Z6534 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3996 u93 93),Z7265,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z654,Z5347,Z654,Z654⟩,⟨Z1723,(R (R Z5788 u60 60) u127 127),Z1723,Z1723⟩,⟨(R u116 Z2695 116),Z6771,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R Z4498 u117 117),(R Z7526 u28 28),(R Z4498 u117 117),(R Z4498 u117 117)⟩⟩,⟨⟨Z932,Z5449,Z932,Z932⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5992 u28 28),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u57 Z2945 57),(R Z6891 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4798 u127 127),(R Z7749 u28 28),(R Z4798 u127 127),(R Z4798 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5496,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1953,Z6068,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6941 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,(R Z4951 u127 127),Z289,Z289⟩,⟨(R u121 Z1265 121),(R Z5606 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6368,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3443,(R Z7128 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z486,Z5244,Z486,Z486⟩,⟨(R u23 Z1555 23),(R (R Z5707 u60 60) u127 127),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u108 Z2485 108),Z6618,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨(R Z4114 u60 60),(R Z7354 u28 28),(R Z4114 u60 60),(R Z4114 u60 60)⟩⟩,⟨⟨Z771,Z5379,Z771,Z771⟩,⟨Z1761,(R Z5839 u117 117),Z1761,Z1761⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6810,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4644 u60 60),(R Z7592 u28 28),(R Z4644 u60 60),(R Z4644 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z4847 u60 60),Z35,Z35⟩,⟨Z1076,(R (R Z5519 u60 60) u93 93),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6150,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7000 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4990 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1339 u94 94),(R Z5639 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6430,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3633,Z7177,Z3633,Z3633⟩⟩,⟨⟨(R u107 Z535 107),Z5272,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5750 u60 60),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6720,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4340,(R Z7439 u80 80),Z4340,Z4340⟩⟩,⟨⟨(R u65 Z854 65),Z5405,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z5857 u117 117),Z1819,Z1819⟩,⟨(R u23 Z2840 23),Z6836,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨Z4739,(R Z7646 u28 28),Z4739,Z4739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R Z5544 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6240,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u126 Z3304 126),Z7055,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5034 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5661 u60 60),Z1388,Z1388⟩,⟨(R u108 Z2286 108),(R Z6496 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3750,Z7233,Z3750,Z3750⟩⟩,⟨⟨Z609,(R (R Z5309 u117 117) u127 127),Z609,Z609⟩,⟨(R u65 Z1689 65),Z5776,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2642 116),Z6751,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R Z4462 u60 60),(R Z7474 u80 80),(R Z4462 u60 60),(R Z4462 u60 60)⟩⟩,⟨⟨(R u84 Z902 84),(R Z5426 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1857,Z5962,Z1857,Z1857⟩,⟨(R u116 Z2911 116),Z6858,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4779,(R Z7733 u28 28),Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4898 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u23 Z1191 23),(R Z5578 u93 93),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2079,(R (R Z6310 u28 28) u80 80),Z2079,Z2079⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩,⟨⟨Z462,(R Z5206 u60 60),Z462,Z462⟩,⟨Z1432,(R Z5691 u60 60),Z1432,Z1432⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),(R Z6544 u28 28),(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,⟨Z4020,Z7275,Z4020,Z4020⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5352,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1732,(R Z5821 u60 60),Z1732,Z1732⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6779 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4514,Z7539,Z4514,Z4514⟩⟩,⟨⟨(R u84 Z952 84),(R Z5453 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1908,Z6002,Z1908,Z1908⟩,⟨(R u121 Z2949 121),(R Z6907 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4802,(R Z7760 u28 28),Z4802,Z4802⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5502 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1960,Z6104,Z1960,Z1960⟩,⟨(R u57 Z3029 57),Z6952,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z293,(R Z4964 u60 60),Z293,Z293⟩,⟨(R u121 Z1277 121),Z5614,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2164 108),Z6404,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3469,(R Z7134 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z490,Z5248,Z490,Z490⟩,⟨(R u23 Z1562 23),(R Z5713 u117 117),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2507,Z6636,Z2507,Z2507⟩,⟨Z4224,(R Z7406 u80 80),Z4224,Z4224⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5392,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1765,Z5844,Z1765,Z1765⟩,⟨(R u126 Z2815 126),Z6815,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4682,Z7600,Z4682,Z4682⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4853,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R Z5526 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6182,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),Z7011,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5010 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5644,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6448,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3645,(R Z7195 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z547,Z5285,Z547,Z547⟩,⟨Z1639,Z5763,Z1639,Z1639⟩,⟨(R u116 Z2589 116),Z6732,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨(R Z4364 u60 60),(R (R Z7447 u28 28) u80 80),(R Z4364 u60 60),(R Z4364 u60 60)⟩⟩,⟨⟨Z869,Z5409,Z869,Z869⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z5861 u127 127),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6841 u28 28),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4745,Z7655,Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4881 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R Z5550 u93 93) u127 127),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2058,(R Z6256 u28 28),Z2058,Z2058⟩,⟨Z3317,Z7060,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z5040 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z5666,Z1392,Z1392⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6506,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3823,(R Z7248 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z632,(R Z5323 u117 117),Z632,Z632⟩,⟨(R u65 Z1698 65),Z5780,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2646 116),Z6757,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4474,(R Z7491 u28 28),Z4474,Z4474⟩⟩,⟨⟨(R u84 Z906 84),Z5431,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5972 u80 80),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2920,Z6866,Z2920,Z2920⟩,⟨Z4787,(R Z7738 u28 28),Z4787,Z4787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4927,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z5582 u60 60) u93 93) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,(R Z6330 u80 80),Z2083,Z2083⟩,⟨Z3376,(R Z7097 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z472,Z5210,Z472,Z472⟩,⟨(R u84 Z1437 84),Z5695,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2429,(R Z6560 u28 28),Z2429,Z2429⟩,⟨Z4038,(R (R Z7297 u28 28) u80 80),Z4038,Z4038⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5360,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1743,Z5825,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6784 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z4530,Z7549,Z4530,Z4530⟩⟩,⟨⟨(R u84 Z999 84),Z5466,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1922 u117 117),Z6012,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2953 121),Z6920,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4812 u127 127),Z7775,(R Z4812 u127 127),(R Z4812 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4838,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1025 23),(R Z5506 u60 60),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1969,Z6120,Z1969,Z1969⟩,⟨(R u121 Z3048 121),(R Z6982 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z297,(R (R Z4977 u60 60) u93 93),Z297,Z297⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5627,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6412 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3475,Z7145,Z3475,Z3475⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5255,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1585,Z5726,Z1585,Z1585⟩,⟨(R u121 Z2535 121),Z6656,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4248 u60 60),(R Z7416 u80 80),(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5396 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R Z5848 u60 60) u117 117),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨Z2825,Z6821,Z2825,Z2825⟩,⟨(R Z4702 u60 60),Z7613,(R Z4702 u60 60),(R Z4702 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R Z5530 u60 60) u93 93),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z7037,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z367 71),Z5018,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1370,(R (R Z5649 u117 117) u127 127),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6460,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3663,Z7208,Z3663,Z3663⟩⟩,⟨⟨Z575,Z5292,Z575,Z575⟩,⟨(R Z1654 u94 94),(R Z5767 u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2602 116),(R Z6738 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R Z4392 u93 93),(R Z7453 u80 80),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5413 u60 60) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1848,(R (R Z5868 u60 60) u127 127),Z1848,Z1848⟩,⟨Z2888,(R Z6847 u28 28),Z2888,Z2888⟩,⟨(R Z4749 u60 60),(R Z7688 u28 28),(R Z4749 u60 60),(R Z4749 u60 60)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5564 u60 60) u93 93),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2069,Z6272,Z2069,Z2069⟩,⟨Z3322,(R Z7070 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z440,(R Z5054 u60 60),Z440,Z440⟩,⟨Z1423,(R Z5671 u127 127),Z1423,Z1423⟩,⟨Z2336,Z6516,Z2336,Z2336⟩,⟨Z3976,(R Z7254 u28 28),Z3976,Z3976⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5338 u60 60) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),(R (R Z5784 u60 60) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z6764 u80 80),Z2658,Z2658⟩,⟨Z4486,Z7513,Z4486,Z4486⟩⟩,⟨⟨Z910,(R Z5439 u117 117),Z910,Z910⟩,⟨Z1879,Z5984,Z1879,Z1879⟩,⟨Z2924,Z6882,Z2924,Z2924⟩,⟨Z4794,(R Z7743 u28 28),Z4794,Z4794⟩⟩⟩,⟨⟨⟨Z247,(R Z4935 u60 60),Z247,Z247⟩,⟨(R u84 Z1225 84),Z5588,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),Z6350,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,Z7106,Z3415,Z3415⟩⟩,⟨⟨Z478,(R Z5222 u93 93),Z478,Z478⟩,⟨Z1443,Z5699,Z1443,Z1443⟩,⟨(R u107 Z2440 107),Z6576,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z4056,(R Z7301 u80 80),Z4056,Z4056⟩⟩,⟨⟨(R u71 Z742 71),(R Z5369 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,Z5829,Z1752,Z1752⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6788 u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z4564,Z7572,Z4564,Z4564⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5472 u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1928,Z6046,Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z6925,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4816 u93 93),Z7786,(R Z4816 u93 93),(R Z4816 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4823 u93 93),Z7809,(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5488,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6058,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),(R Z6937 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z4948 u117 117),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u57 Z1239 57),(R Z5597 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6360,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,Z7121,Z3428,Z3428⟩⟩,⟨⟨Z483,Z5235,Z483,Z483⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5704 u117 117) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6600,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z4096,Z7332,Z4096,Z4096⟩⟩,⟨⟨(R u71 Z751 71),Z5376,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z5835 u60 60),Z1758,Z1758⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6807,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4624,(R Z7589 u28 28),Z4624,Z4624⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4844,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5515 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z1975 u110 110),Z6136,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z6995 u28 28),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1328,Z5635,Z1328,Z1328⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6422,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3547,Z7164,Z3547,Z3547⟩⟩,⟨⟨Z525,Z5269,Z525,Z525⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5741 u60 60),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z6715,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4320,(R Z7435 u80 80),Z4320,Z4320⟩⟩,⟨⟨(R u65 Z849 65),(R Z5401 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z5854,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u23 Z2834 23),Z6831,(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨Z4736,(R Z7643 u28 28),Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4866 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R Z5539 u93 93),Z1118,Z1118⟩,⟨Z2044,Z6230,Z2044,Z2044⟩,⟨(R u126 Z3301 126),Z7048,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z392 1),Z5031,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,Z5658,Z1381,Z1381⟩,⟨(R u108 Z2280 108),Z6484,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3691,Z7220,Z3691,Z3691⟩⟩,⟨⟨(R u108 Z588 108),(R Z5305 u60 60),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1663 1),(R Z5772 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6745,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨(R (R Z4420 u93 93) u127 127),(R Z7465 u80 80),(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨Z897,(R Z5419 u93 93),Z897,Z897⟩,⟨(R u108 Z1853 108),Z5956,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2905 116),Z6855,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z4776,Z7700,Z4776,Z4776⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4893 u127 127),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5575 u60 60) u93 93),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2076,(R Z6304 u80 80),Z2076,Z2076⟩,⟨Z3353,(R Z7075 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z456,Z5203,Z456,Z456⟩,⟨(R u84 Z1428 84),Z5687,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2347,(R Z6536 u28 28),Z2347,Z2347⟩,⟨Z4002,Z7267,Z4002,Z4002⟩⟩,⟨⟨Z657,(R Z5348 u117 117),Z657,Z657⟩,⟨Z1724,Z5817,Z1724,Z1724⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6772,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4502,(R Z7530 u28 28),Z4502,Z4502⟩⟩,⟨⟨(R u23 Z935 23),(R Z5450 u117 117),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1898,Z5996,Z1898,Z1898⟩,⟨(R u57 Z2946 57),Z6892,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4799 u93 93),(R Z7751 u28 28),(R Z4799 u93 93),(R Z4799 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1013 84),(R Z5497 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1954,Z6074,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6945 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R Z4952 u93 93),Z290,Z290⟩,⟨(R u121 Z1270 121),(R Z5607 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6382,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3445,(R Z7129 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z487,(R Z5245 u60 60),Z487,Z487⟩,⟨Z1557,Z5709,Z1557,Z1557⟩,⟨(R u108 Z2486 108),Z6626,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨(R Z4116 u60 60),(R Z7355 u28 28),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨Z774,(R Z5380 u60 60),Z774,Z774⟩,⟨Z1762,(R Z5841 u60 60),Z1762,Z1762⟩,⟨(R u126 Z2809 126),Z6811,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4650,(R Z7594 u28 28),Z4650,Z4650⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4848 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5521 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6166,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3195 126),Z7004,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4995,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1340 u94 94),Z5640,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2241 107),Z6432,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3641,(R Z7189 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u107 Z538 107),Z5274,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5751 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6721 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4344,(R (R Z7444 u28 28) u80 80),Z4344,Z4344⟩⟩,⟨⟨(R u65 Z856 65),(R Z5406 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R (R Z5858 u60 60) u117 117),Z1822,Z1822⟩,⟨(R u23 Z2843 23),Z6838,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨Z4741,(R Z7647 u28 28),Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R Z5545 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6244,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u126 Z3305 126),Z7056,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5036,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5662 u127 127),Z1389,Z1389⟩,⟨(R u108 Z2294 108),Z6500,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3753,Z7240,Z3753,Z3753⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5310 u60 60),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1692 65),(R Z5777 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2643 116),Z6753,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R Z4468 u127 127),(R Z7478 u80 80),(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5427 u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5964,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2914,Z6860,Z2914,Z2914⟩,⟨Z4781,(R Z7734 u28 28),Z4781,Z4781⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4899 u60 60) u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1197,(R (R Z5579 u60 60) u93 93),Z1197,Z1197⟩,⟨Z2080,(R (R Z6312 u28 28) u80 80),Z2080,Z2080⟩,⟨Z3372,Z7088,Z3372,Z3372⟩⟩,⟨⟨Z467,(R Z5207 u127 127),Z467,Z467⟩,⟨Z1433,(R Z5692 u127 127),Z1433,Z1433⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6548 u28 28),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z4022,Z7284,Z4022,Z4022⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5357,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1734,(R Z5822 u127 127),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6780 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z4516,Z7541,Z4516,Z4516⟩⟩,⟨⟨(R Z969 u87 87),Z5454,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1919,Z6004,Z1919,Z1919⟩,⟨(R u121 Z2950 121),Z6909,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4803,(R Z7762 u28 28),Z4803,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1017 84),(R Z5503 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1962,Z6108,Z1962,Z1962⟩,⟨(R u57 Z3031 57),(R Z6961 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z294,(R Z4965 u127 127),Z294,Z294⟩,⟨(R Z1282 u93 93),(R Z5615 u60 60),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2166 108),Z6406,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3470,(R Z7136 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z491,Z5251,Z491,Z491⟩,⟨(R u23 Z1564 23),Z5714,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u57 Z2509 57),Z6642,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4228,(R (R Z7413 u28 28) u80 80),Z4228,Z4228⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5393 u117 117),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z5845 u60 60),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u126 Z2816 126),Z6817,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4686 u60 60),Z7604,(R Z4686 u60 60),(R Z4686 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4856,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5527 u93 93),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z6184,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z7013,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z363 71),Z5013,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1367 u155 155),(R Z5645 u60 60),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6450,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3647,(R Z7196 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z548,Z5287,Z548,Z548⟩,⟨Z1641,(R Z5764 u117 117),Z1641,Z1641⟩,⟨(R u116 Z2590 116),(R Z6733 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨(R Z4368 u127 127),(R (R Z7448 u28 28) u80 80),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩,⟨⟨Z882,(R Z5410 u60 60),Z882,Z882⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z5862 u60 60) u127 127),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6842 u28 28),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z4746,Z7659,Z4746,Z4746⟩⟩⟩,⟨⟨⟨Z87,(R Z4882 u127 127),Z87,Z87⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5560 u93 93),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2059,Z6260,Z2059,Z2059⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z5045 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,Z5667,Z1393,Z1393⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6508,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3854,(R Z7249 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R Z646 u93 93),(R Z5325 u60 60),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5781 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),Z6759,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4476,Z7494,Z4476,Z4476⟩⟩,⟨⟨Z907,Z5433,Z907,Z907⟩,⟨(R u108 Z1862 108),Z5976,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2921 116),Z6868,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4789,(R Z7740 u28 28),Z4789,Z4789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4931,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1221 84),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2089 57),(R Z6332 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3380,Z7099,Z3380,Z3380⟩⟩,⟨⟨Z473,(R Z5218 u117 117),Z473,Z473⟩,⟨(R u84 Z1438 84),(R Z5696 u60 60),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2432 107),(R Z6566 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R Z4042 u60 60),(R Z7298 u80 80),(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5361 u60 60),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1744,(R Z5826 u60 60),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6785 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨(R Z4546 u60 60),Z7558,(R Z4546 u60 60),(R Z4546 u60 60)⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5468,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1923 u117 117),Z6020,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6922 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4813 u93 93),Z7777,(R Z4813 u93 93),(R Z4813 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1027 23),(R (R Z5508 u60 60) u127 127),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R Z1971 u110 110),Z6124,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6983,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z298,(R (R Z4978 u93 93) u127 127),Z298,Z298⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5629,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6414,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3489,Z7147,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z5256 u60 60),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5730 u60 60),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2541 121),Z6672,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4266,(R Z7418 u80 80),Z4266,Z4266⟩⟩,⟨⟨(R u1 Z817 1),Z5397,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1793 107),(R Z5850 u60 60),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2826,Z6822,Z2826,Z2826⟩,⟨(R (R Z4716 u60 60) u117 117),(R Z7633 u28 28),(R (R Z4716 u60 60) u117 117),(R (R Z4716 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5531 u93 93) u127 127),Z1105,Z1105⟩,⟨Z2024,(R Z6194 u28 28),Z2024,Z2024⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7040,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5019 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R Z5650 u60 60),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6468,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3665,Z7210,Z3665,Z3665⟩⟩,⟨⟨(R u108 Z576 108),(R Z5296 u60 60),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5768,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2611,Z6739,Z2611,Z2611⟩,⟨(R Z4396 u93 93),(R Z7456 u80 80),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5414 u117 117) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1849 108),(R (R Z5869 u60 60) u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6848,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨(R Z4750 u127 127),(R Z7689 u28 28),(R Z4750 u127 127),(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4887 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5566 u93 93),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2070,Z6276,Z2070,Z2070⟩,⟨Z3323,(R Z7071 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z444,(R (R Z5056 u60 60) u127 127),Z444,Z444⟩,⟨Z1424,Z5681,Z1424,Z1424⟩,⟨(R Z2342 u110 110),Z6524,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3982,(R Z7256 u28 28),Z3982,Z3982⟩⟩,⟨⟨(R Z651 u93 93),Z5340,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1706,(R (R Z5785 u117 117) u127 127),Z1706,Z1706⟩,⟨Z2665,Z6766,Z2665,Z2665⟩,⟨Z4488,(R Z7522 u28 28),Z4488,Z4488⟩⟩,⟨⟨Z915,(R Z5441 u60 60),Z915,Z915⟩,⟨(R (R Z1893 u5 5) u39 39),Z5986,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2928,Z6888,Z2928,Z2928⟩,⟨(R Z4795 u117 117),(R Z7745 u28 28),(R Z4795 u117 117),(R Z4795 u117 117)⟩⟩⟩,⟨⟨⟨Z267,(R Z4936 u127 127),Z267,Z267⟩,⟨(R u84 Z1226 84),Z5592,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2119 121),Z6352,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,Z7111,Z3422,Z3422⟩⟩,⟨⟨Z479,(R Z5223 u93 93),Z479,Z479⟩,⟨Z1461,(R Z5700 u60 60),Z1461,Z1461⟩,⟨(R Z2451 u127 127),Z6580,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z4064,(R Z7302 u80 80),Z4064,Z4064⟩⟩,⟨⟨(R u71 Z745 71),Z5370,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R Z5830 u60 60),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6792 u80 80),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z4566,(R Z7578 u28 28),Z4566,Z4566⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5482,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1931,Z6050,Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6927,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4818 u93 93),Z7788,(R Z4818 u93 93),(R Z4818 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33255 ok33255)
