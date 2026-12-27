import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35043 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 972859989193064470) (lf 155653)) (node (lf 15235113123) (lf 8043618180232095678508) (lf 15235113123) (lf 15235113123)) (node (lf 58829040083011) (lf 1144024264971468872) (lf 58829040083011) (lf 58829040083011)) (node (lf 110621361574202983892762670) (lf 1103512763877933126) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000833945388945089052676) (lf 105557411659787) (lf 828755801064947750) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1008911876090232884) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988130267224) (lf 792724797103849480) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85771907383428) (lf 1116998268757737483) (lf 8781623064364780814404) (lf 85771907383428)) (node (lf 102816351084699) (lf 136352327729216) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338079) (lf 1103473178103300116) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 8781343810401557757964) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 10469670940) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 9371954898024021098554) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1130512369127571492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 6494001592850987663380) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3416479) (lf 828752502127362080) (lf 1597575)) (node (lf 125355869642884) (lf 9371846803936382615596) (lf 125355869642884) (lf 125355869642884)) (node (lf 5167996997) (lf 8486529206778466173004) (lf 5167996997) (lf 5167996997)) (node (lf 958547) (lf 792710503452475400) (lf 958547) (lf 958547))) (node (node (lf 1187975) (lf 139646432870411) (lf 972868785286086694) (lf 1187975)) (node (lf 7449468971) (lf 112157300195380) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856315781142) (lf 16845283422) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1040507) (lf 1044931877552914440) (lf 1040507) (lf 1040507))) (node (node (lf 2214780937) (lf 1117004865827602439) (lf 2214780937) (lf 2214780937)) (node (lf 69823216705583) (lf 13691076684) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 765688908775505932) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 9150503880653881835548) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 1008911876090396736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032805) (lf 1130512369261789222) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 882806691967041556) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 85771235524636) (lf 1044936279357980704) (lf 4630683653)) (node (lf 7046733833) (lf 8412724198492798189612) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472097415308) (lf 125351439925332) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056439) (lf 81370168852488) (lf 2056439) (lf 2056439))) (node (node (lf 139273) (lf 15033491552) (lf 7969876242132420296752) (lf 139273)) (node (lf 12886352044) (lf 1035951066443415604) (lf 12886352044) (lf 12886352044)) (node (lf 8120901705) (lf 138001460477960) (lf 8120901705) (lf 8120901705)) (node (lf 2007277) (lf 118753564753928) (lf 2007277) (lf 2007277))) (node (node (lf 85232590831888008332066826) (lf 1035951068658057312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 125359358771296) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474425541) (lf 1130496975293464602) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473693) (lf 8781559983183671934988) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 9371981922920320254016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084331) (lf 134702523875376) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 8781623037976501747732) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73733) (lf 11543830572) (lf 828759099465662500) (lf 73733)) (node (lf 1417261) (lf 688180) (lf 1417261) (lf 1417261)) (node (lf 647245) (lf 9150621008329054142554) (lf 647245) (lf 647245)) (node (lf 2007269) (lf 738678302235164680) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 102260219002891) (lf 1044942878038360132) (lf 14161191059)) (node (lf 16644571321) (lf 12482936890) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 1130493675819008012) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304358953151) (lf 666609716973174796) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1286173) (lf 774704901304713244) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 9150449853951027707962) (lf 141300197695665) (lf 141300197695665)) (node (lf 65428391780423) (lf 134702523744288) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391797) (lf 6051252713483388846100) (lf 3391797) (lf 3391797))) (node (node (lf 1008911880453079196) (lf 1035922479140732972) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7047028805) (lf 1117002666804412488) (lf 7047028805) (lf 7047028805)) (node (lf 893005) (lf 16845832286) (lf 893005) (lf 893005)) (node (lf 3506533) (lf 747680007824130070) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 6125039693076896153626) (lf 286739)) (node (lf 3557138469) (lf 7527136367765052981292) (lf 3557138469) (lf 3557138469)) (node (lf 99739700883462732043010058) (lf 112157300260940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 138003205570648) (lf 16040902862) (lf 16040902862))) (node (node (lf 112710479126669) (lf 9060384820) (lf 8560081975002093977638) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 1116998268757737524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486623764) (lf 1117019159479009382) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905775456441) (lf 972868784883023880) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10470203524) (lf 109956800512011) (lf 8781695132953935151192) (lf 10470203524)) (node (lf 9224218816401005428890) (lf 119860189937736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7453205258689818394636) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682645) (lf 126454307012636) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 9371981919621785370682) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 1103512761596231716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522881) (lf 7453232284685629177876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3539325) (lf 6494001599448057430048) (lf 1335443)) (node (lf 11208507526) (lf 8412634126500250615852) (lf 11208507526) (lf 11208507526)) (node (lf 5167947789) (lf 1144026463994724428) (lf 5167947789) (lf 5167947789)) (node (lf 974899) (lf 972854491231649800) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 12886007872) (lf 101166479032362) (lf 1695883)) (node (lf 1450033) (lf 123151745450036) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 137998775795720) (lf 8120901717) (lf 8120901717)) (node (lf 2089211) (lf 111063023042568) (lf 2089211) (lf 2089211))) (node (node (lf 5972959253) (lf 125351037141003) (lf 5972959253) (lf 5972959253)) (node (lf 11732696719070832476190) (lf 15033172052) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504023779) (lf 138001058545686) (lf 15504023779) (lf 15504023779)) (node (lf 3293455) (lf 7969786150348663422988) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 85769021194268) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 1144019866924777536) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032777) (lf 137999850127398) (lf 8121032777) (lf 8121032777)) (node (lf 3244369) (lf 101165002637332) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 918820090991050763) (lf 8560181050895361425440) (lf 13221601413)) (node (lf 58827831877675) (lf 9371954890327439704108) (lf 58827831877675) (lf 58827831877675)) (node (lf 778319) (lf 1144040757645852756) (lf 778319) (lf 778319)) (node (lf 2056419) (lf 738672804676943880) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 15436144742) (lf 8560262124484747264048) (lf 10805715085)) (node (lf 1466419) (lf 125351439925300) (lf 1466419) (lf 1466419)) (node (lf 16644833497) (lf 138001997414408) (lf 16644833497) (lf 16644833497)) (node (lf 1941693) (lf 5534689831825006821388) (lf 1941693) (lf 1941693))) (node (node (lf 102815008792731) (lf 1117015861950873696) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926222913568) (lf 139653010145376) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307766132901) (lf 1130511268944838682) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326241) (lf 6124994653782087483412) (lf 3326241) (lf 3326241))) (node (node (lf 53330676293661) (lf 1116978477548781596) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035937878814244998) (lf 918844280784126024) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076604459) (lf 1103490772168654896) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 828750302432985110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 221195) (lf 918828887084204043) (lf 855785095276511268) (lf 221195)) (node (lf 24741897609229) (lf 15435874356) (lf 24741897609229) (lf 24741897609229)) (node (lf 794701) (lf 9372063002007264231514) (lf 794701) (lf 794701)) (node (lf 991351) (lf 891800691847462920) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 1035930177937129530) (lf 108863999950918) (lf 12013756563)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1103478675124649996) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106302) (lf 6051207673089068548108) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143888187405) (lf 774704904928591900) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 8412634134196832010298) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407277777123) (lf 1130512368859136032) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522869) (lf 7305631310497920057364) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 102266124582956) (lf 2885984291) (lf 2885984291)) (node (lf 5973286921) (lf 9150566955237920948296) (lf 5973286921) (lf 5973286921)) (node (lf 7315497005) (lf 1130514569895690302) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 7969786155846221561878) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7453250302382673575962) (lf 1106053)) (node (lf 55528894341157) (lf 8412580083304722071596) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 981896876067078220) (lf 120410416455883) (lf 120410416455883)) (node (lf 909421) (lf 1103512766159634536) (lf 909421) (lf 909421))) (node (node (lf 112711552966797) (lf 123154362794036) (lf 909828290939273254) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 981894675969933364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376071191) (lf 137998776573974) (lf 6376071191) (lf 6376071191)) (node (lf 141303956054201) (lf 792726996127137800) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 86871553228934) (lf 1035937874518523976) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559213) (lf 13422641224) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961569) (lf 1130511268542185492) (lf 123709890961569) (lf 123709890961569)) (node (lf 3514795) (lf 828753600296828940) (lf 3514795) (lf 3514795))) (node (node (lf 6936696433977169445004) (lf 837755298235498524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412128323) (lf 7527172407557188288576) (lf 46734412128323) (lf 46734412128323)) (node (lf 7047274597) (lf 1103478676869480486) (lf 7047274597) (lf 7047274597)) (node (lf 3342661) (lf 6494019607249497178132) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3441023) (lf 8560036935707285307424) (lf 1089541)) (node (lf 3288653861) (lf 1008900880974118956) (lf 3288653861) (lf 3288653861)) (node (lf 112713566560397) (lf 1035947767908483156) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 720657306387382280) (lf 811091) (lf 811091))) (node (node (lf 927828394321723526) (lf 13422362635) (lf 891813893100847152) (lf 927828394321723526)) (node (lf 4362477613) (lf 136347495596084) (lf 4362477613) (lf 4362477613)) (node (lf 729161) (lf 137999715434504) (lf 729161) (lf 729161)) (node (lf 2105595) (lf 130854232637448) (lf 2105595) (lf 2105595))) (node (node (lf 1261056276323008520) (lf 136348502523988) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 140200551866527) (lf 16643981396) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007331) (lf 1130514567211335702) (lf 15504007331) (lf 15504007331)) (node (lf 3162395) (lf 1044936278015803404) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 8412697168098940895260) (lf 6375858207) (lf 6375858207)) (node (lf 918844288368394372) (lf 9150566950839874437184) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659657) (lf 138001058709546) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424597) (lf 7453367392674450538516) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 981870486713761803) (lf 6494001601647080685604) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1035922479409578028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 8412724223781565628506) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 882787994900283400) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 1138794) (lf 972881985465417790) (lf 1204243)) (node (lf 12550824099) (lf 1117019159478976564) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 134705744510984) (lf 1794139) (lf 1794139)) (node (lf 69826975227999) (lf 6124985642184786214924) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 102815008776339) (lf 125351439925259) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389089) (lf 139653278580836) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003056068993060733092) (lf 137999044821018) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195179) (lf 7453160227091591118868) (lf 3195179) (lf 3195179))) (node (node (lf 123705863954589) (lf 837764092583641132) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899528773) (lf 918844282260521032) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133265261412394) (lf 138000521216048) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408225) (lf 6272631657866327261206) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1269899) (lf 94565113888779) (lf 101166076379172) (lf 1269899)) (node (lf 11068532859376786292748) (lf 900822184887795764) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396644405983100600336) (lf 9371972933313251541088) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 17114800375) (lf 747687700647411720) (lf 17114800375) (lf 17114800375))) (node (node (lf 29139004465171) (lf 1144016568389681163) (lf 1044953873154637912) (lf 29139004465171)) (node (lf 32439015923739) (lf 109964048269376) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 1130512367516958732) (lf 14832853149) (lf 14832853149)) (node (lf 17249067257) (lf 7453160222693544607756) (lf 17249067257) (lf 17249067257))) (node (node (lf 1279039888305635340) (lf 981870486713958428) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 102261695610938) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 1130534359092019232) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 6125057704176870785044) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906183) (lf 1008916274808094792) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307430383788) (lf 1130534361105285182) (lf 130307430383788) (lf 130307430383788)) (node (lf 3457387) (lf 891813891356016662) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 101165405290522) (lf 1597573)) (node (lf 125355869642914) (lf 9371810775139363586092) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 8486511192379956658252) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 860209) (lf 720652908340805640) (lf 860209) (lf 860209))) (node (node (lf 7527046286980976582794) (lf 7113965579) (lf 1071957877524906022) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 1144024264971190324) (lf 4228259887) (lf 4228259887)) (node (lf 7986733127) (lf 138000118751274) (lf 7986733127) (lf 7986733127)) (node (lf 9445854497302812229816) (lf 882802288551657480) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86871553228934) (lf 981896874993221643) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 119860458373196) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691488) (lf 1130534358286712852) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244301) (lf 7010528436916257636364) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 864776897476165660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042054213) (lf 918839884214009920) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274569) (lf 1103486373450989606) (lf 7047274569) (lf 7047274569)) (node (lf 3342663) (lf 7010555462912068419604) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 1105931) (lf 882806692772347936) (lf 4630585349)) (node (lf 7046832167) (lf 1144008871808499756) (lf 7046832167) (lf 7046832167)) (node (lf 990904631520952460) (lf 1026943867054456916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 101165002031112) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1138772) (lf 1044936280431722544) (lf 3288473613)) (node (lf 532529) (lf 119853881704500) (lf 532529) (lf 532529)) (node (lf 6510288981) (lf 134701985955848) (lf 6510288981) (lf 6510288981)) (node (lf 2105589) (lf 1044942872669356040) (lf 2105589) (lf 2105589))) (node (node (lf 50031738724379) (lf 1008926169741606923) (lf 50031738724379) (lf 50031738724379)) (node (lf 139650863194270) (lf 126458467762266) (lf 139650863194270) (lf 139650863194270)) (node (lf 107598678076773038304280644) (lf 1130534358420930582) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293467) (lf 891789698342109196) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 8412724189696705167388) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878649892996) (lf 9150593972437638709312) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108541542600) (lf 1130514568553513002) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359063) (lf 8560181044298291658772) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 1116978477548142603) (lf 8560036937906308562980) (lf 581639)) (node (lf 94569476931722) (lf 12482723892) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893198023) (lf 9371954915616207143002) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 1044917583901540360) (lf 958565) (lf 958565))) (node (node (lf 5570256915) (lf 864793387331960843) (lf 891820490707484740) (lf 5570256915)) (node (lf 1387172460461703188) (lf 1144050653250650164) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844703002698) (lf 1130484879725854732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529118) (lf 7231790286609372577804) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8043492070650799079562) (lf 139647037456490) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171377) (lf 16643981418) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 1103473178908606496) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440941) (lf 8781325800401094754324) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454621) (lf 94563637559340) (lf 123708011454621) (lf 123708011454621)) (node (lf 4899528713) (lf 1008916274136907848) (lf 4899528713) (lf 4899528713)) (node (lf 7315742821) (lf 1130534360165761072) (lf 7315742821) (lf 7315742821)) (node (lf 3375461) (lf 8560027923010472411158) (lf 3375461) (lf 3375461)))) (node (node (node (lf 42333143965709) (lf 1105972) (lf 7969876235535350530084) (lf 42333143965709)) (node (lf 97318390292621) (lf 900825483422728244) (lf 97318390292621) (lf 97318390292621)) (node (lf 745555) (lf 1117015860944126048) (lf 745555) (lf 745555)) (node (lf 2039929) (lf 891802890870751240) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 1008911876090232843) (lf 1071984267011932264) (lf 5704687637)) (node (lf 11585104749883086422042) (lf 123158187999296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008927827197264028) (lf 1130534357749841932) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249018049) (lf 7010456379322219577356) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223397517) (lf 1144000075715215388) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 8486484160886587736122) (lf 5570650179) (lf 5570650179)) (node (lf 128108608413863) (lf 1103478676735262756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244351) (lf 7305649324896429572116) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 11543593004) (lf 11476983971) (lf 11476983971)) (node (lf 127557845983430) (lf 9150611991234194735176) (lf 127557845983430) (lf 127557845983430)) (node (lf 8523735143) (lf 1130534361507938372) (lf 8523735143) (lf 8523735143)) (node (lf 3309935) (lf 1071957876451164182) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 8560262110191096102934) (lf 286725)) (node (lf 8338730055520019054755) (lf 8412553061706957799468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 981896874993287244) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773452495) (lf 1130534361642156102) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017446539126980612) (lf 109960223064116) (lf 828759099599880230) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 1026926274868150324) (lf 130304007577741) (lf 130304007577741)) (node (lf 119860928987282) (lf 9371981942711529554020) (lf 119860928987282) (lf 119860928987282)) (node (lf 141303956300009) (lf 101166210138120) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10470203538) (lf 1144019867529101376) (lf 8781695121958818873412) (lf 10470203538)) (node (lf 9224227824150620029098) (lf 139650862661696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523604059) (lf 1130494775867523092) (lf 8523604059) (lf 8523604059)) (node (lf 3219847) (lf 6051252709085342334988) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 119857237147676) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 1026922976736215098) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394310) (lf 1130514568150859812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440961) (lf 828753600833699860) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3441021) (lf 7305649331493499338784) (lf 1204363)) (node (lf 6912532515) (lf 918828887621337132) (lf 6912532515) (lf 6912532515)) (node (lf 7315497035) (lf 1026932872340865100) (lf 7315497035) (lf 7315497035)) (node (lf 1007735) (lf 882782497342062600) (lf 1007735) (lf 1007735))) (node (node (lf 1302673) (lf 12483354682) (lf 8781695105466144456742) (lf 1302673)) (node (lf 4228243495) (lf 1117004865827602484) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 134699569741832) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 104465953177608) (lf 1007723) (lf 1007723))) (node (node (lf 5972959255) (lf 1144026463994478603) (lf 5972959255) (lf 5972959255)) (node (lf 11732417495893935505438) (lf 136353133035596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 1130496975025029142) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 8781415867995595816972) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 981870486714220572) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 1035933474257272896) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047258185) (lf 1130514568285077542) (lf 7047258185) (lf 7047258185)) (node (lf 3490125) (lf 891813891221798932) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 10470088732) (lf 7305793446681575456800) (lf 4630814725)) (node (lf 7046832137) (lf 8486511174787770613804) (lf 7046832137) (lf 7046832137)) (node (lf 1695823) (lf 1117018059967332436) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1044916484389896200) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 15033171979) (lf 7969885249331675054128) (lf 3288604689)) (node (lf 11879678096) (lf 123152416636980) (lf 11879678096) (lf 11879678096)) (node (lf 136904298930377) (lf 134703328296968) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007261) (lf 1044953867785797640) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897477251082) (lf 123154362876000) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028256) (lf 126458870415456) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425509) (lf 1130500273828397082) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490077) (lf 1071933684510867468) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 9371972895929856196636) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 1116998268758081600) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930564976683) (lf 101166881923120) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391835) (lf 6051252714582900473878) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598025) (lf 11543085067) (lf 7305703376888051138596) (lf 598025)) (node (lf 26941055131685) (lf 14630469684) (lf 26941055131685) (lf 26941055131685)) (node (lf 794703) (lf 9371981937213971415130) (lf 794703) (lf 794703)) (node (lf 2023543) (lf 747685501624123400) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 981886979388424203) (lf 1071964475802632260) (lf 10403111059)) (node (lf 16644571321) (lf 119859250413626) (lf 16644571321) (lf 16644571321)) (node (lf 1126020867820241098) (lf 1103473177566429196) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304358887615) (lf 8559955859918876213260) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143888236565) (lf 774704903452196892) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 7527172404258653405242) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 138001058627616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424565) (lf 6125039689778361270292) (lf 3424565) (lf 3424565))) (node (node (lf 1008911880453079184) (lf 94565113954348) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4899512329) (lf 1144024264971288648) (lf 4899512329) (lf 4899512329)) (node (lf 892973) (lf 138004682702958) (lf 892973) (lf 892973)) (node (lf 3539301) (lf 6494019608349008805910) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 6272613645666841002010) (lf 548883)) (node (lf 6778363941) (lf 864785692092792876) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 1117004865827668044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17047609550) (lf 1103512765085892696) (lf 17047609550) (lf 17047609550))) (node (node (lf 112711552868493) (lf 5637570571) (lf 855785095410728998) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 1144019866924613684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308434414017740820) (lf 1144040757645885542) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775325369) (lf 91265773649928) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 1008916276754251848) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 123158724870216) (lf 12953559227) (lf 12953559227)) (node (lf 6510338137) (lf 134702523645972) (lf 6510338137) (lf 6510338137)) (node (lf 3293443) (lf 828752500785184780) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 10469851164) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161633475) (lf 1116994970223198266) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266164902) (lf 1130534359360454692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 7969741118750436147220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3359103) (lf 828753601639006240) (lf 1597587)) (node (lf 126455045701766) (lf 918828889097732140) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124496039062568972) (lf 9372062994310682837068) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007715) (lf 1044912086343319560) (lf 1007715) (lf 1007715))) (node (node (lf 1302663) (lf 12885426187) (lf 1044936280029069354) (lf 1302663)) (node (lf 3288719405) (lf 125351037141044) (lf 3288719405) (lf 3288719405)) (node (lf 729173) (lf 137999044263944) (lf 729173) (lf 729173)) (node (lf 2056411) (lf 118759604551688) (lf 2056411) (lf 2056411))) (node (node (lf 5972860937) (lf 9060565076) (lf 5972860937) (lf 5972860937)) (node (lf 106115691405471) (lf 15301640276) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 1130507970141470742) (lf 15369789635) (lf 15369789635)) (node (lf 3326223) (lf 882806691430170636) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1116978477548601372) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 8265123235300205346880) (lf 125907571875973) (lf 125907571875973)) (node (lf 991337) (lf 1103509463195516966) (lf 991337) (lf 991337)) (node (lf 3342673) (lf 1044936278552674324) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 85770967351324) (lf 909815091967901728) (lf 11074183301)) (node (lf 58827831894059) (lf 1026915280154820652) (lf 58827831894059) (lf 58827831894059)) (node (lf 909391) (lf 136347495776340) (lf 909391) (lf 909391)) (node (lf 2056403) (lf 747680004065902600) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 15435874315) (lf 8781623053369664536624) (lf 11879456909)) (node (lf 3959857203) (lf 1117018059967332404) (lf 3959857203) (lf 3959857203)) (node (lf 16644776136) (lf 138002265882632) (lf 16644776136) (lf 16644776136)) (node (lf 1810621) (lf 5682263784414951669772) (lf 1810621) (lf 1810621))) (node (node (lf 102814874558611) (lf 1117015860944044043) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421881) (lf 126459138850916) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474179749) (lf 1130512368456482842) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227943) (lf 6272568606372032331796) (lf 3227943) (lf 3227943))) (node (node (lf 6510092321) (lf 1144000075715657756) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177416278150) (lf 8265060189303468556360) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 58830516477995) (lf 1130512369932877872) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277151) (lf 7969714098252183502870) (lf 3277151) (lf 3277151)))) (node (node (node (lf 352267) (lf 94563637493771) (lf 882806693040783396) (lf 352267)) (node (lf 26941055082509) (lf 868404) (lf 26941055082509) (lf 26941055082509)) (node (lf 630801) (lf 8486529217773582450784) (lf 630801) (lf 630801)) (node (lf 8523800679) (lf 972865486348091400) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 102263641948218) (lf 1044943977549987910) (lf 14161240211)) (node (lf 34638576115755) (lf 12483117114) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126020317460381850) (lf 1130500272888872972) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118619838) (lf 6272568601973985820684) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10477894764999764770828) (lf 9150359765465805717532) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602264933595480224) (lf 9150503897146556252218) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608643271) (lf 1130514567882424352) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359035) (lf 7453205263087864905748) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (node (lf 7047028745) (lf 9371927884122838220872) (lf 7047028745) (lf 7047028745)) (node (lf 15906676941) (lf 1130522266477199422) (lf 15906676941) (lf 15906676941)) (node (lf 3359083) (lf 8560081966206000955414) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 765696605356900378) (lf 1138821)) (node (lf 125905692565667) (lf 8486367059599694495788) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 9150566957436944203852) (lf 120410282221763) (lf 120410282221763)) (node (lf 909417) (lf 1130534363923857512) (lf 909417) (lf 909417))) (node (node (lf 6346382602072256233604) (lf 123151745187851) (lf 972878685722574886) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1008916274136809524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973270551) (lf 137999045009434) (lf 5973270551) (lf 5973270551)) (node (lf 136904835801273) (lf 891806189405683720) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86871553228934) (lf 109960223342664) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 136352864600136) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441441) (lf 1130512368053829652) (lf 141302345441441) (lf 141302345441441)) (node (lf 3383707) (lf 7453232280287582666764) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 9150422815860589019164) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042021443) (lf 9371846814931498893376) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 1130500274633703462) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 828755799856988180) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3473791) (lf 828759099197227040) (lf 872488965)) (node (lf 2617548809) (lf 1026915279752036396) (lf 2617548809) (lf 2617548809)) (node (lf 121509793800333) (lf 119853881704532) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 738671705165299720) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 13690830859) (lf 909828291610361904) (lf 1187857)) (node (lf 401453) (lf 139646433132596) (lf 401453) (lf 401453)) (node (lf 991321) (lf 134701314785288) (lf 991321) (lf 991321)) (node (lf 2056429) (lf 891820483057057800) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 136347495596043) (lf 1269787) (lf 1269787)) (node (lf 105565935583390) (lf 17046683732) (lf 105565935583390) (lf 105565935583390)) (node (lf 1035953273856082082) (lf 1130522263792844822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195163) (lf 7453340366678639755276) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 9371927879724791709760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 1130507971483648042) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473749) (lf 8560172037099036901396) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 1008892084880637963) (lf 828753601907441700) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1116987273641803820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 8486511200076538052698) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 891795194289242120) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 16644104312) (lf 104465953439806) (lf 1812111379)) (node (lf 12550824083) (lf 1144040757645852724) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 138004279394312) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826975227967) (lf 6493920523659648335884) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 120409073901723) (lf 1144039658134208523) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744825) (lf 15435907174) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074083391570215076) (lf 1130531060154433562) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309867) (lf 7969669061156398088212) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454623) (lf 864785690750517292) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 1103509463866605616) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3440993) (lf 6493992586751244533782) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1400971) (lf 1116987273641295879) (lf 1044936279626416164) (lf 1400971)) (node (lf 11068532857727317475340) (lf 1008908577555300404) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 1035951066711900256) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 765702099425329160) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 900825487650652224) (lf 1071975470918910040) (lf 46732801122323)) (node (lf 11585104751532957909034) (lf 112163071557696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 1130514566540247052) (lf 15101305037) (lf 15101305037)) (node (lf 17249067233) (lf 6051225687487578062860) (lf 17249067233) (lf 17249067233))) (node (node (lf 1279038238836817932) (lf 1026906483658752028) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 1116994970223018042) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 1103473179177041956) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506491) (lf 6272631656766815633428) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 123156845821996) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906181) (lf 9150593976835685220424) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 1130512371275055172) (lf 1957999) (lf 1957999)) (node (lf 3506539) (lf 972878684648833046) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1044936278955327514) (lf 1138823)) (node (lf 1026915284114751620) (lf 7527172396562072010796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 1008918473831350348) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1657385143260479536) (lf 738667307118723080) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7527046286980775231620) (lf 136348502523956) (lf 7969876236634862157862) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 112155823800372) (lf 7449485359) (lf 7449485359)) (node (lf 6375923735) (lf 138000521404464) (lf 6375923735) (lf 6375923735)) (node (lf 9187586568371679461560) (lf 891809487940616200) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214780949) (lf 1008918473160097803) (lf 2214780949) (lf 2214780949)) (node (lf 35738356244527) (lf 123158993305676) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589652128) (lf 1130488178931875862) (lf 140752589652128) (lf 140752589652128)) (node (lf 3260685) (lf 7305676342096147333132) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615890572) (lf 9150449837458353291292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042086981) (lf 9150503900445091135552) (lf 55531042086981) (lf 55531042086981)) (node (lf 860263) (lf 1130507971215212582) (lf 860263) (lf 860263)) (node (lf 3195211) (lf 7969786154746709934100) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 774704900767711243) (lf 891813892027105312) (lf 1409392645)) (node (lf 7046750217) (lf 8265123224305089069100) (lf 7046750217) (lf 7046750217)) (node (lf 1062962225558880396) (lf 123152416637012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056437) (lf 882786895388639240) (lf 2056437) (lf 2056437))) (node (node (lf 139277) (lf 14630838362) (lf 1071957878195994672) (lf 139277)) (node (lf 401425) (lf 1117012562409111604) (lf 401425) (lf 401425)) (node (lf 5973385289) (lf 138000520839176) (lf 5973385289) (lf 5973385289)) (node (lf 2105581) (lf 972886377069330440) (lf 2105581) (lf 2105581))) (node (node (lf 50031738740763) (lf 1117012562409111563) (lf 50031738740763) (lf 50031738740763)) (node (lf 139650796044446) (lf 14630600794) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076773038304280612) (lf 1130491477735243802) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326235) (lf 7969903243938975268876) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 1008892085552283676) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 9371954901322555981888) (lf 1630279) (lf 1630279)) (node (lf 136355080093896) (lf 1130522265135022122) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408215) (lf 7969903248337021779988) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 1144000075715018763) (lf 8781397866791225835556) (lf 1237127)) (node (lf 102266125508746) (lf 12885426228) (lf 102266125508746) (lf 102266125508746)) (node (lf 16040714443) (lf 1026940568922259546) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 720660604922314760) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 900822184887795723) (lf 909834889216999492) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 105565599039546) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844703002650) (lf 1130485979237498892) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529086) (lf 7305577262904345001996) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8043618172539944263818) (lf 139646433312779) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171361) (lf 17046683754) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616103) (lf 1130494776672829472) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457325) (lf 6051225691885624573972) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454609) (lf 981879282806980652) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166964745) (lf 1026930672914825288) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742797) (lf 138001461477438) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 6494001593950499291158) (lf 3391845) (lf 3391845)))) (node (node (node (lf 42333143932933) (lf 425995) (lf 972867685774458916) (lf 42333143932933)) (node (lf 130304007577771) (lf 918839882200645684) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107586627) (lf 1144037459111002208) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 972867685371379720) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801187861) (lf 1026926274868150283) (lf 7969885260326791331908) (lf 46732801187861)) (node (lf 105016045559963) (lf 125357211287616) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338139) (lf 1130485979774369812) (lf 6510338139) (lf 6510338139)) (node (lf 17248821441) (lf 7305604284502109274124) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506840682651) (lf 102265050841116) (lf 121506840682651) (lf 121506840682651)) (node (lf 6644392003) (lf 981886980462428218) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526599) (lf 1130500274499485732) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277119) (lf 7969732111551181389844) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 136350985551916) (lf 12013854883) (lf 12013854883)) (node (lf 127557845983428) (lf 9371972920119112007752) (lf 127557845983428) (lf 127557845983428)) (node (lf 69826438324327) (lf 1130514570432561222) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375473) (lf 7453367393773962166294) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 8781623039076013375510) (lf 548869)) (node (lf 1351717) (lf 9150422824656682041388) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1008918473160163404) (lf 58829979639883) (lf 58829979639883)) (node (lf 139654017630414) (lf 138002266046538) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 81000834017453136398098442) (lf 109955995041803) (lf 7305703377987562766374) (lf 81000834017453136398098442)) (node (lf 103915460010125) (lf 1035933474257109044) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 1117018059967381604) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956299993) (lf 882796790993436680) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10000416900) (lf 1144019866924613643) (lf 972886377472131142) (lf 10000416900)) (node (lf 9224227824150620029082) (lf 112163608428616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523604047) (lf 1130496974890811412) (lf 8523604047) (lf 8523604047)) (node (lf 3227907) (lf 6125039685380314759180) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 123155772080156) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 9150611983537613340730) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 137999715909668) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473729) (lf 7231871355800711905300) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3473789) (lf 7969732118148251156512) (lf 1335435)) (node (lf 6912598055) (lf 8043699245025388494892) (lf 6912598055) (lf 6912598055)) (node (lf 5167996941) (lf 9371972922318135263308) (lf 5167996941) (lf 5167996941)) (node (lf 974947) (lf 891789696731021320) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 12482723851) (lf 828759099868315690) (lf 1695889)) (node (lf 7449468967) (lf 1144026463994478644) (lf 7449468967) (lf 7449468967)) (node (lf 6510288981) (lf 137998104625160) (lf 6510288981) (lf 6510288981)) (node (lf 1007707) (lf 107764488110088) (lf 1007707) (lf 1007707))) (node (node (lf 5972877321) (lf 123154362794068) (lf 5972877321) (lf 5972877321)) (node (lf 96114251527134608856825886) (lf 139651667968076) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 1130500273559961622) (lf 7181475939) (lf 7181475939)) (node (lf 3244303) (lf 828759097855049740) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 1026906483659014172) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 105560230494272) (lf 125907840311491) (lf 125907840311491)) (node (lf 860261) (lf 1103500667102363686) (lf 860261) (lf 860261)) (node (lf 3178833) (lf 909828289731313684) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 10469212171) (lf 7453367399271520305184) (lf 10000375941)) (node (lf 1333122667527831560) (lf 1008900881645305900) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 647243) (lf 1144039658134208596) (lf 647243) (lf 647243)) (node (lf 2023635) (lf 1071938082556772360) (lf 2023635) (lf 2023635))) (node (node (lf 270353) (lf 15033524320) (lf 8560181059691454447664) (lf 270353)) (node (lf 105564995944592) (lf 1117015860944044084) (lf 105564995944592) (lf 105564995944592)) (node (lf 136354476007624) (lf 138001863180296) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007229) (lf 127550328913928) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897410068490) (lf 123152416636939) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187619047604256) (lf 15033253984) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 125909316706469) (lf 138001058578458) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522845) (lf 5903633724897170210836) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 1035913683316555804) (lf 6509830173) (lf 6509830173)) (node (lf 927851487757353094) (lf 1144019866924957760) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076801099) (lf 1130507971886301232) (lf 61030076801099) (lf 61030076801099)) (node (lf 3440987) (lf 6125039690877872898070) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 837764092583575563) (lf 7969786163542802956324) (lf 1138699)) (node (lf 26941055131661) (lf 15033172020) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510190665) (lf 1117012562409242714) (lf 6510190665) (lf 6510190665)) (node (lf 8523817079) (lf 792721498568917000) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 981886982677020730) (lf 909835988728627270) (lf 12013723795)) (node (lf 2031801) (lf 123157785346106) (lf 2031801) (lf 2031801)) (node (lf 1126020867820241050) (lf 1130494775330652172) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140204310388927) (lf 8781316788803793485836) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236557) (lf 8043555121041219354652) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 8043681238323460374586) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798918) (lf 1130507970812559392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 6493974571253223391252) (lf 3473717) (lf 3473717))) (node (node (lf 1008911880453062800) (lf 1116987273641361452) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166948361) (lf 8265123239698251857992) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693645) (lf 1130511271360757822) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 7969759134248457289750) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 7969732114849716273178) (lf 548899)) (node (lf 6778429477) (lf 8043645201829859950636) (lf 6778429477) (lf 6778429477)) (node (lf 99740291233317385855918090) (lf 1144026463994544204) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 139654017630414) (lf 1130534362850115672) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 112710479093893) (lf 9328820276) (lf 882806693175001126) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 918844280247222324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486509076) (lf 9372063008604333998182) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141303956185305) (lf 1044926379994693640) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 188435) (lf 1026930675263766600) (lf 188435) (lf 188435)) (node (lf 12685107373) (lf 125357748158536) (lf 12685107373) (lf 12685107373)) (node (lf 6510338081) (lf 138001058529300) (lf 6510338081) (lf 6510338081)) (node (lf 3350935) (lf 7453223273088327909388) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 136349911810076) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 1144016568390074426) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 1103475378334548006) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 747678908312502292) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3383707) (lf 7305658338692754096160) (lf 1597603)) (node (lf 15436406918) (lf 9150503889449974857772) (lf 15436406918) (lf 15436406918)) (node (lf 121509793849541) (lf 1008926169741606996) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007699) (lf 675621309442588680) (lf 1007699) (lf 1007699))) (node (node (lf 1695879) (lf 13422362631) (lf 855785096081817648) (lf 1695879)) (node (lf 4362477615) (lf 126450682986548) (lf 4362477615) (lf 4362477615)) (node (lf 8120967257) (lf 137999446966280) (lf 8120967257) (lf 8120967257)) (node (lf 2056379) (lf 12348801032) (lf 2056379) (lf 2056379))) (node (node (lf 5972959241) (lf 7114227723) (lf 5972959241) (lf 5972959241)) (node (lf 140200686117051) (lf 15435874388) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789603) (lf 1130511268676403222) (lf 15369789603) (lf 15369789603)) (node (lf 3408153) (lf 909828289194442764) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 1144000075715477532) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 8486484164185122619456) (lf 125907840311429) (lf 125907840311429)) (node (lf 860233) (lf 1130534359494672422) (lf 860233) (lf 860233)) (node (lf 3375445) (lf 1071957876316946452) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 85767544340491) (lf 972865486751203360) (lf 13221666949)) (node (lf 58827831861283) (lf 9150611975841031946284) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 139646433312852) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 792716001010696200) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 1106026) (lf 1071953475720167472) (lf 11879587985)) (node (lf 3557187619) (lf 1144039658134208564) (lf 3557187619) (lf 3557187619)) (node (lf 136354476007624) (lf 138003205521416) (lf 136354476007624) (lf 136354476007624)) (node (lf 9445858999802391134396) (lf 5903624713299868942348) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 120407060603027) (lf 1144037459715145824) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421857) (lf 15301689444) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074085041039229124) (lf 1130514567479771162) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260711) (lf 6493929535256949604372) (lf 3260711) (lf 3260711))) (node (node (lf 87046201075363972919820304) (lf 9372062967922403770396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 8412634141893413404744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609034) (lf 1130514568956166192) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 8560009908611962896406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 614411) (lf 1008900880973791243) (lf 891813892295540772) (lf 614411)) (node (lf 11068262641749675245580) (lf 16643981364) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 794697) (lf 1026943867457142880) (lf 794697) (lf 794697)) (node (lf 1040503) (lf 87967238717448) (lf 1040503) (lf 1040503))) (node (node (lf 7748434236364146507923) (lf 102261695397899) (lf 1071965575314260038) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 136351925076026) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 1130507969470382092) (lf 15101305051) (lf 15101305051)) (node (lf 1153061709118554302) (lf 6493929530858903093260) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10477894764999764770828) (lf 10469408796) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602263833815416992) (lf 9371864826031473524794) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608643239) (lf 1130522264463933472) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391803) (lf 7969714097152671875092) (lf 3391803) (lf 3391803))) (node (node (lf 3422904355) (lf 109962706092076) (lf 3422904355) (lf 3422904355)) (node (lf 119310502125765) (lf 8412724213885960978504) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 138001460740158) (lf 15906676909) (lf 15906676909)) (node (lf 3391851) (lf 855785094336987158) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 828759098794573850) (lf 1204357)) (node (lf 125905692565637) (lf 864785693569187884) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 9371927886321861476428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449944113) (lf 666609712007053320) (lf 7449944113) (lf 7449944113))) (node (node (lf 7526974222789667537028) (lf 123154631229492) (lf 101166210596902) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1026930672914726964) (lf 3288719403) (lf 3288719403)) (node (lf 6376022087) (lf 137999447662624) (lf 6376022087) (lf 6376022087)) (node (lf 9445854497302812360920) (lf 1044928579017981960) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10134634630) (lf 109958276907019) (lf 10134634630) (lf 10134634630)) (node (lf 12684992669) (lf 139651399532616) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652184) (lf 1130514567077117972) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178765) (lf 747674510265991180) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 9371783744745506291740) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 8043699256020504772672) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274597) (lf 134702523793446) (lf 7047274597) (lf 7047274597)) (node (lf 3211591) (lf 7969759133148945661972) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 7969786161343779700768) (lf 1409359877)) (node (lf 7046750245) (lf 94565114216492) (lf 7046750245) (lf 7046750245)) (node (lf 130305886822541) (lf 1117012562409111636) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 747678904554258440) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 1106004) (lf 972878686393663536) (lf 1140957193)) (node (lf 4362477613) (lf 1008926169741606964) (lf 4362477613) (lf 4362477613)) (node (lf 53332287332425) (lf 137999849668616) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056413) (lf 909834881834975240) (lf 2056413) (lf 2056413))) (node (node (lf 32437539397651) (lf 139647037456468) (lf 32437539397651) (lf 32437539397651)) (node (lf 139650863194298) (lf 123159932829786) (lf 139650863194298) (lf 139650863194298)) (node (lf 1876069) (lf 137998776385558) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 7453367388276404027404) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 1026930679425286276) (lf 8486511185782886891584) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 1130511270018580522) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490133) (lf 7969885233938512265236) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 1026906483658555403) (lf 7305658340891777351716) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1144008871808679980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1008926170412744794) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 972859988789870600) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 16643981323) (lf 1044939579503476798) (lf 1812127763)) (node (lf 102266595197074) (lf 136347495776308) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909840411) (lf 134706147213320) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826975096895) (lf 828743704692031500) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 120409073868947) (lf 1144040757645852683) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 136354877866086) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041038983332) (lf 1130534358689366042) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375405) (lf 675621314274443284) (lf 3375405) (lf 3375405))) (node (node (lf 106113677893777) (lf 900814488306352172) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973286983) (lf 9371864833728054919240) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 1130531061630828592) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 828752501456273430) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1663115) (lf 1144008872412823596) (lf 1071957877390688292) (lf 1663115)) (node (lf 11068532859376786243596) (lf 1116994970222805044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 696403) (lf 9150621011627589025888) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 792723697592205320) (lf 17114783975) (lf 17114783975))) (node (node (lf 3557007381) (lf 918839882200645643) (lf 127555697705054) (lf 3557007381)) (node (lf 11585104751532957909018) (lf 12885590080) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304989) (lf 137998105296908) (lf 15101304989) (lf 15101304989)) (node (lf 17249067201) (lf 6125012663782550487052) (lf 17249067201) (lf 17249067201))) (node (node (lf 1279039888305586188) (lf 1035913683047710748) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033746499) (lf 1144016568389894202) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 1130494776941264932) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522875) (lf 6493992585651732906004) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 125355869110316) (lf 12013838499) (lf 12013838499)) (node (lf 118760746303684) (lf 9371954905720602493000) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960551) (lf 138001863393348) (lf 7449960551) (lf 7449960551)) (node (lf 3539307) (lf 101165136855062) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 6125057710773940551712) (lf 1204359)) (node (lf 125355399856260) (lf 8043681230626878980140) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 9150593979034708475980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974965) (lf 747674506507681800) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590002182) (lf 136347495333899) (lf 7969885243834116915238) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 981896874993221684) (lf 3154468903) (lf 3154468903)) (node (lf 7986733079) (lf 138001460928574) (lf 7986733079) (lf 7986733079)) (node (lf 9445854496202495295672) (lf 972874282441244680) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1543675913) (lf 1026932871938015243) (lf 1543675913) (lf 1543675913)) (node (lf 69823350956091) (lf 125358016593996) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589619360) (lf 1130491477466808342) (lf 140752589619360) (lf 140752589619360)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 900805693018800156) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 9371864829330008408128) (lf 55531042021381) (lf 55531042021381)) (node (lf 8121032807) (lf 1103489671985922086) (lf 8121032807) (lf 8121032807)) (node (lf 3260747) (lf 8560081965106489327636) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483134469) (lf 85770967089180) (lf 972878685319921696) (lf 2483134469)) (node (lf 3288637449) (lf 981879283881033772) (lf 3288637449) (lf 3288637449)) (node (lf 1062970472097464460) (lf 1117015860944044116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007267) (lf 891794094777597960) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 14630469643) (lf 7305766433879904206896) (lf 2214731785)) (node (lf 106114751766673) (lf 1144034160575987764) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901717) (lf 16443179016) (lf 8120901717) (lf 8120901717)) (node (lf 2105565) (lf 108857959956488) (lf 2105565) (lf 2105565))) (node (node (lf 50031738707987) (lf 1144034160575987723) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 136354072559706) (lf 1581121) (lf 1581121)) (node (lf 107598678076771388835266596) (lf 1130493676758532122) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375389) (lf 909804096851623948) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 9371954881531346681884) (lf 12819095703) (lf 12819095703)) (node (lf 6912811079) (lf 9371972915721065496640) (lf 6912811079) (lf 6912811079)) (node (lf 136355080077512) (lf 138000118562858) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424599) (lf 972858889681436692) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 94567060111404) (lf 828755800930730020) (lf 1368199)) (node (lf 837764100167843978) (lf 13422362676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714439) (lf 9371972930014716657754) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 747682203089190920) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 918836583665713163) (lf 972885284000301124) (lf 10403094675)) (node (lf 1387172460461588500) (lf 109963645616186) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696389844702937114) (lf 1130488178260787212) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902398014) (lf 7453151215494289850380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8043618171440365453450) (lf 1144050653854679160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557105825) (lf 139654620758136) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273252903) (lf 1130496975696117792) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 6125012668180596998164) (lf 3522861) (lf 3522861))) (node (node (lf 864779649745649808) (lf 1008900880973856812) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259986953) (lf 1035937872303784008) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742765) (lf 134704671424600) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 828753600967917590) (lf 3424613) (lf 3424613)))) (node (node (node (lf 42334217805837) (lf 1138740) (lf 8781623046772594769956) (lf 42334217805837)) (node (lf 95119232770189) (lf 105558753935412) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 9372063005305799114848) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583272) (lf 1044925280483049480) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122309) (lf 105560230330379) (lf 8560181070686570725444) (lf 46732801122309)) (node (lf 105015911276699) (lf 126456722931776) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 1130488178797658132) (lf 69825498701915) (lf 69825498701915)) (node (lf 1157564758855778496) (lf 7453178237092054122508) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 86322065875085) (lf 105563585773596) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 9371927876426256826426) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 138001058660388) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309887) (lf 738671709057744916) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 139649520484396) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1035937872572366920) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 138001997611078) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408241) (lf 7969876227838769135638) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548871) (lf 3424627) (lf 6051252716781923729434) (lf 548871)) (node (lf 29140078338083) (lf 7379562415175108132908) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 1035940071327039564) (lf 58829979607107) (lf 58829979607107)) (node (lf 17047609574) (lf 1130534361910591562) (lf 17047609574) (lf 17047609574))) (node (node (lf 95118293082253) (lf 112155286732811) (lf 7969786164642314584102) (lf 95118293082253)) (node (lf 130303739076749) (lf 105560230330420) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623812) (lf 1144039658134257764) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775456473) (lf 891803990382395400) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85771907383428) (lf 109960223162440) (lf 8560262136579375169606) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 13422461000) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105785658228184424664121374) (lf 1103478675661520916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260675) (lf 6272613637970259607564) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 125354795368476) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 1035930175990972474) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 1103509463061299236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506497) (lf 7305658332095684329492) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3506557) (lf 8560027928508030550048) (lf 1597579)) (node (lf 10847144907794593103878) (lf 8265060173910305767468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7315497029) (lf 1117004865827848268) (lf 7315497029) (lf 7315497029)) (node (lf 974931) (lf 909804095508938760) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 12483387450) (lf 7969786166841337839658) (lf 1302667)) (node (lf 7449600047) (lf 119852807913524) (lf 7449600047) (lf 7449600047)) (node (lf 5973385289) (lf 137998641561608) (lf 5973385289) (lf 5973385289)) (node (lf 1007675) (lf 108863999754248) (lf 1007675) (lf 1007675))) (node (node (lf 2214764553) (lf 125353386082388) (lf 2214764553) (lf 2214764553)) (node (lf 11732696719620923834398) (lf 14630469716) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181492323) (lf 134702523662358) (lf 7181492323) (lf 7181492323)) (node (lf 3260687) (lf 7453277316283856453644) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1035913683047972892) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 1116998268757901376) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032805) (lf 134701315244070) (lf 8121032805) (lf 8121032805)) (node (lf 3211601) (lf 972878684514615316) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 864776894657298443) (lf 7969885240535582031904) (lf 11074117765)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 647239) (lf 126450951569492) (lf 647239) (lf 647239)) (node (lf 2023603) (lf 720658405899026440) (lf 2023603) (lf 2023603))) (node (node (lf 401425) (lf 15301927012) (lf 972874282844225584) (lf 401425)) (node (lf 12886352016) (lf 1144037459110920244) (lf 12886352016) (lf 12886352016)) (node (lf 15034163400) (lf 134703462531080) (lf 15034163400) (lf 15034163400)) (node (lf 1941725) (lf 1071984262045827080) (lf 1941725) (lf 1941725))) (node (node (lf 87421711769747) (lf 1117015860944044039) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 136354475212896) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307766132933) (lf 1130507970409906202) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178785) (lf 6051207677487115059220) (lf 3178785) (lf 3178785))) (node (node (lf 35736342732817) (lf 9371981903129110954012) (lf 35736342732817) (lf 35736342732817)) (node (lf 8486430125394151096454) (lf 9372062987713613070400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076801067) (lf 1103489672657010736) (lf 61030076801067) (lf 61030076801067)) (node (lf 3473755) (lf 6493974572352735019030) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106507) (lf 900814492534374444) (lf 8560081973902582349860) (lf 106507)) (node (lf 59926672416811) (lf 15301640244) (lf 59926672416811) (lf 59926672416811)) (node (lf 630857) (lf 1144034160576118874) (lf 630857) (lf 630857)) (node (lf 8121147495) (lf 101165807435784) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 1026922976333217803) (lf 972886383511928902) (lf 14161207443)) (node (lf 16644571321) (lf 125356808634426) (lf 16644571321) (lf 16644571321)) (node (lf 1126020867820175514) (lf 1130496974353940492) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153061709118619886) (lf 5682272791614206427148) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 15944730714125) (lf 8264916049926136627228) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 8412616119798322495546) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798886) (lf 1130511269347491872) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506485) (lf 828750302298767380) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 1144008871808237612) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 981894677043822664) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 1130512370872401982) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 828759098526138390) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 8265006130714777223212) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291233317385788735498) (lf 8486484170782192386124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654017630414) (lf 138004682096734) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 112711552835717) (lf 119852807651339) (lf 891813892429758502) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 109956800512052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376071239) (lf 1144050653250650218) (lf 6376071239) (lf 6376071239)) (node (lf 141303956185273) (lf 1071947978161569800) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253975) (lf 1026930672914726923) (lf 253975) (lf 253975)) (node (lf 12685107357) (lf 126457259802696) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457315872) (lf 1130507970007253012) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3482023) (lf 7969732107153134878732) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 139648446742556) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 9372062984415078187066) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1130496976098770982) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 8560036929110215540756) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7969741125347505913888) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 981879282807242796) (lf 126455045701766) (lf 126455045701766)) (node (lf 130305886871749) (lf 1026940568519524436) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007667) (lf 693635708220506120) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 13422878792) (lf 882806693846089776) (lf 1695903)) (node (lf 401455) (lf 7114227764) (lf 401455) (lf 401455)) (node (lf 794713) (lf 134701180551176) (lf 794713) (lf 794713)) (node (lf 208915397509228) (lf 127555697704968) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1261056275651919880) (lf 136347495596039) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 140200686117023) (lf 868436) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 1130512368188047382) (lf 15504007363) (lf 15504007363)) (node (lf 3522841) (lf 101164465766412) (lf 3522841) (lf 3522841))) (node (node (lf 6375596055) (lf 8265123215508996046876) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878649893058) (lf 981890278997311552) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835916005) (lf 1130500274902138922) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391829) (lf 7305793440084505690132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 85771235786780) (lf 8560262115688654241824) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 9371972904725949218860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1144050653250650196) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 101165136265224) (lf 1859795) (lf 1859795))) (node (node (lf 96767761850508) (lf 868363) (lf 891817192172601406) (lf 96767761850508)) (node (lf 3557187603) (lf 126450951569460) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007624) (lf 16845094920) (lf 136354476007624) (lf 136354476007624)) (node (lf 2089087) (lf 6051198665889813790732) (lf 2089087) (lf 2089087))) (node (node (lf 120409073885339) (lf 1144037459110920203) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 136354743648356) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041039229092) (lf 1130522264061280282) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408169) (lf 828744804740546580) (lf 3408169) (lf 3408169))) (node (node (lf 106113677910173) (lf 11543150636) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 8486421118188385828936) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 1103500667773452336) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375457) (lf 6125057705276382412822) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155211) (lf 1026915279751708683) (lf 972878685588357156) (lf 1155211)) (node (lf 11068532859376786292772) (lf 17046683700) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 794641) (lf 9150612004428334268512) (lf 794641) (lf 794641)) (node (lf 974951) (lf 1044923081459761160) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 1116994970222804999) (lf 118759604600920) (lf 1220629)) (node (lf 34638576050203) (lf 139650460008506) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1130511268005314572) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678910) (lf 7231799293808627335180) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1279039888305635348) (lf 900805692213329948) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 981886979388637242) (lf 1597507) (lf 1597507)) (node (lf 135805726957799) (lf 137999447474208) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440955) (lf 8560009907512451268628) (lf 3440955) (lf 3440955))) (node (node (lf 6644129827) (lf 11543412780) (lf 6644129827) (lf 6644129827)) (node (lf 128106595147973) (lf 8486511190180933402696) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906480301) (lf 1130531062570352702) (lf 15906480301) (lf 15906480301)) (node (lf 3441003) (lf 882806692101259286) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 891813891624452122) (lf 1335429)) (node (lf 94569074278532) (lf 9150449846254446313516) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 8412724216084984234060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909361) (lf 693631310173929480) (lf 909361) (lf 909361))) (node (node (lf 7527046280383705464964) (lf 125351036878859) (lf 1044936279760633894) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 109958276907060) (lf 3288719399) (lf 3288719399)) (node (lf 6376022039) (lf 137999850315814) (lf 6376022039) (lf 6376022039)) (node (lf 9445854497302812360888) (lf 101166881308680) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10604437638) (lf 1117002667811340360) (lf 10604437638) (lf 10604437638)) (node (lf 864795044787617948) (lf 13690896460) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709823844512) (lf 137998642167828) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195149) (lf 828755799320117260) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 8043645193033766928412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55530505183301) (lf 8412634137495366893632) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032807) (lf 138001058676774) (lf 8121032807) (lf 8121032807)) (node (lf 3227975) (lf 828759098391920660) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 8560081971703559094304) (lf 2483101701)) (node (lf 3288653833) (lf 1116987273641623596) (lf 3288653833) (lf 3288653833)) (node (lf 1062970472097464516) (lf 1144034160575987796) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 111830139851395718072385586) (lf 792714901499052040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 688139) (lf 101166881685552) (lf 2214731789)) (node (lf 4362477585) (lf 1026940568519524404) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769429) (lf 138000118136840) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056381) (lf 972885277557686280) (lf 2056381) (lf 2056381))) (node (node (lf 50029725442067) (lf 139646433132555) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019871287689374) (lf 125358956118106) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 57731139018789) (lf 1130531059885998102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 7453376395475658784780) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 9371927859933582409756) (lf 12819112095) (lf 12819112095)) (node (lf 1026932878448541828) (lf 1008911876761583680) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 1130512369530224682) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539285) (lf 891794096388620308) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 85769020735499) (lf 7969741127546529169444) (lf 319495)) (node (lf 102815948431523) (lf 9372062976718496792620) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 9150593986731289870426) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 82469680496648) (lf 991349) (lf 991349))) (node (node (lf 3422773267) (lf 17046757502) (lf 1071961177267748926) (lf 3422773267)) (node (lf 1387172460461703204) (lf 139646433312820) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 50033349713947) (lf 138004682096648) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826438225983) (lf 7010429357724455305228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6862900449933387776138) (lf 136347495776267) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744801) (lf 139653412798566) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 1130493677161185312) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 8559964871516177481748) (lf 3391789) (lf 3391789))) (node (node (lf 123705863938193) (lf 918828887084269612) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047028807) (lf 981894675970031688) (lf 7047028807) (lf 7047028807)) (node (lf 893035) (lf 1103512762401538096) (lf 893035) (lf 893035)) (node (lf 3514795) (lf 7969732112650693017622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 1144008871808172043) (lf 7969849213937586257956) (lf 1155085)) (node (lf 97318390292645) (lf 1144016568389681204) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 9371981940512506298464) (lf 6107603027) (lf 6107603027)) (node (lf 139654621749478) (lf 101166075904008) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5704491029) (lf 105558753935371) (lf 130854232637534) (lf 5704491029)) (node (lf 11585104751532957843482) (lf 119859653066816) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832738461) (lf 1103512759985618956) (lf 14832738461) (lf 14832738461)) (node (lf 17249018081) (lf 6272586616372495335436) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223397525) (lf 1116978477548339228) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 8265123232001670463546) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288167) (lf 1130496975964553252) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162431) (lf 828752501322055700) (lf 3162431) (lf 3162431))) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 127556839325892) (lf 1026930673317609544) (lf 127556839325892) (lf 127556839325892)) (node (lf 8523735147) (lf 1103512763743715396) (lf 8523735147) (lf 8523735147)) (node (lf 3285391) (lf 1044936278686892054) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 6493992592248802672672) (lf 1335431)) (node (lf 1026915284114751620) (lf 900814490588217388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 9371954907919625748556) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 765688905285599240) (lf 958563) (lf 958563))) (node (node (lf 1187979) (lf 139647037456436) (lf 8560181054193896308774) (lf 1187979)) (node (lf 4228243499) (lf 1008918473160097844) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856315781190) (lf 138001997799494) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2056315) (lf 96763331870728) (lf 2056315) (lf 2056315))) (node (node (lf 5972877333) (lf 112157300195339) (lf 5972877333) (lf 5972877333)) (node (lf 69823350956079) (lf 126457528238156) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214430691488) (lf 1130493676490096662) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326221) (lf 7969759128750899150860) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 918820091528314908) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 981890277923520576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274569) (lf 1103490771497566246) (lf 7047274569) (lf 7047274569)) (node (lf 3342667) (lf 855785094202769428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 85765396856843) (lf 101165807943712) (lf 4630618117)) (node (lf 7046832165) (lf 9150566939844758159404) (lf 7046832165) (lf 7046832165)) (node (lf 8707854107422429315212) (lf 1144037459110920276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 972858889278226440) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 14630871130) (lf 7305793455477668479024) (lf 3288473609)) (node (lf 105564995944592) (lf 1026943867054456884) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120967257) (lf 16845832200) (lf 8120967257) (lf 8120967257)) (node (lf 2105533) (lf 1044943972181000200) (lf 2105533) (lf 2105533))) (node (node (lf 85231410240267290920763402) (lf 1144034161448697946) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 139652607492186) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304034852) (lf 1130494776270176282) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440925) (lf 8560199054298754662412) (lf 3440925) (lf 3440925))) (node (node (lf 855771900802187414) (lf 1026906484061798428) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 6912794691) (lf 9150620994035402981440) (lf 6912794691) (lf 6912794691)) (node (lf 61030211084363) (lf 1130534359763107882) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490135) (lf 8560262109091584475156) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 94561490010123) (lf 7969759141945038684196) (lf 1630343)) (node (lf 102266058326154) (lf 13690830900) (lf 102266058326154) (lf 102266058326154)) (node (lf 130855776895174) (lf 1035947768177016922) (lf 130855776895174) (lf 130855776895174)) (node (lf 2040053) (lf 101165404733448) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 918836587893719098) (lf 107764488323140) (lf 12013707411)) (node (lf 1573049) (lf 112162668904506) (lf 1573049) (lf 1573049)) (node (lf 12765696388194831515674) (lf 1130491476795719692) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544365527102) (lf 7969660049559096819724) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8043618172539877081226) (lf 1144050653250650123) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 864793390150582330) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365639) (lf 1130500274231050272) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375413) (lf 6493947549655459119124) (lf 3375413) (lf 3375413))) (node (node (lf 1008894837821505680) (lf 1026915279751774252) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973286981) (lf 109958277005384) (lf 5973286981) (lf 5973286981)) (node (lf 893029) (lf 118759604838488) (lf 893029) (lf 893029)) (node (lf 3457381) (lf 7969741119849947774998) (lf 3457381) (lf 3457381)))) (node (node (node (lf 80999653353768227677749252) (lf 102258474123275) (lf 8781695104366632828964) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 981890277923356724) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 1035953265735155812) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 1071946878649925640) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85771907383428) (lf 1116998269764829248) (lf 8560262135479863541828) (lf 85771907383428)) (node (lf 105015911211163) (lf 12885770304) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523620447) (lf 1130491477332590612) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 693631314737446924) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 109961632350236) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 9150593969139103825978) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 1130507971080994852) (lf 135805726941383) (lf 135805726941383)) (node (lf 3350935) (lf 8560027921910960783380) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 7084387488397454164012) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 9371981927318366765128) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291535) (lf 1103509465343000646) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457393) (lf 7969903249436533407766) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p35043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35d291ec6a90c1548ee06e91cca383028c05391c099b348ec91e8cd902c6337291ec16902ca33f291dccff1a76059c66f521b8cba486a91cd21f0d521ab419d92378d5248d2088c05b037a044291ac0af0c15486e165921aa42f485c68d819f1a3917fe02b87270e9a02742ff8226a467094404e87090ea148c63558db922d236da917c1eb0ac6089a916c8090e9548ae6918d05023a32da914c0bf01723292913c231046e32c2912c1bd2447016c08b52218d56332c8b48cc8a43f185c8dc521d818e027290dc2d703fa0bd290cc82d0ed5030e06180bf1959485e0d081a71a7548560b08140a427368c2b18dfaa423206c38b520f8d5634fc6a6856322d2352a893c6370d5e449c401520d8e261b72905d1130fb148262fc92078bea319a902c0470125480e40d8750a403067c0b2809d01022e1e39088190e291e6635686a9171217dc5c3472b88a211546fd470d8f320274386872aa3ff1c9404e51fd813a0f0439291fb90121e5a8fcc05700b236828fbc563078147d6014825ea3e747946af51f18d56114422a91ed9b9a45a46e551e38b920dd426a840e844301c41104703a2d237f2003d1b9000e1c0c8f949658d5a1aa40db833a8e07478c8e4805d0d6e1ad435686ab0d52474419d8229014e02bc0ce81bb005a079c0f88197083a47b43818d5f1a8633ac6bd8daf1ba237340b284d504d22592381c05523ea47c4381826304ca33828f8c05523e2360a8fac6b70d6a065c3558ce71aee35046ae8db91b7a09ac0b284d512c947b60de80a7239247b4691400780ba46cc00351f38d6e1ac435686a9239e06dc1b68334a3df01a40358d40a3d701bc0c291c0800f001c8ebc05d0451001e35b86b300de47a414591b90d56005c014802d239a473c05180af033a06dc04b8093083a107c0b08007037a47aa003c029239a079c35b86b323d20a2c03582a123de015400391f11a8637446e680d508ae13542e4840d23ae050239bc7f70e6d47c611e826319961c0e150806b0d5611442e48a3d04a21d443818723013a030c69d84d51add001e6bd8d3d1aae36146c180d50186001a8f7c6b70d6647a414586ad0d520cec8f6c029239a00b435580af037a10746928d1f1a3634c469a82630b92135451e51eb9a4635746d78d411b7a36e4061829b00d20354003c45709aa001a8f4c6ad03f2097a8f3c6ad0d520d3c19a51e582f247528f1c6b70d661ab4147829323bf01cc8ef51e18526477e0f9825ea3bb107c35591690862380c6fc83d123b6383a3c9c8190f25476e223805903561bfe04e87210dfe1e9427d84708f3b1ccc384c81b0e45001e0a087330e6e1c0c38487230f3a02740038408a3b306dc35686a906aa0cda8ebc7370fee1e728eac6ad0d56474e038815aa387470c0b2806f19f1474635686a9036e0d4419b51cf8d5a1aa419d51cd8376468a8e5c0db0221472635691c780e6096a8e2c82f0fdb20843f642218d5a1aac8e242198432005c11051bb80e247128dcd1bb23714716071815ea38705840b181651a3233e48e0c045012546fe3558453089e46f670191691c0d46ee35686a901560cea8dcc6ad0d520cd466b8de3069e376411b823d1b5a46de8d98d8aa36b01748d9c1f1045146c611b8dd8a35f01740f8822a8fff186c387c70f0ffd46b633286db2357445433d51a980be0df41e451a7803200b410b51a58cd620ae36d871390561c4c40ec81d0d5d468e35686ab232301c40af41fda3221daa0fdc1fb03fa1952897c31309ee44ba33fc4890f6a19fc388c711102946860e2850ea33f04e40b7476190421d828cec65b08ea12228cdc66f077a127a8ccc7870685465e0fb802e8fa7143c32d84750fa61ec4244519583960d0a3e8c7af10421f428c9c6a10db94646416875ea29f0b643b1c6af229e1d8a8c7c6570cfd201e4038636a31b1cfc3d8c8110f61462e35486710dd146263d687c1905a1f028c3c1d90a3d1ee641687b8a30b1ab4182830705a209628c1c73f230320443b1517f805200ac299517d89ee02240eb8196a2f7080412c512f83aa02240cb463d8c9218f4897517986261b328bbc80f10221f4a8bac6f10d2d45ce00a802b076145c60fa81f322c945be8b2916d80e607cc12c516b865a0c1289bc385226d45a603a8459070a10728b3d15d07ae3aea34ec6f70d390c26356830d0611459635683088eef20643bb51638d521bd48b0c3110d99457e05280af03bd45761f383d51d7d456e02f83c4a2b315ac2ba8654a2af02a4056802ea2ab177c8a9c6590a7e454635787dd229f204441141f783ea07dc32a514d80be11641e2514b8d26133a8a4c0e109053ede279843c9eab3ef47aa84931f6d451e339869aa28b00ac083514381b604020f2c4f3088107860f280a303c14506261869ca27f197c34e513d8cbe19c434c513b819a44e61af82c6a26f01d422c8414a26b332c26a8ccea2671abc1a0881f10421e02898c4f7062a1b32897c313225b13dc366512b8d4a100c2ed84d922531abc3e09127905a2072892c6a50bb6100c2e851238cae19f429d880d0fb720843ed51218d4a17a488fc26f223b1abc3ad88011049446e325863f0bde446627986cca22f1a9420184dea22b202c889c82d1055444632b8669096619fa117c1f9045d443e35284fb08f21362886c2b50bc609ba33dc6570cf5442e233846d1839) (ReplayFast.packedGroup 6 0x35d42fe84d51b4645a424d8da09aeb02bc3548d7525954b363558af69aeb04846ad8da912ca366c1938d3f0d521ab436b8d751b1e0bbc5774d758242356c6d489651b361b5c1938d3f015e029c35586a90d5a097c01681f3083a35d46d184d51766365c1af92cca5af0df41d85253814e1ab40f381eb24a549c60199270a58f155c307527182ca01fa6abcdbf24fe362a66fc60f1bb110061938237046649c46a1432783660c9c2008cdf0242356a66fc401015e1aa494b92d71aa64b1c66f4d5380d601b467fc49b2461337e94b84010366337c0908d5c99bf10040d981bb0442067405380530d561ab40608d530242359466f8cff053e00cc06e809d02ba1c840b088190e2a01fc130826925b2355a96dc29f052a371266fccdf249233fa96cc1f1250e085a96bc40103664b560908d6ea5a702bc354844d08a237f470792d18b02183a967c5c91c094b3611e8d92a597182c6d652c9806600d467292491a054b1e22b860b237d4b161538dbea5871aac6c19169093636026bbd297257e35da960c6ab1bd245a424d8de6a57f02ac8d951b7815646da95dc3d307814ae62ab822aa56f0cf41634d37815e1aa42b9860e880308841938d21252e348c099815b015e02ac05386ab236608a41168d1f005a090420e8d371a6215cc2e48d38864f04cc0ad81b3037608840ce80af014e014c35586a90d5a0c9c68e8d2b1a6a02f4151874d25764adc95c809d19b61c8439187250066206440d88090e2a1c043a582331a3e49fc69181eb0802089c0ae855702c2183c03f8d3904921b5c57752bb84420c9c11b8d24864f0c9c0d982370242357a3bec457237d17f635586a90d5a2cfc18e8ae2864f028c16381b3046649cc0ce80af014e014c35486ad067a4aec15185fd257e35dc6c292a504be33840f3860b00ce1df46c586d7064d4afe93f8dbd24fe067405780a30d520b0c30582811b7e339c22b86d700ce02741938727257b1fdc3bd52839aba49fc6ab5273814602f405a8d5724e6337a2fec2a30266056c0d9819d015e014c35485fd0fee1dec193812125054aee0d981bb02423592200c2210366347405780a70d5600ac06880dd083a003c67d8d31080205a404052b9844206cc68e9249024e33ea95bc06b00ce348c9528cda8e9b1aac22784531a6245a469745fd853a07ac03586a90e4e1d3404e82270aae17f430792b6a4c302cc05e80b51a7633741af9260a56f46fc70751df8d521ab49204709801e027438487008ea71f343a94d7b8d5a35ec8ef8daea56b1aa40f5877d06460c9c17786d70c1635523bec6a90ef21df440487cd0e961ca4113809d0aae115c30691bea5634ac46aa527f83e649fa959c41d1b054ac61778dbea55f10746e652ad80b6036c954478f90121e3a955c0db0221045602d8114a55306d408952a7869e0b1a952c06f0d5a09e412d52a381b60412950cb8701394a7e023827d253b07cc10b529b8e4602723cec2ef013a1e7409f52999b5e0bbc6e2529780e647a293fc6ad00e609dc12e4d53823a49fa699cd531a654a56177824ea52711e427d84daa52313ec638528f8c163762946c06b049d499e32b9266a517468c06e819aa5130ac41a4528780e21adc35a86ab0d5a0054025804702ba057c0d9819aa50b0c741a052839ade1b5c3058d70a50320bc3b6c8210ed949fe0938d1ca4fb028c163527b8d260b9a93cc7ab0efe1c7a93bc04b02091c763a987cd0e3949c669e80cb24c30a0415f5205819a0b1a6a7c06f01960a049024cfd901e1e0a0adc6b702b6070435a8d4f24c2065467e926ba4e2262a930cd4f02b649ac930811b1a2d49ae3548b5b0d562cec11081c124d634d293acd350dae34e2939c281058535b633e876b8d5e2034410881e82b735b446886ab16761aa45ad8d4f0ed649445af86ad24e633f40d9815b03b22d1427e8d16a4e71dac93988cd24a22d7c08e92751a3606d408b527591a21aac59d86a916b61ab411081b302b607645a284fd1a6949ce3b586a916b623443558b3b24a22d7c3568cab0366056c0ec8b4509fa333a938ca6b24df03ec5974d6d9a9e34ec67f82211a3a04746564d4f8d561aa43568d4f00e2088406e815d02ee35b4938812124de35ba938cccf0d561aa4937cb5b167649ae27e926b168935b69308d349aa7354c68e812d1951354e0928123195934ce6998d6d024233326a7c76b24a22d7c9368d1b195604840928d451a76353c1af8d430486354c34982e4a4db016c06d8114a4d71ad4358851aa4d3182c69c467f8cae11dc25e867e8e231c443da5177a2ee143a6f5c23d1a791dae3568aeb0ed61aa435692410d562cec3548b5b0a0635423b5cddb14d6327492d86a916b618ec324869f0d660b2c17a876b105a1d7c40582d705b208141068b4d0a9e163c9338b590d26047c6f552678cca19f2932d21f1b25498e41787c390421f0a930c6ab16761aa42818b5aa4bf0ae41a0480f9022203a92ec7290139496e6a382211a5549663df87d710691ebe41087aea4af197416582d8a4ab10746f4525384be36ca928c33d0d5a49445754b5f8d5a2d7c928c6a916b60c7457f46dd8cda13fc36e524f85960b5a926c0710d5a096a925c1b323c908860dc8220a49301c435586ad01ba05f40ae51eb819247aa923cd410b923532922d1351955490e91a833aa48306ec19d523f847a)) (q (ReplayFast.packedGroup 6 0x4a5c6d782ef0d561aa435686d716fa13546e6833f883a00b41144267815e1aa4305833f064e100494b91ef033a014c355869f0d52001c9348267093a114c22885c488a7100424e84530dae4afc11e8d8488a70c9c200929723de001c934819d00a6027439387f70ef6114c19285bf047a35da2dfc32708020bbc95f8dea893b100411e91b688a7100494b800724d20cfc19391ef033a014c3558453093a35546b892b1036a34e470780d5237e0274391881b0e66051426a8e0722d2126c701449d80a60c9c200833f000e4a5c934845323de06743559251093a17242e2809d0e4a20243cb8df50b7e34ec6a88d4d036a45a468d849b1a9537d62e286d70bf633fe05780a700a61aac7029169083a37f41b7837f1be91716355845724c116fe177832708024a5c8f7819d00a6027439387f70ef60ca224ed1ef033a1a7c6ae8d411932112c0da809d1a4636f4391881b0e6633fc24bc0d509aa17142df814505da127424b9126a4ab45a47024453a52e47bc0ce86ab0d3e1aa4133cd651a8e32746f88db31bda06d42298d2b013a0354391881b0e661d443cd92c10b921354207837918ce00340a2837b0da209441788267224d2d7e20092971b660c9c8f780af014e014c355803703d2003c128836f0b92495219fc2b9080202bc354860b000e1ac435b81c106d60acc94b83270d661ab49388b5f1aaa36fc19f828b03e21004055822896bf100405780ab014e1aac11e82291aee2d7c01681f10b924aca938c401047a49c2395c72b1c06113470349ff8e42027219fc33f05de27fa938d2bf1afd49a696d82991b65100605786a90c161002929cdd50ae2372a4b2c2ef16ed114e355844f08a637a48b48de6880310040de89651a8b351415282a71b3535166d682a31be125960608401036a06f405386ad12ca36b46b88df11c1e35146df825f03e608cc6c54d45864e3554034819d00a646fc04e872310361d4439980af0146029c35582ef03d6093c13091c302861354703916908321074701841f06fe37e41e991da92cb030420081bd064e1aac4b28da91bda35446a28dbd05de494c228926188aa1c0e3818e04a4a735146de81eb064e3544034819d015e029c02986ab013a1c8c392881b10121d443cb82550b9238148b4841d1bfa0dbc1bf85631beb4aec6fa4d45814e1ab412f897d83e608cc6c24965818210040da81bd033a014c35b86ab0d521ac422b8d4506d625949298069013a1c94404879712fa49a46ad8d9b1b46364c36b9260a4d308dc6bdc2331af5498619f84d51765494e19391f692cb3514193896523ef34fc11b8d429a8b115c0608327033a02bc05380530d5635140ad8d3f23ee47bc6a09247013a17248b4841d0e4a483c6a5836f06fe20246a48797257547de1938d75a4fe08cc69e4d45880206d44b28d451ab608cc9414d4588ae03040ce805300d2027439288090f2e25944be87270fee1f2c39088190e2a10040de80a70d5a35d436b8d4509aa36e412d92a504c249c46794d7580d2029c3568db304b64a94130927119d935160ce8d1d8a1a141a670c23319c1324624c8495224d25f605780a700a61aac35683fd083a00b41b7837f04be36d46c7897d24612596060896492fb158c95d4965814e02bc3558401037a06d422b819d00a601a404e872310361d443cd87270fee1dec4b2841d06de45a439288090f2e25f46ad8d6907b247da4bec401036a1ac435a851b014e1aac05781bd08ae06740298069013a1c8c40d87510f361c9c3fb877b12ca106420f91690e4220643d286a90d5a25f436b82ef131f14345c0497d9bce14341ec847092cb01a422b819d0d561a7c35486ad0ef2366c9298c9d1bd213542e48b7b04a2319c206840f05e21b444be47798dae0bbc19445ff8d561ab42ff8d648e9b17245bd45ff9ad60bbc2e484d516f5100620080a70d5a34842ff8d2304be07cc1198d1e8bff100405786a924d21004690829d1a6a1d342ff83271a3601a4648819d00a61aac34f86a90d5a1de469884d50b92319c5bd86d10dae0bc469589651a3a02f404e872310361d443cd8251081a103c4bec5e906f20dec89347798bfe0c9c68d8069033a02bc05380530d5645a420e8d2f005600641b7837f0ac634b401c83d307821e543cb881b10121c04392800f013a034c05e80b519f6347466d8185020117fe05386ad03ce07ac12f8d22880304846ba8401131e0a8c193819d015e014c11b82330bfe34ec6a88d451a8634f41af927f24c222ac95a8d408bff08cc11b82a3033a02bc02986a90d5a01a44be8d5f24e64a0c0f582ef15de0c8c3bc877b10121fdc3a585ff044e4b1c6b8497d846608dc4be92df1bc20d7c6e8497d8d524a9c1778d7b1afa0d7c9668b03027213f44be81d115f135f66d8927f1af94a9e35586ad25962b8a4c7cd750242263c6b282371bb637141af92e0931f04846ba8965014608dc6b192a71abd1006200833d1aea0484051823725c225944c752e181460b1c6e248059042201431b4401867a35d420092df814608dc1638dd0a5bb07ac17792d984c2093a4c7c2c71abd100692885fd067a263c28183270d561aa4359849b09f6352c5a491691a9a100c59284011f6d263e18c810b064e06fc2fe86a925960c7409c898f03a213ec5a452cb8d521ab42818aee9aeb048419386ab1a7e356c4b28d9b1b52) (q (ReplayFast.packedGroup 6 0x4b5469a4cd98bfe1aac26a8cd922d235ac0908d3099b304d46b481211a5d17fe200813517024a5c0df832723de067402986ab037a099c177829f013a17fc391881b0e661d4491b813f0012093c12a826119b237f47079169259d33661938401252e47bc0ce8053013a1c9c3fb877b026a07bc05184d50b8a1b5c8db8324970302bc355923d0efa37f496992548bff05842009297026a06fc0de8267053e0bbc19391ef033a014c355809d0e461c9c40d87f70ea21dec91b85ff1bfa383c6b7916902c605947028d1719ea17248e0826104a517fe133829f05de1aac26a85c50dae0c940e18d6922d217fa2e2c6ab2379099e3558de71bda45a426a8de8837f48c426a8dbc826b0c9c200929723de06740299237088e04d46aa8d4119b20a8404e41358d56099c09a86ad0b8a2dec3548b7d19fe48dc19381bf0bee46e22e2cd2904cf33fc5c081c10b8904d609a8cff088e48dc1938401252e47bc0ce80531a52099c04e81bf19de46e2133ccff170207bc1938401252e47bc0ce872310361ccc0a080d504ce34aa694ccff088e48dc1938401252e47bc0ce80531a5234b404e4d379b660a846f84d2d88024a5c19381bf23720a846ae81211a4534a667f81ef064e06fc8f38d63024233fc2238401015e02ac05386ab1a6a1354698841d1a6e0dfc6964cff9702111c91b832708024a5c8f7819d00a606f46f68db31be20a8404e872310361e6c67f91e31bd133fe1938401252e47bc223819d00a62e0491b8df11b660a8404e80af0156029c3558b5f883a34dc1bf8de4826b2e0409a8b5f038206d42e2c1b70b8a33ee24d8d2a99df0a846af4b5f96be06f40f791e719b7358c0908d2896bf05845c08447246e07bc1938401252e47bc0ce80531b6637c46b282a102c6059404e8d0f19da1c8c6a791c1103635fc13087010ea22d7a5c0c447246e0c9c200929723de067405580531a760274391881b0e661d4466c8b81036a34746778cff027e357c00480d301aa093c67d8261236647ac68f826919b533fe0da8401252e33fa68ed1ef0d561aa43568cff16fa051406a927499ff0bbc6af4cef82c20c9c200929723de111c0ce8053246e34ec04e8cd9170206d4391881b0ea21ccc05581391abe33bc67f91b31b0a37d4130824f1a3a07a468f4df5815e028c05386b50d561acc04980990032012420e84369b0b37d424d8cda99ff01dc0b38df5093633ea677c0ab033a1004193929723de111c91b8d3b00a6027466c8b81036a357c930872310361d4405780a70d6a1aac35991b319fe4a3c8a192a71a3a09848e08cef24e610f268ec32708024a5c8f7824f04a607a46c58d850b924b0a67fc0ab080207bc91b8327252e47bc223819d00a634ec04e8cd9170246cc05186b70d6601dc1488cff03a60afa67fc3d9064e100494b91ef088e067402992371a76027466c8b810e4e1fdc3bd872510121e5c05581e1045a0cf42ab83250a0633fa66cc447246e100419380af0156029c3558deb083a34dc1bf8d4897030c9c200929723de111c0ce8053246e34ec04e87270fee1f2c5c08dbf1aba33646de8d118dae34725c0cb81064e100494b91ef088e067402992371a760274391881b0ea21ccc0f780a305de04fc004824f04c20b0a66cc32708024a5c8f78447033a014c91b8d3b013a1c8440c87a5015e029c3558d5d07b236f426a850d1b7211c420f841897030c9c200929723de111c0ce8053246e34ec04e872310361d4439980a30156029c0b08b8124a2336495982ef24c2051400480d3049e3444130804901254ace6ae81631a0949465c0832708024a5c8f78447033a014c91b8d3b013a1c8c40d873325660bbc0a2800b07b24942959c161064e100494b91ef088e067402992371a76027439088190f4a028c0538d5d07b205946738045012a107c0e2847097031ad4358851b17014abe20f8470a287348c66d8d1f2382359e0f492d8970348dc193813902c20c640df8d6702c605945c0928f22852e0635486ad1a32345c28686d717014a9e05780a3014e1aac20c809519e6135467a528f88024a5c91b8d3b088e0c9c8f7819d01560134022926119dd359e2009297246e34ec18c8447064e47bc0ce80af0156029c3558d711aba35bc93085ff1ace49ce1bf841c89331264893527181460b0a928c32708024a5c8f78447033a014c91b8d3b013a1c94404879701564942930c053013a1c94404879707a60dc4928c3c1237f155c11651b7867a0afa6facd351a2e33d406a8167027d37ae2009297064e37560ad92471aa935de2e4840e9abf348c24d8dbc9a770a7c9624d378e4a20243cb836f005a014c1e992b9078133fe02983c106ea33fa66fc41d1b7117166f681b71add114e8f38de084cf479c69441ef84ce07bc6e281b7037a357c0908d2483df099c05786a903de47c494741ef88024a5c1338daf053e0c9c6a182ef193647bc0ce80af00a61aac34f86a90d5a0274391881b0e661d443cd84531b9645a46e68407093a37642e48b8d16f60954129840b0da6135c0f6c1ef03da16fe2f49126893b1aa49684407853e0bbc005800d028a101c12a4453864e100494b91ef04ce36bc14f819d00a6027439288090f2e02bc05386ab08a637541ee849d07820dbc1ba92ae893b02bc35485570ab2337a229c32704ce350c20080af0156029c69b8dd91ba2) (ReplayFast.packedGroup 6 0x271e04c877d037e336c6c186410d561de48b486490b1a1aa43568503138e35ba4c7cde723b235a428d898e938f01a40d582a100a60274269813905e2271c39088190e8e04d46c58d859bce36148ec850d1ad1271e09a86a90d5a366c4e383369b171ca43e687f90e4a20243cb82a1026a1a7c35486ad0ac6126419d8c9c9b0b1aa43568de7066e476419e81cd1ad1336e04c81bf035601a41778cda99c30dfc065844099b7030414f877d00a6027439387f70ef6140c194479999b610720dfc1350d521ab40df8799252e0cec6d94c8b9b3608dc6e24799991602640df8d830ef204d435486ad01821e646a2829b054a0cdc6c989c7869e365a3ccc6ab00ea1ab412f802d0836107c0f9825b04c219048b486490b1a1df40d5806900a6027439088190e2a359c67084310122271c2fb85f90f3204e44e24d83a37237c2645c1bf19e636ca4e3c6b50d521acc35684410122360c35489c689af46c46d641bf8ef202640608c8b252e06fc94b8d3b00ea134c35582ed014a135a176d2970efa01a40d580531a76027439387f70ef636fc36b82ed1a6e358e94b8d3b256e0c92176d2970efa01a40d580531a76027439487cd0ff21c9440487971b7e1b5c64c869f05da12642ab822c9a6f185c6d7422d80ba08b224cc4990c01322e04c83191a8a1904355877922d219242c680750efa06ac03480530d521ab404e872110321c5469b86d71916096c12f802d03e6106c6b18d83827235be5c685f51711359e01980829ac7107c1308053013a1c8440c87150c8219242c686a9010a338404889c7939617d44e34ce199c23392645c6d701321df403481ab06323514029809d0e4a20243cb86410d561de48b486490b1a134c34f86a90d5a06fc64c8d8f0ac6322c5c482ed0933175c1bbcd2906ee126269bc07500d21aac3568dbf04b6097c130802d03e6106c6c5841f23ba00dc0418cf899b30294163477989aa030404c8e070efa06ac034805304ce36e4150809d0e4e1fdc3bd81350d521ab43bc8cd884cf1ab4133477983560a843bc40998bfe0262696c2371b51026635480990c1533ae222805306ea33aa694c05319d70f641e04099813238146758cf31bd934461a78de099e704d48e74ceb813211746fe83d906ea02a422280c100d2014c35481a912fa36f414f809d0e4a20243cb83c119bf155c303497d8d5a25f2650c0bf016a33aa26bc419083e135a5b6cda1046e372a200cdcd04a708dc6d140998d52182c04c84d5026a1aa4356845b19b102663548b8108020a7c65084d50356094c03480530d5234b406a80c10892027439087230e4a206440d88090f4a1ccc3a88797027e182c22480c1015202b4052845d1bf60f645b68099049d100626a86ab064e100403a845b00421072650c05b04a61aa4200829f17021aa4305806909aa03040d580530892027439288090f2e1c8c40d87510e661c8440c87a500b604d405480a508ba37ec1ec8b6d049e026409f80d102252db602981e7001a07ac1e092b91b4502660b086b50d6609845b680930132012421b4b6d88921ad435486b30d5a10f4679807d16da13f4238440189aa0c9c36984012461094e12981350d521ab4650833b1bd9336e01080b084a717fc12984d5026a1aa43568cd9867637a2129c4d50d561ab41778253003e006c01080ad04be337a650c6ad05de36f4039897da3d2097c4be8da89703116c30545ff88b648f2129c4d50d5a0bbc2ff81bf00e647a412f81f304a61b4e356807304be00b4355845b0839094e1298da28bff0bbc200c4d5026a1ad435586b3064e01d422d8419083a107c016837f0882100426bc06901820f648ed44018d5a0a64058825f019636ba193c6ad1b72099e03991e904be368c0f982538466360a09ac0c1026907be21883f6826b100419380af0d5604d40f78d4b22d212746f541ef826a0c9c200929723de0674057805304a607bc0da81b719fe2e0404e872310361ccc3a8879b09ae127435584d722d21a7c35485ff067e099c06a814505de0bc464e8ded1bd217246bb840d18ce00341bc837b0da216fc128433f9a720cfc6f845ff8d561a7c3548c991b6648c46918dbd1b7e1b5c24b8c6689af34bc6db8de7067f0354177814484cf34ac69884071aed07be200929704ce48dc057813519fe46e415081ef23ce36c2133d237080207bc09a8b8104a60c9c94b91ef033a014c04e826723ce06f466d42678e4e1fdc3e5872310361e6c3a8873323de0674355826702860504005833f05de379c6f891691aee37a219fc7270fee1f2c6d98d5d1b7a34446df4267833a028c05386ab02c2099c19f84d71bce35948b4816302ca37a46878ced0b920114206841f0129135e35586a90d5a0bbc66c8b7d16f645a436b92ce867f35c46f891c305de09840a28009049d099e6d98d5d1b7a36fc36b81c50a0d094e09a832708024a5c8f7819d015e02ac05380530d5617fc0db826719fe06fc5c0809d0e461c9c40d87f70e661d443cd877b246e0cfc8b48d2905de07b470286d7065107b6177869f0d521ab42e484d509ae101c5c6825304aa102c65086d303d934b669a84d51a6134a670784d50b890cfe3558dfd09aa0cfc6fd4cff99fe0a7c1508de7093a37c267fd2971b6636dc24e8d3a99df34ec69b4cd982c235a40b181651a2633c46a791c11ace36022ffc5ff19b2)))) (q (q (ReplayFast.packedGroup 6 0x36cc17885c918ce094420686d10b7d1e6635692a504b633b4130842501051de66bb84091b6610949528cec8b8b1aac8b48de9013201a435a86b306de002c1b981411bca08ec11981611bde35fc1f7854b009e353c21e83b2822f110c207809900d204d402986ab0d521ab40d487991a8a0274391872710361fdc399879b0f961de48b4811712fa101c2e28b8905de35dc5be8b8d8dae38125c4c6b50d561aa43598b6d0dae141c2328409182a48c4952843c96db38146de8409254a109467a45c5881e014c04c8799088601a40d48d45013a1de409a872310361ccc3559169022e25f41e7872510121d2c056836f001a0f242ab8226880f1c8c40d87510e6606a403485c503da101c5c44117835201a4355869f0d52325c6d48da31b5a1b5c6338497022e34824bec6ab22d21c8c40d879b01321aa45b68b8912fa1b5c6338beb078617d4631497d888602a404c806912f92e26391881b0f361ccc0d48443014a02a404c80690b8a07b420482ef083e108421281431bf233e40b08049012925f64be8e051aee36f25b6c72310361ccc0d480a5013201a409a800b028a050411982ef02c235f40f689c716cb0d7c0ee49c78d6a1aac35486b10a364a0c0e28c59131f17dc62a477981321aac35486ad1bfa368470186d716fa0bbc3bc47998352110c05480690d5a116c22e8dfb1b420a8c04e87210e46206440d87150e661d443cd8799081200142038db7254a096c678826101051e6615180a5015201a420f8421084a37cc67892a5009236dc96e80968ef336dc119927f1b01103e04c86ab0c92190435483bb0ef248f42c6840f1b361fe46c1440f8ef248f46a2844700d204d402986ab0352027420780cd131e01d43cc498f8e4a20243cb872310361e6c32083bb0c921634223809900d2263c69489c72426158c2048d77084a363c9528ce4938f1c944048797088e026432083bb0c9216344c78d290e46206c3cd83d900d21aac3568e0f1c0e36b40f6848f081215741778e0d0842384c5b283f31bf1263e35586a906ea0efc7028e070f9b1b5c631440f888e0eec91e872510121e5c391881b0f361ccc0d486410c92163404c86ab0d5225942078075083a0dbc9048d28881f1ac435a851b088e0eec04c80690f9a34a490985f5081d259635886b50a36026435586ad1c1e35c40f6850d12c91f3604c80690d56002c1ba83bf028235ac0e28c528ef30eec04c86ab0c92190435487791bda366c0d587cd1b0616343fcc56318c617dc62f47cd888e026403480530d52116c6f483750f9a337c67547cd8f2a1e5c40d88090f361c94204809d084a0a7467692a51b651de622381350ef2351408b80690352014c04e872310361ccc0548099026634744be927f0936347c1198d208ef306a405680a9088e01a409a80530d5a1de404e829f054636a46c7849b04be34843bec0290225045e05681168ef3116c22386a90e461c9440d88090e661e5c1938cdf1a510c9e0d4809900d2002c1ba814505de0c9a3a3c6a90d5a067c19d8d648e53032c24c47018d56158603a841c8abf1724575449980ba02c21ffc3e308e10dde11b823b24a50c9605282c283db36fc03991e91b5a08cc6ab41bf888e11146fd413785320a8c6c94099813206fc09b832504aa37b40f6837684ab030403481a905de383c12a86171ba1095635591691c1e37f422a82a100a6027439288090f2e1d2c1ff805d0e4e1fdc3bd872310361d4412a8453a37e34a212ac2a100ea1aac1b7800d083a095405285f71ac50ffe70782a11bfa014c9178da8864b06fc09b8dbd00ea25f209bc0c1013206fc70281371bda0c941bbcda908a6001a192c1bf03db0c9409a86a90d5a344419b4137813206fc707845100d2014c0d482a7013a1c8c40d87330ea21e6c09b929703da36f209bc099037e383c22880690352014c153809d0e46206c3a88da9026e36f42e482ef03d6095209bc1bf1b520264707845100d206a402982a7013a04dc192c2371ba104de039872310361c0439088190e2a06fc03480530d5a4a9412d825f19ea09840f380331ace01fc1ff8137001d06fe06081bf01321de41bb83251b06126400386171b89126604c877d00d206ac0df877906ee0c946c182a100a6027439288090f2e1c8440c87a509321aac8b486b50d521ac43568503171a263c2fa84d387b201d43558b88893301a40d582a109a604e41788053013a1c8440c87470d5645a409a8d850a0612642b0855f0d3e1aa42fa8611224e196c626449980a6027439088190e8e1c9440487970a061ca43e687f90d3e271c24c833d193a13ec0e691d919290c960d5806905de030414f82470efa014c04e87210e4a206440487a50f2e2db419286d70d521ab45c686ab22d201d43be85f50c2e372c1ec8b899a520dbc27d92af08350c963be829f00a6027439387f70ef6376428182b906492db63be8053013a1c9c3fb877b16da1b5c192833d00ba1adc35982c7019646cc14882c096db1df4029809d0e4e1fdc3bd805d0d5645a47018503064a0cf48df89c780a6027439288090f2e01d43558d2906de336420e4601818202721bbc0c1037e026466d86410d561de48b486490b1a271c5b685030efa01a40d58d830542014c04e87290f9a1fe439288090f2e134c34f86a90d5a35a42b18b890c0208dc2eb82f119360dda6b4d2651b35) (ReplayFast.packedGroup 6 0x956029806d0e1a33aa003c0c1000d050e2fe92cc81b336fc03991e9081902668f88dd8800f099c003400d85de2b8a005c6ab23d9001e679800b0c2e001c04c929719de01a4029800b064206a404e872310361d44399813300190266005800706f500366df92b105e1002e00580070132050c005807323d2364c1238d7a800f04d435486ad0676001c005809900d2014c355869f0d521ab406c8255252e48f4934845b08ba0c9c64f8dfb1bfa379c0068db684ab1aa400380d90c16117411b8da081b3002c3548dcb08ba12746c983770c09001e00580990d56192432086a90776036412a80072372163430b87f91b25095619380d904aa4a5c04c800b06f1095600580d9013209541bdc617081909561dd86410c92163435586a91b8a364c6ec8dd10dae158c63140d9a47a002c04c8255252e0364003814306f606a4190437b8132002c12a929701b2001c1bcc14319de01a4029809d0e46206c399875106f60bc417783218c2e360a178c09900d2051400482b3049d050e35586a90d5a4a640a18dd881b304d435486ad064204d435486ad06760362176cdd10936349206cc45b001601a402986a905da116c12a9297001601a402986a91b6636bc14c80d884ab04d435486ad0676002c1788379048e026412a8d2d07761904324858d0d561ab46c992991bb2158c5bc42558016026420382371b3609546d644079b8a09546ec437980160bc42038378881b08dc6d644078c2e135a1bdcd371b7d0de66bd8d9285e304d435486ad05e20c8619d832685e304d435486ad0676116c0058c8b001601a402986a9026e0362176d2db01b3036404e400b8016099e223826684ab1aac35486ad05de1b5c5be40d7813a0f14391400d85de035a005c135001606a43a391d9064d002e679800b001a0954176923d1bda4a5c04c86ab0d5a37f46de8e0f22d20bbc3a68e0485db01a4029800b001a095467f809d0e46206c3cd929701321aac34f86a90d5a0c841bc8c9d1b66360c6f3916905da37a212ac00b001a4a5c034805306f648f4677809d1bda1c8c40d879b001a4a5c04c80691c1e36f412a82f11c090dee005800d252e017404c806900a61aac1908cef013a1c8c40d879b06f236cc6c182f11bd201d45af43798016003494b805d013204cc09a86ab0d521ab41bc80cd0162239449f86d725610de639387f70f96003494b80990d561aa435689650dae2df428382ef0a1a3572190d23d001704d435486ad0676002a178c3751aed034635586a90d5a2df427f8b7680170c9c005800d252e0c84677809900d2014c355869f0d521ab404e872310361e6c0688c9d1b66379c6c191691bd237b4176c5c90ef22dec633840d06f20dec17886d10846449a068c00d252e0c84677806900a6027439387f70f961c8c40d87330016029404c81350d561aa4356840701a236f4177814396f617dc5be40d1a52e017403486ab0d3e1aa435686d716fa319c28382ef0a1214349188c99092e3574691811303be034490a400b801a04d400581a9034e16fc695400b801a4a5c1908cef028637b40069297064233bc0348053013a1c9440487970e46206c399814300ba026417682ef028a002c22942eda52e36f20a1c321001a04d40a185bf19f5050e0348053013a1c8c40d8733014a003402e80990d561aa435682ed05de2df49308143028a1b5c6fc816101a2034c68c8495809a0402176c00d092a0bb22dfc05d0efa08a2190c00d252e026403480530d561a7c35486ad08b6117419383211bce327c6db8dfd1bf60bbc14f80d796f62df404e85c30b961b54391881b0e66035c0a24327835206ac6f6432180d2014c193809d064216fc14f8dda8b7f003494b83211b610c9e22d83268643116c052800d252e01a40298321064e027489c8d65053e3572190c00d252e026403480530d6a1ac40e0851b064e0274190850d1bda0a7c6de43218d561aa43568b7718b2315412583211b650c9e35480d999be1c9440487970e46206c3998ceb1a520c9c6f4400d99e6003206bc0d901ae449a207c6a919bd0f1640d879a867f01cc05841ed80ea1062006c09900d2014c355840f001a099c0f68ded1b36379c0d591691bd248f46a28d83013a1c8c40d87330f3617143bc42678d561124222870283db06a4006840f013201a409a80530d561aa491e8d45013a1c9c3fb87cb0b7e017c0f68da91b5a1b5c49f85070a1a356c06680b083db1aac8b480690352014c04e872310361e6c04c86a90d5a099c1e281ed05de2df44e381a900d20264391881b0e660bbc0a280d100be04d4089833e83db1c9c3fb87cb0e46206c3cd81a9013201a45c481ec878b0f3c02f836f0789099e35591690e46206c3cd87330352026403486a90d5a25f413382ef16fa050c0b08799138f35dc5c64799826a25943cc8de284cf1aac8b487270fee1f2c391881b0f3606a404c80690d5207b45b686d70a0e2fac28589c704ce11a420449c7a46236ec20483ed084236d24bec72310361ccc0d4809900d204d40058145028208cc17781611afa07b44e38799819a2d922dfc6ab0c9219043548dfd1c06163436b920718c5045e06681de801b103c04c806900a61aac34f86a90152110c08b8ded193a379c0d5916908ba37a46a28d83013a1c84391881910361c5439987510f361de4002800b001a0de41bd81450f32)) (q (ReplayFast.packedGroup 6 0x3600681be84a71aa4129831d1649096e30b8266839b14340e6411980e61adc35986ad23c2096a006c00d0232099c356807304be07cc1274267800e32ea127c007244e32d208cc0070232332a09bc727013904660068118826b111490e4119826e06a40348007196a32dc65d8057018e111417781eb013a1c8c40d87330ea2093c130826504c63294658806f008e02fc8f580c9194e024c0698161027d02fe1778266801b1ab400680a7033a02fc6a38d4d1a7e01b402b82a3246e37546aa927f254a096c2288d3d19ba098409a40bf800e33040038ccb0d5a003405380bf04b60984952927f05d601a40ce8118817f0bac05f40998132333a175d2370019099e35886b50a36001c35586ad248a333c656850d16ed094e35586ad15d62b8c2018ade837f001c66040bf800e02fc65b40d1800e335a006c0071956001c660806901a21ab4006807304b60984952927f0352001c6658119800e335c2288cb500ae094a068c6ad001a01cc12f923d08ba03446a88d4b0232126c68d40d1801a48f422e86ad00e6097c0688ded1bce046467d40d180d2034400680730d5a096c13092a524fe47e40df800704a6332a08cc029003e0462129c007196a32c465282a3026b00f421280bb01b34a8404140d1864e0c846a340bf85de001c356855f19ad026636b8b3e801b001c6558085000e1aac3568cc1248a0032042c007196d00de00380c51959002e26a8de0800f33cc00384d7006e002c2ff86ab00ea04d43568099010a057c06e83790c2e134a04cc221010b001c6aa86171a85002e042800b252e0dec35586ad00e204d40af80dd04420bac042800b252e0dec35586ad00e204d40af80dd0442001c0ad929701a1002e0038321006e0bb404c8253001502660428d45006e099c1788247017e026422880d8817f4934130806d0d561ab4038813502be03748ea8161017e0884029809d0e42206438a8379046e4b2403f8ce504fa48fa1bccd25023a3422178c4970b810bb604282ed252e170c1bd40d185e2114c2e480d085e3141c69c42ed806e099c03882210d561ab409a815f01ba0bc401b8267044208dc17640bf826a02f405f91f319410bc6690811d1a050216042923c84cf001c8fb4085806e04d435586ad015202b422e808502be00a41338dcb046e08a46d04267806e1ab405486ab026a02140af802904be0bc406e8221000e0c8405682670456155c2df42f1a5b649a46d74267806e10042218037026e001c190840c810b001c19080c108ba110c6a18d4d1a960a641784037800e04d435586ad006e351c92d8071084500de13381350d6a1aac3598037010a4a5c1bc837b00ea106420e8ce10931021601b8007026a1aac3568455010a01d48b4841d1a9600ac0af408584ce00dc09a83790109170e35586ad00e204d40af80dd0442170417584978d561ab4038813502be0374110800702b6172424b45c18d561ab4038813502be037411084d288ab19041338649077616346a28037000e04d402986ab0d520c842e083fd00ea1074015836f06fe468c6a48d551aa2483c1e984550dae0f044aa879710121c9430045c184ce001c1908d45006e04d41bc80c107761cac0038d551a7e35342b1825486f31adc35a86ab0d5a0de21bdc0071ba90216003815b1aaa34fc6ba9246806f02b40548267000e04d435586ad010a0c841bd92971a76101c01b437b800e021419082671a8a02a409a86ab0d5a00dc110815f0052037412f85c122d20dec69745c1800e056c91584d30b920baa01bc0c1088602a4003815b00a61aac3568d4b1aaa45a49238d4d24fe4a9412d806d1a7a3374130809d006e10945c380828b7f0304221825505d734c408e8d14810b099c1758085015a1aac35680a9026a101a283c5c91a45134e69c80d1823a3462042c2210c820eec324858d0d5a02a4355813502be00a412f8d3b01ba00ac8ea816107b20304221800702b6014c190845f0836107c28384d31abe01ac04e872110321c543d284710a1214340688249010a16fc2fa8d7123ca33e22dfc6ab0d5213fc63145079a6a047468b44d39a760f64060805309a6141c03586fe8a0f36fc2b18d8e89a70eec32086490b1a34ec06080530a0e01ac26945078d5236fc36b8b5685d7030422180a5000e056c029869f192635541538507252e47bc6a085c70b820c846a8809d0dae1c9c3fb877b1ac60bac6484507800e35541dd86ab0c921904354858d1a7e158c6a887cd000e355469f856307761904324858d054e030422180530d520c8422f8d510dae2554269c09d0e421c9440c88090f4a1e5c269426784ce001c26bd25b1a8e1aac3568071026a108e0af80dd023a343a133c6a90c16099c003845d015204d435586ad1a9608840af8d2f01ba0dee08e8d1284cf001c22d837b04ce4a5c0038321088602b405480c1026a1aac35684230442057c01480dd0456155c12a829f092f348c229c11d1a09108e1339297000e0c8422180c11a820a7c1784267800e116c133837b9a9a0dec7024267800e0c8422180a9026a1aac356826702be00a412f840d053e0a8c6c7440d81820bc2133c0070642110c06086a91a7e0a8c133437980e247540af801d01ba0de4058440782be00a4114437b8442126c6984379819603340cd437780e247d40af4321835a06c469a82211aa10bc6354826799be) (q (ReplayFast.packedGroup 6 0x2d965b2811d02563ffa5b2cf51024a3eea1c4c389070e19523cec06b053e1e725afc381076128061b2835d0d9927fe0668355057d271e224877a8fd3012c3f487a086b30d64366440180b610024bec3552409259602783b092ab044c015915a927f00a408248e585960bca416c429010120a60518332904f0ed42f58fb6904b00b410e48238a961a4c2de48218ea2136240fc287050a1b3240dc3530d99206690c881c90230df48ad48098d26132a403d171042d200e1be815e9003007c10b47f98bc20e0a3fbc37d078d0a361b883c085130a3436482888fe3062c049463d874e17ac31e854c8fd7152c1da47e98052041a1c1c6af0ef20d0a1c0c383070219523f3c1ab0ef51b8e37183388fbf1bc489e47dd8e261b623ebc3f107951f5634985ba8f9b011495147cb8032451206cc06701b11f26350920c889b02dc9004255889a09523dfc06b25290ffe06083fe8f7b163c8b347b5888e34a23d5c0671acd1e8e353921a8f43012c10b479f8d4246b23cdc3e922b91e66356916a8f2f001c89a47918cbe45022e8c6a30ba1174e35185d28b9f1a8c2e745cd8d46173226ec6a509b9136635284d88a7b196429e413f80d204fa041c067010509460358250828301a40a0414580d205121e0c059078101fe033807e881701b4205422780ae089a204c06d08110206033808085b7197416d42d98cba0b6216ec65d05b9123632d848c8917196c24544898cb6122216bc65d05ad19f632b867c8db31a8436c42f38d4e0bca26fc6a509bd136e35284da85f31a9c17c42f78d4e0bda17ac6a705e91a0632b8680890f196c24346db8d421b6a36fc6a10dbd14fe32c853e8a73196429c453b8cb214ea3c5c811100d1e2640887e68eff20443de477d90221f72386c8210e191d5e41087568e072024381477b903227fa3bcc78b0f111dd63c587748ed31e2c3b4475d8f161d723a2c78b0e891cbe3c5872e8eb71f5c3ea47518fae1f223a6c7d70f7d1d2e3eb87b48e8f1f5c3d147438fae1d0a399c8010fe11cc640087e88e5720043d0472790021f7a31bc82d0c6d1c9641687ea8e471dfc3d547218efe1e42357c8290d5d1c5e41386ae8e1b207c357470b904a1aba383c8230d5d18de4018636801f1c2c00747058e0e003a381c705001d1bfe02580fe8ddf197492746ed8d4a4a4a36ec6a10db91bae039917a8dd3197c8ba469d8cbe1a72373c65f228d105603a8414813701bc04d409780de025a2a7c6610a9d105e03a8416883701d420d422b80ba08aa12fc07304bd0966039825884bb01cc12e46d18d521bba34fc6a90dd91a6e35486e8860b1ab418246998d521b9a34bc6a90dd51a5632f869489cb1aac27244e78d56139a274c6ab09d1138e35584e2878f017c1e3409580de0252049c06f0125044e02d81128a9b19842a645558cc215522a8c6610aa1154e33085528c0b197c34b46018cbe1a6a2fec65f0d310c1e356830686071ab4181415980e205620abc07102ad0576038815c89d71aac27543c980be0f221e5c05f0795002e1fe800a83cf01cc0f345c7800e48822e2c385229908be02e822e8b87001c66745c1800e33322dfc0071991157e0038cc48a0f001c65a44d7800e32c2269c007195912760038ca88933001c6534497800e329222ac00719a5114e37986cc884717ac366441d80b6472a207c765081b20043ad440786c61b342f5821a879b06d4911419380b64aa20c8c1930d9606421bcc5ef05150cee2f7843685e30614022810882bf017c1e6415b8d7a1b2c1b3400b801a477c00691d900da1aa4356833b033a06f4005927f254a4724130800702be32a2005c2f100161aac59d400b85e2056c005800c85e300348f386a90d5a0cec0578db10b92182c8dc400ba3ce002a114c77f0f3d057e0038cab195a49146588ca501aa00f40b280b700fe050409ac71510321cc2006c00d04a5026603380b904d600f403f400d81320034003815f1996330403681b323aa05dc0b091e50442001c65d8ca924523294653829900aa06b401d822900fe1c5c40d8723026908a6003826104ca493465b415f8d621adc04c836b05bd026604c805d001a01c435586ad02be06cc203415f813200340af8de90266017494b8db302b608a42e480291b0648dc8d142ed8522032c163415f801a04cc0ad8099252e00340038ccb196e057c2e48cd682bf001c65681a300da4a5c02e80710d561aa435682ed06f20bc42ab860f045602bc014815e83cf1ab412f4099801a02640038cc103664794099815b03ce094e0038cbe83cf0d7c0a180070d6a1acc6658403087a079a04cc1bf013200320f3c25315e502fe1069122813b015402b8d20813304cc0ad8071000e1aac3548cb5199632b402b82a300da068c04e8cd708a2172465b924d24fe4a941308cb1194a02dc01e80d90806026204ec06d00ae001c3568037088a027439288090e96103c11381e703d6097c65b400d85d606fc20682ef017e003220cc007248900360069297000e32ec35b86ab0d661ab48eb81f119620a2c1319245140110360069297010902fe05f80cd06f60b1a200c1b501610dee003835f197d0de635485730c0d0c9e0f8821c8643001c66542f1800e32dc01b8cc919a60a7c222805906ea0f5c8fe40bf800e33040069297017d0bb622e849c817f001c05f8cb6801b0034175c0071955) (ReplayFast.packedGroup 6 0x4408251f7824240fa8fac0ab0142078c18981de9d3f3b1411c8e9e9fc33ab47fa811d1f513a2e02e805b003a00447458fe1023a04147c651f3a1d2158c87b51f180be43a28f7c5f90db120de1a08779106d47b61188ea09a630c5469851e9839622a28f2ce63047239928f1c0a1058d478611d82432051477e196830b06d5477627886cca3b701747b78f63047638c28eacf9d1c6e08ec7c051cb9bce495a8e4c237046641828e1c05f00ba40de2948588a06308dc858482d8022007c10e47bf81f234aa09ac30d0609002605d81ab02ce1354416813500111ce622e83c68e3b40dc11b903081a702bc05281e28013034c0b38140800707ec8eb400185de0994001813f0002002438e40038e721cdc3a9871b0f7e000c03f512d861e44b20a2c4d502891c7614a871ca3830e3432a42bb809a0eda128c06d0b9207ac159825124060aec94d51bf81ee0d0c24487b10f0546f622d838d082d378e6669174934b1c2c39985cc8f8f1ccc3e349738272378a425c84b01ea03e44d2484b92e603dc555483da37a20f407c884aa37b03dc07a8888a37320343ed8538a36f1ab418586cca36719d434c51b18cce19ea8b0c6fb22c146b631982daa34b149429c517b8c4e18a46f5517589ea146a8b5c1b7067d45762eb84fd22ba18c431385cd22cf471436c515d89fa175c69e9140a29b177c10682db0eca1d9c393874b0a7618c424451478cca19ea8a1c6c90d8e065c0ca8045012d3f962948fe4a28313f426c513d8bea149c2e65139862a17bc048828ea26b0e8c1d5802ea187012404d50bf86ce0aa430d4dfd8cba37f285ec673200b1be43024fff8e0e460416b482780ea01bc0138013104e10e27fec0f71bd93f962d8854c9e2f09ac78b4fc180ea01c427884e69ddf10942108eee9f770a743bd4fa185860d9a6b2cd650a1d3e563a584869eb301bc011801300e23d4608281989e9713dc21e4df589da37d2709c0fb1c1f0b64706c769102e463a703c53b1c0b1c9c3b24e039ec205947674dfd8ec61bba6fdc80d0ec21bba6fcc5250a7537d603a807109cd223632b876b0b5619f243ec88d062637940ec887c9be7100c2e64df18b4a14ea462c0f905b2379c45c48bf8806136245cc4b9114f11dc244487d80de008c0098071114e21f446282cb1be20b643b3874b020a22e40cc84b909e2122423b88be9be303e445c488d9082229c43e88b90596213e16c87670e9637b2420c84101ee03d44464841908203e44274def838a3db26f6c475095612226f5c4891bd30b646f3c7690f6d37960378023002601c408281908ad315a432a4de38bba092417c85cf0e661dc26f0c7ff0e15376e38587270a71376666085ce9bab1a9c3864db98d4e36e26e8c2cb229d373627e84da9b971c3c3854cdb99b61c1a6e2cd13090d36fe02480969b771a842ee85fb234936e62ee8249103a486417941ff83fe080432a4db78caa08048b24db580d60a5492e4db386be0afa6d8c243212d36be33586da9b5b03346d4c1b7016110be279842f0d99368e1f18fa09b4311741e54d9b84ee364e0f9825c9b1f06dc1aa83329b170d7c1a890bc9b0b177c6964d8388ee136a6c0c5250a7935fe21284211db135f615a91329af732a42e74d778c361c3c4094b6596ca35dc08e812b200a17247f24d779aee04947a585c91eb135de7ca85c91f8135d676f81251d9135c693184da9adf0b7c2fe4d6b89aa102238ec2650e3935a61f483e31ff91c7603f871d2519359e2c0822a9acb1d6c38b4d6381d246426afc04f1abb152c10e4d5b83d209a49464d578de61a626a8c5530bd617b404d4d498372038c0894d1b88b2346a6a3c1bb05fe0cca6a2c5cf1a870c6412383029a7b1d4441a87c70e6617dc2e686250db134ee1418d398196025a69bd1810f0534d61b481890d9934c627b8091033534be2d585a51595327618c8c9c9a5b148c29d4d2b88ea12942444d2988ea129436e84890f6220c2692c6f90d99040e0848015020534862fb86da9a3f177c40e4d1d8cb61c2a68dc385078d0ee632e870a875f0ebc00c83b89a331fd43ae910c9a2f0124218837f0761345634a86430a9d344e3a587169a2313f42874d0f88ea1ebc2434cf58bae33d2684c31d05ed34160a781989a07177440e87250ba133fe37d851499f71c2c39985d299f31c943aa476f8ede460492b4cf58bee1742679c1d906d133c62788cef829e1392676c52d005d339630986d899c313f426e4cdf80d201b464a847719bb1f1466dc7b10911335e296852b005d334e25b8487071e1102667c30d0d9933360eb81d10161332e15a8270999303ec0b94cc58952329a660c7330e1532fe18c83429977486439e4cb78d5e188c8c74cb5903a0b2c90c82f899631dac33d4cad85960be2655c06d00d63262654c80f0fdd329e3b5918e994b01a403381c902e132863768c9f99361f1264ec1c106d1326e407918e993314942e94c9788b6182264ac47709bd324e17f9240992301bc06480b09917005410b4b8d89ee44bc18980b100de065a5c4c37d07da456a0f2c1ed0ac20dfc0f24b87809608725bed2110f290f96330821c87b70f6c86183e5217d0f6e1e983db218114762f7843e8a2f147435e851696f703740d9817702ad2de605d803f0852020a5bbc15723a603ac271457f808a04122bdc57b0afe19525b6c5330ca9))))) (q (q (q (ReplayFast.packedGroup 6 0x17c266880107d643aa400c05f099a089c02e908f0022007c1198d5d20d913366c582271002242c7128e6d09993a4e05580a1002207740ef8093012a144421a91609c4b242c02f805d07d6427c11b90c49b17089c02f8db3044e017c9478d8a9b670f8c1f590fc9b170fa41f190fa92170d7c8f1418b815602847d781dd0a22144c0c586cc9003089c400805f00ba40b41e782330476408c82487eb07c6410a400c227024e088a266d26100be49748424463802220021d9c169016e0202113c05f00b6394c1138ebb09223af2113c05f099a088c02d8e531d4e331c2df83cf0042004408d810f1cd214442898ebd1216010436682270bde17b41d985bd254d089e224805d00be3a1c0508463044e0a5c1518e9b1b160b12113cdb300ba017c7438051003e47fc916822721b136ce02f801f00d64362231c0a100be031c6d98e9a844f07ac14e83cf044e155c2dd84629217017c75e84490a26144402e8e87198e16fc1e780ab014201440108011003e1a4c95391ed07621b3420f835b03ba05840c5830f062a389412e8067007602ec0408e931f761c52020c35b05cd00260208008899b017c753805f079e242c75d84cd0d26486a953c05f254a3acc1f08ebea54b0f5c950c3d11d71436612c8e929ef30f447524223a1b2017c11191f91c79088e1118f7921b2126c728c05b07a2394294cc05b0936127286cc3e321b1476e1358082a1b30f647bc91db079e0fac02f90d9101243f294ac5290a993de600e8011020a3de2949c237047a3dc27c3c2331ee90d868f1835986c20d627bcc2231ef2016c1ec849b1c593de68fc805f1c7a0fac7dc83cf00be38f402e8f791f0d4a3e3499283879e132a2b2c5f90ac949fe3b482dca4eb38e41ec8fa2a4e719a48c75269846e42d28e8c0ad00421c048e8800ca3b747e402f91db07b20fa47da51db80be476c71e52659fd208dc7ef5261855208dc842525d8466418a92dc021002213cc1d8524784623a6a917c6710d2947f601080110cc20ed2005c00b0641088e8fc82229c1b383492b51ed804200441da85eb0761441e1f483eb220d088e8f6805f1c7a0fac7dc822300ba3e1c1e78f798fd608cc7bc51f1879e008400883b0a3db0f6472051db87aa38fa8cdc7110cf5415e29285d90a7540e6294854e9fdf47b47464feb8b7a16ec2948552889b01a4226458b8ec20b722c3c58b0c86161a7d7c0ab0142078a74fcfef024240e23f5c02100221faa736c54b1059396e2f780910881395e4068e2f8ec20b5a70cc20d0ddd385e70b8e311c2a05947174e179c2e38640b38e5a9c2f05a40b18e16907302ac05081e302191ba67458ea680c3415c374869300c202ac050801d0022078c082810c8dd320e4374811d024202ac03080a103c60074008810523b520e637480ab00c202840f1805d00b620e47e6823b1f8920e602e805b003a004409381051eae08ec7a446e980b6395c05580610142078c37480a1058e491473246e980c2028402e801d0022046c0828e431c6a08e41638e368b3f017c02d8e5907ae394a237c05f1cde0f5c734446380be167c1de8ebe873b19c4374439388ea466a112c3bd1f45088e02f822307b20f8c7d7422380be38f41e88e3a821b016c8fe406180c239b474f9057098e491c82b86930b660fcc45a88c108de118c463883911920894111805b00a2393c752810f021a0e741c987089d3f0184736924720ae163c25184c70b6622d423a88c7046e08cc2ef88c90cde36143ec87db0f721ff424f85630c353a2e1ec83e321b139b682b80610d2639b402e805b003a00447ee811d020a3e0a736c05d1d052df65be8080877f177c6b240619d16415c37c91f10d160efc0308235003a0044082805f003e39b471e8e330aba08748e188c89cdb3fac08d8e6d1d3d48762f691629cdb0d7c7364feb80b6395a030c05b00c239621dfc01d0022041402d823b046e01847f58f5706be049c7e64061803a0044082805f077e01847dc811d1d7d0efe02e8f8f023a3a32030c01d0022041400f8061238608741df8e431cfa046c1188e6f06be3a821dfc11d04663dfa030c447003a0044082805110f2043c0868839116a232407c822504460efc72180c100c21c228f8c6050ce647c474588c90aba43d290dc05f00c616b475f4ec587b20f5c762520d87b243a2882c5ed0d99415e02f910520ae0fe44575057a20a22bc2da925d24b6483402e8011003e481c10e922f243a486c82b522f846608dc917835f20c9497690682df21dd496e9068ec0a20b4834882525585723a72882c05f1d820f64882525388ea121a928c5b307f1493e15c8348a48f491c23688c09f9f124c7e7508580be01747439055a0aa08f484248f3857223ca923c5b5115d491615c88a8a47f08c41198e9ca47b361491bce0505ad48c605082c700ba4856744921520ad48be02d922b9fae39ec0909024a45338cc08f8e48a44f08dc0958f74a443393408f8e36a43b017402d8e89205f3f7c090902ea4370d7c90ac23d210d484e02e805b2426392c0958f48a4270174092811f1c69483e02e805b1ce204947e7490b895e12c4485520d895e2302904c05f00b63b0472b84931d79481e02d8ead21de04947fa52039d56048c72751fd9ece47f471c805b2403046c72751fd80b6399c7b3cf670242049c7a74f679ece04747e451f9803a) (ReplayFast.packedGroup 6 0x1b32961c01f04bd478637a91e09a4b197c69252c1995a07f437752bb83e6154a95cc0fb1a554ade2368c00a56b130c28a52b3874e154a3cfc5f70f3d4ac60278440a55f1b7456b52a999ea17dc953c73310661b6a952c3ad042a154a7d6cf9f1f5a1b5c7d44cc18d42330294cd18105b14a3e32b865b15614a362fc8daea50706cc0585261875a110292ec70d101a499a67dc6a319f5451e350870d101a451a92dc041110548f6311870ca45f1a84916c6651119330667a85d71981486e3d787ed090e18c42e9448d891a47f66f382dc920f010448351f18cb243128f6c1f904bd478634f86970cea325a8edc0a304be00a40ab51d18ce21a5a4dfc5d7137d431635185d921894576244913d8c6a0b6265ac6a7196926fe2ef89bea18b149467d4e8d8d4219946534e5b8bbe32123b5c76b0d0136161cc88828f3b164491e4001853200022c9c1a90f390d862c983608acb19ac2b2471da3c21c7212ac0c104a9221e2ef88869b0317648624d55807a476a6a6c5f722b9209e2798826828b06ac0a24d3d8bae34f2496c4f112590ece2228e8c807700ec1d94d4b89ee396a6a0c5d91b0134fe2eb913c91f716446c247ab816a1eaa3ccc30b0f311e4637b87908da701a4355806d1a9a45a46a5806b1a824a5c69f86d31aaa192432088fa82bb1aac356815d0056474c0578561037600328d5c05f0b7e4a642e1518b8de248ba88ac6f1231524264848df1012d33be0f68417005a0e2c677825c9be3005c12c4d038d8e1aec34c869f0c8a0bfc2724cab8c62137a496c14f09cd247636486c7122b053c272865322c9243e034806b195924260528259005a105a47dc5630b1a232a473c17301f624b2442c6a10e151d6635086a512790be6395875905f22214234894491331974353870a912f191c18148858e561b1c35d85150eb20be44968467122a130c4ab871191261c44888487183b245d23acc5d50eb21aec036806b10e232ac2e88cf5227a17cc46591b310ee17b44a948718baa1a8c32e8cc090d3130c487839b12111d66351865d00da01ac681806700d6447430b827085f3197435d85d500da019c03582f90bda17ac48f88690d4633042e88cf5227a174c2f98923119618cc33a869b0eb221be88e82708eb30c6415a88f51b72221217cc7590cba1aec2ea806700d624742f7886f12a21a8c4388271056a23ec66086a300d201b403585d119ea44f42e985f312a6232c319881d0cea486434d82f9065a239a438c6a322391d662ea875910e217bc44b891e8eb317540358067042209cc3ac91810eba197416b862f0d5d21c62ea8871112f32ac29287ef0efa221a449c0f91bd9221e1068df0910b237419689228e5744548f6872b110a17bc23388868e5747c444b85d500da019c44c888708d2224c8e8872b2355226688a86170cb201b403585ef10be22648fac6a31a05474640991150c321b1c35d91d0a3e344542f691ed8566217a8e8c5150946130c340889ca37319b436c51aba35610aa88ac89923721fbc3be85d5222a217c2f685ef112e221c29285a5235614e28dcc5d51956225c2f6911510bd46ae1cd888aa22b1754033806b222a452e3fa875d04e1445635d85d500da01ac2e8913d19ea17cc46591b31141441e014801504391fc606487f0995332a48c750fd8ca2162286cc6f30d2d43161cd8d80a13f175c2f085df184542162f18a34a0ab3d9c75550499ece393c7b381231ccd410e1ec8db29f773eec5ff85f518013eee2fc85f717f91ef67dd87bca047459413b916e8f373eec3cd8ec29f770f648834faf8b5a16ac5fc4ec58176112c06c4ebd8caa0e0474ac531005d3a4e33291ab0db13a361b98421081139b62b887389ca307e412c4e2ba0aa08dc92e4e258ae608b2485c0e3022120060de83388fd712ac25784b31879043e2238429007e043c06c459f8bca14e21b0c6670a4646e433e4227895212b4492404186c2010411383d900b60f5472a44cd846239221b0c0411002089c1e7836107b2452c2cf442d89ee066a1b0c041099a2004113842d0b3e0f3c92d91fd00b612748f687eb1c92242c1b08e4c9217016c02e86918462392a216c3d91ca1010611383d90082242c4008227085a4a0a237c179012910b634992a4880f11dc24342238db244548c740418446046c020418b8bbe14fa020c22707b20f3c4858801085a01040c5914b08dd062e05580a1004200447d781df23ea1a441d8835f23a247f402e8011003e13dc36684350bde387471084071c490106216822707ae0f641e791fd1216200492d8e6d23a2144c8f880411c563a4c21a81d9031501068fe86930082151c2de40418d26474402086cc9cdb0f641e7880908dd10b6113890b044610b4400469186c63eba216c03b079e20241e791fd07b247b401080ad00ee39b43808011076210b4348841f0176019c1eb84470156028402e8051003e11bc7468513085e3b141ad81af03ba058418a830f0102097438a8fbb1d291a461e784cf0d261a4423791f50d9939b61e791ed004200441d880ab014239b47db84f7099e077c349846e9cdb008400883b123da10f2712c2311c3536d610b85529b174a343a98db49217089c1ec8223023e242a6aec75b0f0d242e113849b1d812006113805b10020f6472748018446089c08e849b1d5913361ec822780be089c2668e8b044e)) (q (ReplayFast.packedGroup 6 0x334e32e83fd2646334c0f693a108b64cec608881d0f82469432e938325db19a49764c118d4a11a4608538388d23022669ccd30bc627e2669c5eb273a4c8c8f0865d07fa334c9c78c6499a717ac1879397096e4ee451e8baf056a4eec311862d0c5e463c406881719a61d5c3b0877900ee0b5c1a08271040a0c6412393830aa54eee32e8707262e203c333868118be3f945fe53b9896e13dc187865d00ea0ff435284770e0e207438687b10f821e042448c9501de04cc0ca81c1230a0c641a18afea72f19741fe939718654c8e8f0830f0cba01d41fe8c3b18aa29145db86a50bc60ad440e870d0f821e0464a81332646461264fcc9f25b713c448a932f0bd64d5264fc821193e4b6c0f693a108b64dc68b4865d07fa48f432e86a1103a444c9b892e725c64ec29b8cc4b25c64ea296dc821061e198435685eb09ee1b349b8908525b61be49dbc5e314a54b6e9da92db0df94ed62f18a54a5b74a541fe85e3147a4b6c528537187fa4ed437c8c4b18ca4dc464753b58cba0ff437e93b3a52a48f49d8c65d0d42207488987c127524b3462f93af89fe47ba9d4cc33273e311a64fc821193e4e6632e93a12751327e9cc90850bc628f464f8a54a73319749d68c4d18ce12dc3529399194d4eb62f5925d1d1a165c5fe84b727574bbc62353a9895a0ff4746923da72e319a410c65d07fa315452285e310413af633a8ebc99fb072432e834919fa48f43c053a78d5a00bc1688ebca34313fc8d053938b4219949c94bfd8b1e16a42cb854d0a522ff29d2c65d272d4e8e1bf841aa74317842f18a2aa73f13f48f7539da52a4e7299dc6f12675208623c86a518f61c5c2818820a73b1bc43388c970d314e6e2f185df14954e663328b5aa72f1a949be53958cd24c5a94cd2990c4618bc7075393a4ce38be891880d0c6638ba9c8c629246d4e3e352881d0f824692702ce051a594e368c091aca717018c098538984b2459294cc657253132c632b8cb0a70f04cc9c2c319060d33f60e48cfca70719441815381a2ee463a99ac20b26214a6698b87070c524a628ccc743233147162fd9335238a36ba9bfc65d188a340c51c52bba57609629bec7170ea2443a9bdd335238a4d9a8d2cc79221e31927cad1a51f2a1f829bcc183052145468a891a4a5bf1a8432d8a3d25be29129bbc6a10cb6306c96f8c10a6eb1a8432d8c5b25be31b29b9c0f909114aee29692ba993f0ff464f53718cb6327c973536f87363712896c6ad22594db602783b4a6d7177438b53698266091c8b253678bf619ac36c536588ee37129b1c20b22454d868c0862905ad4d7e07c92ea99bb28f466e8a44a6bb04cc1834d0384224c42677c6d722652476363891d19de116c681535b848e32629acc4ff0db1054e0a9833109ca191434b49df8bb217744ef4ced8aaa153c1d68ceca6af381416e47bd8d42199498b474d8e9a1d2c336847509fe1ef29aac30f09de4c7c208814f122a1394327865322de0c142a98431075a09640cb8f51003e45aa9a9c65122dd4d463bc9288a69f08142a7534d8cb62d1423a85dd19b54d2e2638694a693138432a4dc58cb637129a3c65b268b4cfc38b4c238d5a0c3c0a78c229ea302247a853438cb6323c63c86a10e0e4d063d88d2aa67f1d2c449533d826605ba560cac70bf62b0299dc6710d31026e023809a890b12146a0491589e20c3c48a51c18716470293fd27f0d5d4ce61858d24a66f084416e4a298bb228a299ac5270bf61732999c5dd0bb6275a997d32f1be22424187814f1ea1308e272863f0d99179661185e70bca28aa611ca4b0bd2308a514c5dd0bb628a2998c64509c94cbe0148258a65b12dc995c0fb25d54ca602088aea64f011c04a53259c0a0b6a975d17b25d54c8e18c8340a643081416b531f89020554272531d841a34b298dc6470f314c663b387690e961abc316848aa27b03ec89e848aa62f197465347d389fe1f4a98ac4ff1ac94c4e1c28459082d4c4635185250bb24c3e8a8853a934b1a8c29285d91349333e3568ccea61b13ec6b2530b8cda140c3e45309815e0ce2749c5f70a063a4a64dc66519354c1e1888d24a60b1bc48e849138082244a4acc4ff12b14c0e014825ea5e302bc9784d5d9aba0d22980c83523dd4bfe0998caca5cb177c97252fd8056006408252f980424be297dc65f0dee1b3233fc0f90cfd32662ec8c98a5f302b42b04cd389ee20343d78cd2a5ef1bcc8d952f58dea1a620fec1fd11c93746353865d1ba14bce3a587e099f7116c9784cab9956187c31085d30f8e137a655c81d19f61f046554201840207cc2a752f184be00b42b052d9954e4b645574ca98cce32a469f4c9f8cca12dc64f92cca363165c8d852ef874e3f92976c4b7194d4bae8c792e9901a45763b087af22b937ae2518dea9caf395c34051e1865a478292ec6a124b94b9e6478c650d424b7a66ed2cd08ee12dc66e52d9a5b22aca972c5a10ed54b8e2d7852925a1376e29185910bbe376a94ac5af25294b86689848aa5bf44a4966478b82660c643c582c902694b763498e66a5b713f4966926323df19ac8f752d99a9a2aa296ac525110d4b4e47d861b0462159a968c6730b05368e6d18e38a59f460416e52cd88ee45023dec48707a2127a3cdc7bd0f35462623b8c952312121a965cd37069102fe2d380be99fb0d2467e867ca593006410e52c58c72) (q (ReplayFast.packedGroup 6 0xe9c1d28d29020e0d8c1a98195033605240448d172436191c33b856f0aea0c0c22f93a704b1486e2a0921b0b75041e6da85410b1e0c3c27b93b327b20e9c1d683a51a521fac82a83570b76486c3238663060a0c0c0998179048e041a90dd3df27720074241921aa7bf00a424193429ca3017472893dda76a0c0a82ac3a70fd60c3c27b84c5032a352482a53a7803e02c290dc66126864e9c8ab805d00be182c2c6410789ee17ac21e8db5071e0ff4311810723122cf433d880d0bae486a9ecc6fd1a514aee0388025271141262d493c521dd36d627b85eb20924f6c6da5269a12649a47554db59b6a4aea9ebcd4923094aee69485eb061e4f5c32386e125760c0a824c5eb209234f46da84c90cee4f5c02f83f4a7af13dc2f5844127ae01bc0469343277141262f58db51a521bf426284f70bd60c3c220806f011a4aec9ed93b9276a00a49ec8303022a04141a9835720914f6e97c8436a7b31bf401482d1022a0414181835306ae41529ebc30f0c9e194c2418553029645ba6dac02d003214ac6da4895912a22449dc53d588d211b454653d38ce24dd29e8c1ed279f116c99d53cd8a4e17d42e753cb8d4a1a8c55c53c988da2a429e3c33123094f1627f84fb1579334e2018cd29d270c3c9d58305036e06522d4ce93158a16a454953c38cae1daa749cab515862b1c7498ac4a78317a455053bf860a0c1c03993b4a77b01c40398306a777027c05381e31bc94ee618793b5005e4ede0a59388a76b0b44169802ea76701c40378198a76341ec760823d218d4dde183807326ed453e32e914ea6374c6c9ba53ad865a0da29d5c195033203240f153a1856a294a9cec6a50d4631929cccb3d16462d649cbc4fb22554e3e35286a3167532de40b8cb6a7071bc46b75377865a4612375c3030dd619529bac6f5065a1a5a9b8c6a3166a2c6c9b2c81d0f82445a9aec37f082d4d4e2018ce0a687198435682d10a5a1952997c4031a994cb62eb93b4a6471a8c9ca53018cda17dc36c52ef8bae178c51e52e78bae4eda96fd2df0bb6177451652df94a617a461352cd8c4e0c642e784db048e4d7292ec5af0c0148f62eb93a0a37307541b551a582660c128a9c8370db5450628191b89ea317dc20191251026173412383190c620c1c099911698cf15349a98554986f082416b4c318b1216145ebc45d22b5188e08383fd25b6188c5178a311a9a28e2311c1070bba1a8c32e83fd22d22ca43118bd70e161ccc69f8c6718912f5e2ee830f0cba0ff46708b268c47041c59485dd0d4619741fe862326fa30da311c10716521774187865d07fa338461a8c310a5211b45eb85b11a7a188c016801906fe085c2a84d3d8bd64bba618cc310b2e4972694c6610bd644b267ec58f0c353386351881d0f821c2c39984fd19c2450409986310c4e174c3e48cdd848e4e12669c4790a0634f426c4c9f8a061b62633cb8125c5204e2fb85cd0c4a1b6a1a2c31903820d12083c1072736204c5a28b2f13f219745a68211131603ec96787070c5e0b6c620c7670e9634aa5fec7650e4e221a4e2c6a10d4a319a409c107061e204c8f08b45138a053c48a8cf1048e194c182831917fa27e2484c4f103320654484841119212ff65a68bfd15fd30a67a880b097fb084415a910d139710343c28340938b0ff49cd93a5167526a6077892b83820652409c107168a24ac4d48623071633c4083939b07fa204c4e2937507364dda4e2cc87073630a24d4c4f7168a041c495830f1352053c48a931f08221394329830527120c6400b801f1ea245ac0ca80ef1a522d6a4d4c3fd020e4e6c5a2892b0cba48f432e86a1103a1f049668b3a9027041c9cd83fd10260ff44d493a518cd26a63509375042216948a9492ba736197451a8c4d188208444d484f1122a24ac99749a98d420ff49be8c32925713dc4958a35061e053c48a8411263e13941238653060a4e2418c80170dba3d44417833f0eae0cac8868ba4820f041c5a289cb074e11b4588499988da2f9a4b4c6a526c9204e96f8a548da31c343c083488c47106c278932f1229041e64f8107168a272c8f085eb273a188c84285e314a64cb44b4462393522d6425b862301f64a62311c5eb12d2266415a89c50c4618bc8c7880d1026205c3b0870f0ef20b5c1a082050632154c2aa86430b1e1b4450ac5f30c3527162f5865d0e0e4c5c40786670d0227149778bfc935317ac51a89a9174a312c15a8cfd0b2e4eac5fe4107968a041c4e5c469164120862348b98820f2d140838c9f0d5a13bc2f58821210a4ed44e585e314a64ce44b480fb142a07243e9c4a50fa5272e84284b70bc64cac4b44821820e10442098b45193e272c4108c8f0bd64a540af92b70b6a0fda410cb45193e272c410865d0d42207488987070f6217ac66992951a5603ec9d789c499a7272407d9342904317ac32e8c4d18961a8494a881d188e444c9d74107993e45a441081ed08364e84052845b00560064049810719a64e649b84cd3a742197461d8c55148a26ec60d86a508ee03ec03e87071dc23b6c3d8848f091120861fe85eb1042334c84293b519ba178c51e8a5309fa4b3494a87512602294266ed0850bc625a407d8cdc99a717ac41083fd1396197466993b325cd334e6268c4b252a4ec24e5c65d275a313499689ca993f0c3c64f8cd309e2053c272864f0ca645bc2a985eb1239) (ReplayFast.packedGroup 6 0x172437c8d29168a1a84863865d0e1a1c5c40e882f0ea21c945138f5101e62cd2513d2990b921be46948b1a924b249460d45c996921724863865d0d422d143868717103a20bc3a8872501e60c3c8638b1b1ea22cd24a1c6a1218e0c3c2c7870d0e2e20743fe882f0ea21c940798942929b0ac430d49438bee186c1598a271ea228ea492c5b508ce2fc22e4c5c90cba4a644a186a30bae1c343fe8925177625345248a0f056a163c2d7861b0bea31da492c1070b9224945d0ca0f01560ce441c49259b6a4a642e4865d12861a8c18784f70bd6175c38687fd124a1c1c3d886af0eba20bc69488970b5e201c2fb855325f20e3c23b848b107203bc18c81991b5e10c45da92ed148524962eb892514622e8450785f7056a33f24a1ca45128631ec5db82b5141e1a842f1858f0b5e1c3463987fd0bf2186a507c4f70bd60c3c63383ad0b523af2311c2b30572283a2e4d2990266053c90d85c90df234a48638c5519de04cc32e87170ea2316459a865d0e2e1d443114cef8cba1c5c3a8932298ab486c32e8c548b93053c90d81330cba172486387170ea233bc9a7932298b3307c9308c58a69f2cd432e847726e14c8e6168c0508f2445a677c65d2436431c62ac7170ea230ec62a8c7b0c4711dc9aa45c9829e486c32e92990c4633bc2eb870d0d5e1c5c3fe875d0ea2172459a85f70cba053c90d85d70e2e1d44357875d0e1a1ff46da813300e232541fe8af909ee23044f9905525db0ad497645c9829e36d427b85eb026601c45dd894d1492316415a9055192a0ff497685f50b9231dc88685af269d25062fb84f7061e351415a92ed0a52250482a4cef89ee053c6da921b026601c432e8c55148a250c63d8bb708ee415415a85e30e1a1abc38b87fd0eba1d4426f84db07fa33bc976c5e30bd6186c2c7843d0a9e01dc10282748c47053c90d865d146230ec5d08c3f0c463a4c15a85f71b964bb297cca3b17560ad42d7868f0582181c85d52ed89ee17ac30d8437074e16b45ec52df94462d1a96dc5f70fb94a6607980a89be30cb49bb4a2388d22c8a4a3c339230922e635086a3191d1cd62348af2872312b491e8af50cba053c278830f253232dc0778779253a06540e08343063237c418340f3829e13c496d84e6815302a4079928f25b21cd455d8391154d1cd60798735156202a45518ac5251e11dc9cb8ad48e6b02a4079928f0e6a11a452f473595524b641c8d3cb19890d4e5618a9f25b24f2c103c717103a1d4488987251ea104fe07c88b881e702a45118b3d0cba4bb423b80f3027e2d1c591850b225504fe2528c7881e74bb423b865d273a4b7c38b874b12d2122407780f301fa2d6409f865d08ee4e6209fc38f08ee197496f939d0e0e460438b875102c20ba460e894b128e291c1a98391225604cc0d592f9027e0b2416b82070e694bb69ce865d25be1c5c3a88c3d1896302c6ddc403221d288e0548a23247a36ec59384b7175b4c8c59d4a0d941a35145d64dbba43630b432e8cc4944702a45118dbb0d4a197491e92eca74b14a42a852f9861e4be26ddd0c70cba1a94662c669198935166dd85fb0a4e35129aac50309b5288e5118b29162e2cbc20193a4a687072c1a44703a7aa2992103c2070e054cce2368b0498132ca458b8465160d288e51185e90bb628d2511cc090bba288a6c1d1291b054be644b916f2712154c00b86c725394b6699993c113c5315e54d8aa7155f2abc20192d886a730741a98c57222e31e294ec1950332032404b526188ee445a92dc017005a0ec290dc6a50d4631528b8c89722de153a4e2c6a31389455e65b876905ae18bc3148ca69b9b11dc6e650c7a18e176c2ee8a26a18f306c2f48a44a10b18bc16b50558a5a14ac9dc5049a15e185c8714ebd861e225c2f5854d0a9e0e948b893b89af735ec33e4e938bae4212728c6a50d4630ca6dac4f70bd602349304b8da53a085c1688302922f4ea462648978ca214b49c44839861e0c1418382d104b11bf627b85eb0cc21ab432a934305a6455c2b0843d00de4ed405583388dc30414749457585620d021a9cc5708ee30f2054c0a9020f17ac9aa892c815334a427b85eb0cc21ab46da83a5074e0eb40548107229216a42ba93b527720d4c01482011d7a16ea2d4c06f00ea10f22bac7eb1226496c02086a310ce245c33485dd262d041e0838d2901521bd417044c588ea37121a9c30f276a4ee418186e127bd041e0548db51a521bd441c830f074a0eb427b93b31a520e9c3f584c527724f7c33a86e107924f5c7f990ef0936439a054cdb527b2041c1d680a9003a0412054cd29074a0eb444b835300e2029c0548b8c86a70eb41d2893f2771041e27b85eb27b215d46da83a70fd613141d683a51a520c3c9d981071a2e41241a9925b27b915d66da83a70fd613141d683a51a5213dc2f5830f0cc21ab42a585750dfa16a49e2907b21de0d4c1ac801b1ca2431c11890a08aeb36d42ba8106803701c400d93be912f0c3c1ab8177020a00749df4575875a0c3c2ba88972712052c082489785a604122bac3ad127d041e9ec8db5075a0e9469485eb061e041c68b905506c60d5c44b8574a0ab17ac6da83ad061e041c68b93d91a5241541a983030ca20b4410b854e9a2f080412c4575861e13dc9d985eb1a524f7c9dc825925f210f4086817906ae0c1a083c30f09ee4ecc9ec8db5075a)))) (q (q (ReplayFast.packedGroup 6 0x12d4448c3a71b6a17ac054830f0b6a319c2a6807120aa4f1403044b5896a041c55981070cb611dc55293c52255220e0e5874da6a21aba25ac10718ae196c23b84fd2256297a103c20701511196159861a840f041c10386f91a52253454f84671525081e10385af0b1e271408384651a521a3425a8ac315022aa44ee85d71582196c311c2b51bc112d644182c10c46181c56b89e715322a2c56984b5056a17d486546238582181c31189e3152e2a1c56784b5056a17e48654623938a11b432d89d514f217746e58a0a88cb081c2d7858f020e0c3c2328ac315522b1c32d894288cb48f49e4846514f62a6c550865b0c45081e4e281071352081c27b8db50bd616a44ac83a50e9a2b1c5618a81155227744488ab50bae196c50793b5103a1c3435781330f821c943fe875d192a0ff44a0474d820e1d34441c46d151d1d3610385eb09ee16a44ac838f138a041c9e484770e9a12d424387ad0f82220c27e8dcd00c204cc5074883a65a25a23a6c65b020e220c4ea8a99152e283c2ee84fd0266360a103c207020e297a103c107061e107c4e292d90e9a2b1c5618aa9156a196c103474d883e4b644e2874d08cb2abc20f92d908ca245c54b474d957a2a9c548865b096a1d3438b49a9820e0c3c37c8d2925b225345638a93153e2aa455a8395094e2b0c20387b30f5a1ccc88987c11ea1253652f894d08ca2a649978a96929b1194548493f898e44fa48bc4030cb633842328a98820f03cc0834897802e24fa2e4c1052539041e08384690b91041e94c8107129a17249e986f91a522c8437c8d29061e28344d48133162e48f432e89c5103a444c59285f7112e4ebc6074897861e225c32e881d222613f448b86630db128364e2865d0df234a491e87070f6219cc34a8b1909462c5c23b93729353271491e8b190cba1c5c3a8870d105e26a4592494da532041c2e486f91a5216d4492c469266517ee0a784f1061e2492083d299020e1bc469485c90bf61b8a39ad343056a28ba371c2df07391a3e02481988bf7163c2da85af247a17ec32e87350c471a8c38687fd08d2188c2368a1a8c470ad430d846d0bea2f3a2fdc46908da2f42083c0f3020e172494c86230bf614a433986e30d1e2cfc29486730d1e19744e2923d0e2e1d446dd8b2492070e546e2468f938a1a3c43ac46916311a3e32e923d0e2e1d44187890319c204cc2018917162d17ee31189c50b9221d42fd8a0d247a2d5c32e881d0e4a1a3c59245fb8cba271491e881d0e4a1c34417830f143a2ce433585fb0a4e1b6c2e78319048e0c1c099894c943b338427e840326ce2c7a506c469182926a667084fd1b9a100c9b38c0690eb188c08385c9061e17ac5d0814910ea0e9c2a68d170ca20ce41814875974204cc2eb8071138a25641c78875135211b45f549a9938a36d45d081330bae01c44ac838f10ea0e9459389a911764ed24d4c9c50cba207439287170ea20c3c5068d45167121d632e870d0e2e1ff44178751135221d44b484b5162921d66248ba9147221d45f149a989fa37349b38b2c92b336d427b85eb27b641542a6494d8cba1c5c3a8870d105e240c59c84ff26cd240e6708dcd08062c5a311c9c5020e172494c89030dc648f45ad865d0e2e1d443398529165e188c0998b3b122f197438387b10d5e1da4187847709fa245c35d86c70d2a128c24489a91ac9245e8b8854f05924c82371d2990ce6470c294830f0bd613dc6948db5141e153c2a685a902920e949dc8b8d03e21b8c2c24903938a1974481923d0e1a20bc5d28b5a920717ac6da8ba1026625340388917120525365138e92922f0e9c2a6905512b20182481c9c50e1a1c5c3fe882f0ea2245c4818dcd256d240e62f8baf17ce28f443ac5991415188e5978dcd1675041e94c81070c4616bc2da858f0b921a8c32e923d0e1a1ff4234846d1722282c50d468f880634fa083c1070d1d1bf619c83048d1f188c2eb84f7253216d42f585a91b6a0c3c2e4858f0b5e188c3478133129a194416882170aa60e949da86a30cba1c343fe8a1d1206282c43a468f9b6a4a6469486830bd60c3c44b88070aa60e9441c868f0ca61bf2347c4f7061e1a3c9c44a1d8b9236d494c84f70b6a17ac2d486230b5e163c1878133129a194416882170aa60e949da899989fe01824a6c5d70d4619744cc87170ea22534506846d144128366e6846d14392536351865d0e1a1ff44a68a0b08da2e4a505c2b50c3611b47dd494d8d46207439287170ea21c343fe8dcd141a17dc4a649998d46197438687fd1332282c51c85f70572186a4ccc6a30e1a1ff44cc8c49175217d44a649998d462074392870d0ffa35142fb894d1745188e07992990b6a188c91e85af0b9219744e2870d176d1b8600b868f80521b82311c1070b924a642d78d290d1e188c2f585b50cba0c3c4e28db5133204cc44b88070aa60e3c5db87af0e1a4bbc2f18407096a287a5dbc82f256e2e9659d939f16a528ee014802d0905266632e8999144f4cb49778dcd09fa1d4441a85e323de29424ccc9c50e2e1d4495b8dcd1331188e30382c1174a28d46268c47056a17e485d45c9a53217249e992990b92188c8c584a3168a1a8c59489f301f24d32427c0f9109d249632984812712005c37046238de234a4863865d0b1e16d42d789251636188c351870d0ffa186c23385f517dd17265a4830f2532) (q (ReplayFast.packedGroup 6 0x1be48db8cf10be2194c195d12f25760c149c4832b096b007c5cf80b0858b0b1437c84b50cbe02a418789d512122d44533865d1452316c2f28a78945302a416289d5121212d45a88a670cda271432f86f91452197427f92da945317548968a2893ab0b140548b9d17461be432f89d5171a17962ea912d0bc92e364ea8659061e2cec53cc6a10e1a20bc36e8319103a1f043768a79026601cc8c249d58cb21a842ec870d105e0c3c5c689d49747053c1878cf10ca60c1418c82c50cbe1be427891b70baa2e7435086590e1a20bc36e4b9d973a12d40548909138a2b0432c8707167e1ec409f8b32973b12d40548b9d12124f1433686a10cb22b04386882f0db22e862fb8a6a973f10444964b9d896a29ba5ccc13303292b262d2914c943f44bc1614909858a33c43298481061e053c9c4801f002e0c141959165020a242449649e78bee169436c920b1bf10efe10689e6858b17ec05482c5077e287425a8b37143e2c745cc865d265e2b225ccc30f26a62d3250fcc25190e2b3423c84fb0cba44aa410c39918190efe05482c5143a12d42fd89c5077e287c410462789fa0c0c8b2831902661f2431384da943f0c3c50f8b99171a27e25ccca1f0cb20c3c15a8b8d0e1a207441787c1164229ac1089121048e29e637693870db9287e5928b5b0cb220743e08dba904302a425a85fb058a28744e28b3f0cb229e21dfca1d061e19644e28a1f09fe0efc5c68820943f2e745d98a1f17890b160548ac105892e3632c870d103a20bc3e0872509fa14942fb86df259a1b62552c2b90b4a186a550c3fd056a1964357875d04ea01dc38587271a820e3c21c46e1823a3fa2162c6e1015217ec25a89c5058a04cc5508aa5015213fc25a89c50cda1bb43a888350e2e1b6432e85f715912a9605484ff096a271462d8ab70bee19b432e87dc9543317437687510e2e197456646e1858a04cc2fd86e10cb212d44e28a9f096a19644e28a798e1a20bc4eac4ff0cda1b642fb8b3a928f01dc1c783fd08710efe38983be8dc30b1409984b50bf619644e2881d0f821bb459f43bfa6022eba162c0a9158202a416284b50bf61b8427b8a6727762e6407782c9077d0b160548aa5058a17ec37084f727762e6407782c9096a0efe4e2914e858b0c3c9dd8b9f096a17ec3708659077e0b4c18793bb1542251c5c680a3015e0b143058a79174211b44ea4ba1a78a17dc15a90cc94f311b453c43bf89ee1b849dd8b9901de0b2425a85fb138a453c1df4b9f863246121dfc4af077d2e66187819517324eaa1dfc659278a2a2c0e583be95430c3c9dd84f715421bac5ccc1b723092e5e2fb92a70b9d1b8627b86e08b9f14942e74b958a4a2e462fb85ce971b271438992ae943708441398a1b1bf12b3e3568db727112b062eb939a954b17649cd4a978d46454250dc75d0fc520e618c8838942b0ad443744b5a7a612d2441c6a50d4628f23c2d2371bf11cd615a8d7d0e1a0c643fe8a1522290d1e3c28346896b12d43788671098e35ba25ac883096a1bc432f912d13521cd454b814f271d1cd6251865d0baa17ec9a28af50cba1c5c357875b0ef2286c39a4883910629aa54fd1290dd929f63768751020d220e552814f0de2197c05484b5225a175435189a9094629f432d813305be0e742c788830dda1d4408389ce94fb29f40e58a9e957b13dc557830f25764e241828017003e00a41988c28955f10442734aa5896a2a5e27b830f27761b841698a97278e2a8627b86eb2756078c0828185014a00641d4856108712a7e5558aa70cb24c3254bc4f70dc22a4e3298cf08dc30c3c370938894f732543e385cc945708447ff4a2585ae163c7034943873225a2203c4030736101c8c487b302661ccc9ad9164896b4f4c25a4883956e4cd44ed44b5928612d444186a30bf630ca4d4c6712705220e25a894301521bc418786ad143a197c2f886cd09e226a225ac9430de202a418786ad096913161cd84c48bf717ec67844b58cb6287432f85f10d9a13c425a8baf147a304444144b58cb61a8c23484b4928702a44a18b2f162e1a9450e8403144a19749be4a259556196450fc479272d282632c8d0292871a9450e865b1286462c2518a09144a287c513c7170e961efa50fca1f1591289650e918b141211dc32d9396943f0e6c4b44a1d94521792504c4a30cb61a9450e86a5268e29ea4a1c6f10ce2163c84f82df0bfa128c234865b0d4a250c504865b0d4a28760e5930c94132e5c5048d0314f5286e0e584fb0a1d2836356938922ca00a45064a0f8712057a506c02d090607fa505c6592621281e979853e935330bc5178b9f0cb2220a2e4c017005217224acc0f91bd11bae0ca857f032d123607c848c81e71ab437540a981e602a2103c5b52315041e351936a8153081c0838d290de202a23c2c70f0f09041e1038107247a4a649e589a91552196c9e989dd0de22a0415a895893534f4c4d484691535275e2348a9c9353196c9e5923d08d229ec44189d692b31c343c08341063247424a6c0e70229250e51588831731250633a869a922f17cc18c9114912b0ae450348919bda12841a9c11b0a1d081e08383531586081c083889106a6041c2348aa086a70d4c0838a62896b28944418b9486a7081c08384b506a636d405485eb074e16d42a6852d0a5622521a9c4b5020e0c3c5548ac70cb60d4a25ac207020e) (ReplayFast.packedGroup 6 0x137c1fe92b5076a0e4239ac6a50cb2084438587270e6a14ea41cc0f3058a2cf416280a9167627c432c8d030b1e462c26185a3161103ce41c86a510ba4dd4079485d8ce219d456a89e50c4e2b42079c8390d4a02a432c84f501e628d45588ad513ca11e454481070e961d44386896909121e041c780ef056a0d14099888919290d161878305068a0652079c2c50152251c18792bb0d5a197c5068ac10266121432a852101e6278c4ec885d08ee24744f085910bea3e545188a7a81e70c3c054865f128e0b14506848501e60c64356865515821a9444189de94630e3c444c3fd0721220e00f802100be222429988831b0a25a24efc30f15824aec32c891d1afa2a1c3138a84923b02a4379869922ea180c6664891912207048ba48918cb20e0c448438d87020e341c848919786189c5df48838986494241cc2c50152251c18784f515762ae44ef93cb154e197c3388475141a121441c89db0de6196453f82b51b8a1b441cc81c10a3e130c5484839865a03ca3e3c6710cea4e746328a3f18c2189e2c885f510711216356864509060e041c583918de613d421c817922e90b1605486f3061e4aec27a814f2712054c4968c23003e24748be8aaf016102fe28184848153189c05f80a907220b1463784a918711dae3e391168c4f02fc054839118da1a8c52085dd058a31bc9ca8abe872302a405f8b4d015202fc31384ad07221dac2ee89f48ed7195c7468b50817f02fc3b548158cb232dc3b482d7042227e205fc0bf0c4e205425b8b2e902b189c05f839113f222445ad477d84224c946a040bf8efa02fc31385d9110612b440a4a2b8d461964515477d8722189c2ec86a30cb212b45308e8d157902fe54980be8dbb1a8c9b2452fa72214ea26dc52f1d29121623c871726161d4418c91a509b502fe51886dd017e291410885e70c4e0e449c98c7a817f1b7451883910c4e12142ec80be890b17643518659187e292438391810efa1212518c6dd15861b744ee8a31153e199456b4a9f8dba0e445634a318dba0b1456244a1a4b2128236ec627095a1b72448c65914611b7654f86dd0c4e02a43528ac12729205635293949017203440588150f5e1ee43ad8890971b091c3f685ce95af14942ec8ad6953f189c2568a6b0bb2189c32c8e8d153d28c62f38e8c8dbb189c54f86dd167612b42ec86591d191b763138a9f061e053c18284ad06321b7464d8830817f199429280be910719a45188883095a4c5a518c4ad14612a7e313839116b6195c4fe85a71a0629ba52aca9f14a92b5e2d39362957b195c2ec870b0e4e1abc3b48a6f090a27f254fc92b15ad189e16280a9169e0b145a38627058a27ea313c3910c4e0b241628a350cb222e45158abc8c4f0b141c88a9f16b20b1451a8b5d0cb222e4187881d0f822e34123862716792e3632c881d0e4a2e5255ec2c514d92a7e5ac830f029e45941238659218a0ff44964a4b8bee169441c4a358bce17645294391872202a45258a41146a30e463685dd0d46195c6624a4b946a0e440548b2b153e292c351865715792a7e51a80a907222cac25b8a9e957b2b046624a9f969a1a8c2ee939514cd28d61c880a9058a2d3a242c6590bce084499b848522ad28c62f3865914c624ae10891569073179c32c870d103a4c443fe87250c36098c2e746ed852a362a1c8c3910dda0c3c6f8814f107228c490d865912562d12518c2c5168d20e659486ed872220e43768a31096e0c3c6f8814f026619a46508bad0bce176451e4a31861e37c40a781330cd212dc6508a628ddb0e441878df1029e04cc16280a915824e7432c87170ea21bb459e483987220c3c6f8814f0cb228d45c6830f1be2053c72882c5153d0e461c8876b858a1dac518883895534d843834a31968a1a8c2ec8659198924ae2ec8cc4907319641628c79148e2b142d28d028ed730ec61e8a31155228d45ce439181522b045cf83910cb224ac25b88390ed6455c1088a7991064b923b5c391173e24ac41c84b70cb20b1405493cb1a5e1daa41cc4b70cb20c3c0a784f114f24bac65b80ef0ef206540e08839068529e625b8a8114d524ae1c88abd094a0b141878659273a1c5c3a58b3d08ee1224077939d14f24e6427d813309ee24ac6b24abd858a2d641628a6d0cb21a8c383877d157a08444fd4abd858a0e446c08abd16452e7e0548ac107222e7c25b8ba313d619642d08d0315fd2e8e5438a818cd21a8c5404b9f858a2c0251ac5e70bb228d21c8c2c516620e445c64b9d842214942d0866922452e3672884ad15f319649724abd95262af21c8c2c5166219645308391157a0b2425685a125ca395c351821114692af60a78abc953f04cc0a78a9f18692a0632c8ca694fb4da488b4a7996b227ec53e8b3c945346e40584a2587360e645e545e5944a462a162c5e5058a02a45a049d58cb23ffa2f2c2c50bca2d1248bc7e30fb61de43fe8341122e186a2f2c2c50bca27ca2fdcbfd05ad179616285e50bf64f4c5a48b3504161764336850313cd24263d78dec8bf70b142f285fb12122d242fb8b350cb226942018b1a92130b142fd85e509ee24224a3c30f00524eda484caf913e60ad459a8b490bee299410891410eaf14942ec882f0fb61d5c3f68d4104ea251c2e645fb858a27cc16285fb0e6b163c37145fb8bb21a8c32c8d030e6a2a022f2c4f1029e197c054830f0bf6))) (q (ReplayFast.packedGroup 6 0x472474b438185aa0e023bec04d02091d8e18e8aec8eaf13d497d40e181be038432a473585be1812368c0f90fa517ee2d786730b111316262908304763a5a28ec4f70a39179627884e28b930b2c572458b808223ca29ec48109c914962c587fc8a43178465844c58472090c741440785723782079c47f082d02fe07980bf015213d425186fb230d05e625584c4817f02fc25980f2817f2b0407981790a42128c29e8b590a4a22e432c830f167a101c16480bf16b914f6187814f0a7a2a4c37e453d8152074428b452181e612ac29084b1160d148643080a882f303cc2518179015113162588be0894301044334485a16a185c87942c581460ce20bcc6f3020f13d428a40f381520d14079810702f20b245608815058a278a0bcc17901e50b1632c85e70589041e0838ac101e6196453c81790cb20b164958a6a82f31a8c57c4107861e03cc0a782c5060a0c648b2824702f201dc5608659020e2a0424286a10f7a28544f144858cb22952195c6a32785041e2d08659020e451c5e241078b421e7c5458a1b143103ce07981070592194c19544078cb22cf423c9127071b19b45ae432b99e229b4598939d065603e416c432b946a19643b1427380c639ea083c0a90dee21c4139832b01520c3c27a86ad25f617543238485165e2a4c4e2810716750cae054830f09ea1ab497d85d50c8e194c67893d3090a2cbc19587350719041e23b8106871b2ebc51e8be704220ad41cc85a3122e14fa195d3cb08ea041a139c0a9061e13d435692fb0baa0b4c164827303b21b44262813305fa053c982832b071a083429285fa871b298c23b885d0a422a62195ca61145627ba139c0a9061e13d435692fb0baa191c164827315260cac242838d080e084435182c913a9121637b84c31add0cae5318861065627c2203c969073227b21c6c94314b90cae584839901f21df2139c0a9061e13d435692fb0baa191c1648a9304e627bc5938a610dee0cac2c786950986168c583432b842214943518659166637e43ec866d08f218da139c9ef0a4a0cac1398a608657130c5308af5160e084415a85a3122e37e2139c2110bc905e64a380a909ea0c3c9c48199002e0412083cdc507322c42079c0f3020e28740bc88b9061e0cac242827308f222e432c84a1080e0e32250c0bf18551216187814f271202a427a85c8865722e432c830f189e0cac05f8c348657312c627866d061e053c18291650632091c5cb410781e60cac08380a9068b1bec43842718cda128436c4107917228d432c830f020e2f0c64780bf18ca4e845298a35015213d4187814f060a459418c8247090a07440cb8077139609c2083c107146a0c3c1a287570bee19b429e4757946a02a427a830f176228fc15a866d0bee2aec10887570db60c6418182471a32173a1a2c107061e053c18291650632091c49683fd19321ccc419866d1a41041e627847514ae2f1c45c8a350cb202a427a82b50f8e31a4083870d0e961d443c0848901de0d1409984df1542084456c47c7815213d4187814f22ca091c24281d1125a065c1fe807722963262313c3c50f4d0e4633987c6865702a427a8ac106560e440ec84c50c4e2cbc39ac9431621189e054832b0722076427a84c50c4d1b4605481d9061e13d437546279582189c18786d10cc61cd2368c4d10cbe0c3c50681330a41189e3528ac10c4e11dc42e93471531189e5f185a326fe2aca1c8c32b15820e4418786590152189c43086d112863002368c6590d4a02fa313c6a5017e31321c8cac106560e4423b86a501520c3c42e88390cc619cc39a84f513fa19643138bff1782131415a81c10da120e61c884d10cbe02a427a830f141a04cc430852108ee217441c8a2090c31bdc27a92b4907311dc42e86f7256a20e242ec3990b463e5241cc4770d4a19645c981070ea2137c550821115311f1e37b84c30a6716cc34a43918d4a0c3c1c886630ce614cc39ac5f70a7b140c25a86d9026620bc5c691648a6728e43138c4887231344054865f09ea0c3c5068133072214862fb84b58cda140c23c8d710db10e46352865914722ea408384790ea2137c1058aa086572b041c8832b0969131637b84c30a3d12d64e284b518664d1c55c432b861e053c195439187222cec1c889c5096b27c45258b3e890b0c3c95d80a9029e4e248be84b48723251c05484f5061e053c37e81d10dd50cc626189a881e70cc4079817908f21a9450e830f071a2cc42038b22871b312c9b78c26866303cc50e82c502f24e7461a8273898a304a0bcc30f015213d435685f125f503ce16280a90de60c3c07981790ce21f1c23c827303b20cb4172836884e719c44fd8659058a19c49ce8a35103a1f043e380a9042209cc09984df07fa0cc432c870b0e4e37146a08c4a84e70b14338939d146a19d405486f3061e0c1418c889082f34dd407988390d4a0e3451a8179268e28da0bcc6a5146a196440e87c10e1610343938479058a02a43798947042209cc09984df07fa0e4436084f522ea05e421e43918d5a121432a85210a7a0cc61c7839084e70b1405486f3061e0c149c4916522fa2834198801f048e0cfc360827300ee1a6422d8fb6871b0b140548947061e1ab432f8a0d090a2b0432a85210e6a2184356830f0152197c56092bb128e0b1450684850caa11e41c6891d0a66005c09986a50de6196427a881d0f82) (q (ReplayFast.packedGroup 6 0x89c4608805117613fc2528061126122ee40291f91182017c02d880b89fe4824800811d1ea9201644f88c1095e1db449a895c8edb23045d9806084472f0c4a482230eda0184469476d8eda088c46947c380be016c873849b1fe51db65df88c08447088c45486631182463c40b87790cf2088c05580a100ba072c0f1834905c6399c11b902a8bcb463c40b8779249d0c160a7830f0609172e7fa91f71d59088e5e28227044512fe3b682f48447172c25f88c1178a235c33c865700be017433b85e5120e088c2f985870b1e16c449385df228d1796331918f08ea202a2e5c663178a230443c8675044e463c406876d0dea19145e585cb0f8613c42f284e507fa04cc5d2869f06320bd44748ca911d51f0e2e58663231e20343d78bc71086384c45a45cb8cc6463c406865717a20c6445d86a50f861db433188a308f2443c16588e5100a172c4664bd18dea1a7c33a8ba497971bd433a832d179512fe43c88c1178a12fc5e84b9da3c2138a25fc4bf0cc6463c40687af17c22f9c4218bc717392f86331918f101a1db437a8be117cf13ec45d4be18cea19142788cf109ca04cc5d2869f0632228c17ac2cb05e92f465d988c0973b12fc5ce4935a4e620343d787bf12692f2e5d2869e978f191416588a319e2210c95c88b4893f11d424f4bc59786234a5dbc8c1176e2524498801d0022041426480f91f792f0e4608061177f19c45d94bb789fe25725d9c4ff11ad12de25b9380975b047408d8e6e8c6f1a9c165863697533a0c2b18ea68bf714a402f805d0bf52e9605686088f13148c2ef882f106220cc3ed87890e1e4b4a4a4c227126212944a44b9589e64ad257fc6f517291476048851c8b9f17642e74aeb8bde4a9205cc0b91aa90536278814c957317b455c49cb8d5a272a087c055021d262e1898d34887708cc913443988761b1c21c4959a596495a1b0c2bd016104061b08521167604045ac8669165e19fc53545218de60e56276851a82030d843798671174a128c2618b11165e11d40808aff0a3645d49ba84ed09e614844c58aeb16762c843d687b701ee04e43e08745192a10940b9417591260b2c4ac41018de60d8428d8ba5165e11d42618b1109460d8427684f509e6148459d898b16424f443db80f703860e543a2816f02ea2ea426a8f6b208a01348b98100975310948254ba586c2145a5d1c78124bd23468b9877c8ff303ec92b4783809a0ec2290c4f3090e0e5459043618de6148428a8b2f08ea128c3fc8aff06c2436418c81c111a223343c18ccd237e262a3c1c78316b21bcc2908515165e196c2618b110ff22bfc1b090d9036e1a6419983190d52029422d81dd125a0c3c9c792fb0baa35f423389f90bde2c823c1c36121b21fe418c8aff03820d0c3c1880f22211fe61b087f921b12e7e8cf8b53a306495a1b0c67116b22e7c57f867516a6198c31c852103821bcc35485970cfa203440b87610ef24a244fc83610d9a0c54667898b15d629ac937925686c317542f685ef169a2c841b0839b165d2e7e3fc867116b212cc0ec898b0cea2d4c33186390c8a1484379869f0b2e2e7c2ea8c9709c64e3c6584b9fa36e2bac53582cb173b03d470745218de613d4597898b01ee148486c91d10cc619d45ac84a91bda2d4c2cb919a8a4314843fcc35117391486597865b09e62c84276938f03822bfc29083190ff11486276938f165e13cc59086f321b24744331867516b212a45a985970a412e760ec898b03820cb45758b9d0c8a19c45cf8b58882310442714b9f89662cbc07b8b9f1bda2cec3db84ed09ca1d1499e4b9d83b2262c1968aeb0d4e233446881db172e074c0e086f325ea180c22d8b9d16ee145427384a316762cbc5cfc47701ee12248c6919e973b2d4c2798511165e2c842fe85e116b212f4334859719612e5e19780b0972b0c2c9d64b938bae17846134b8d9f4e3aac08e8ff295f3097c14844e980e201d427440a79a3610da00dc30f014e0ce400d40018172000256bc5550a9e14ac1d84ad5824e046c7264ad1a3b20032515d077145641f2561c337036e06ec0cb4abd8836003255cc52d0426153a100c20104bd2abe0d991909543066c0cb80dd24ed2a7e84582331d452a6605781ed00192a4e017814b277d09be124826e95233d9c73392011c712a2e91c826694630b2c5184a878dae41a2540c24711c929e6038807322c9295635f819a947f429478b905c941b01d45064a3d947a429c794826920c928f651e826304d63c7a51ecf0f04ca417a51ac31d13d128c618e82f494571b5c83d453d84ce48e4006414d829a14f2510c6cd2516065a179c24905e528760dd9190943700a46454a15a356065c0cd80711396037491d804d001a28361bf802e93c7277c7b68e3f02423d4a4efc9d51caa049c7e549d582360474735479f8f3e27924e5c02d00521aac8c891cd015e2716380800c828f197494740ed828e06540da80ec928f43444a1d0ef0dae43ca3b1c763160124ae18e8adc923b082496046658cca39dc8e4905291e70b2c6dc489184121bba444cba7063a2dca441c0e70ca9217605183368f3f29d41248ad48ccb21743cf4251854a0942111c66504451ef627f87bc90e3424c83782331d55219e18e919325020bda42ec23d04623a0a41cceaf217208dc84b481581223d2a3e9c65d19691f1e18e82f28f7b140c616479fa106) (ReplayFast.packedGroup 6 0x3b8c1f98ed9192e345a6bec3c104760dc477183f31db135ee05e8e14904735147688d551d9206f476b82a3033a06e47658069036a3b3406280571c2a0f6422391ff23f635ec41185631afa3b92411c3c1046608ec1b88ecf1daa3b8c4118ed89afb35547648d451da206f405785570aba183477193050b7535ee770848f1dbd35c676681211c29355624d8ee083ff07fc12f4d45a3ae07c470a80bd1dca3b3c1208d711dc51f5e8eb8ed0817b02f4228cedf1aea04b40da8ecc817b35540908ec9017a114476840bd815e112c6bd8ee302423b2476a86931afa3b6c05e819d00a606f476b82a703723b2c03491ff23f61f5c26583cf07e635141e04d7d87e2132a3ebc5570ac61f5c76d4d7b84763b446bd84511d9135ee0908d559d9a3b5489d8d549ae302bc2b986089adf09dc1614451a3ae00a408a4401819a1002205c44506e6102a128c45104a1220e07288829acf184c7714d5d824235726b2c06b053e47fa6aec1131d91355630b8ed29a8b0dc476c4d418c323b4a69ac23d1d9d34be3b782f48ad315bc2b44d2d87de39b261bc315010e066a2bac5751a6e30da573c3d107b23ada51acafb063a2b9a4fecafd063a2ba24f5c9eb146a27f268dd03d1cce04947e447638ec62d725d3c125025604b47a249d993b209a41318eec93b33ba41328fd292c72e9c4cd80fb151125864ec896301f225824ecc0f501ee276268cce9f1d49345e21484211db9340e22e8d02864f19841934d039ace1604016815e99fb13246ee4cef809e0eda676c65f19cb0b9c68549a788ba057a11ac23520e6425c1198eae846b269c11d82351ced269e82982411d0525d64d380f912e920e626288388e3b1c748f28e6e99c303e407b8978994308d411d8e7e98cf47546338e43046e3e3a074c0e902ad319e65082391c69303e6078ce518ce33846078ce518ce39d2672cc0f047e090411a8e8099c308e47384cc5839635742874cb78626040a65ac3d9254123fe1da802d11fd32c602692a298470c7461146dd8bb61b72654c0fb229d329e27a8452918b0b2c4624ca18476090c7c04c9b84d209947ba49a58cb2269264cc5ef2261322e8eb85849903178c6be4c6f823a3e7a1eec58f07ba36ca634ce031eb5059e781900702ce3d82633c23b048609048284c658bd616a2630c1671e09315e62b8c611c36098c7104c6184ca09a473a4c5f98b221f262dc64721f93166039807118b10c1e0398071061a0c1a62cc30b060d315e70f8e7304d63a4262ac5eb19d9313668d843c85ab00b401582d4988f17ac2a645a785224b0c19f452f8b4e14ba514c3151451114e354845282ab0c340aa825727b905560178155277d0b3e065809481e30b3c07882d8987f33441ec8dfe959708348aa4abf9596082c4f249dd957e082c4ee4825809e20941da4c3d841a0824520453f841a14fa61dc63305ad14fe2ef853f0fc61da4842915494530d84514479381160a4a3c6c7930f192a5e2ec8a96987326ac07c8976985b149c2fa85971af530a60d98116984f06cc98d4c25884234fa611c6a72265306e19683668613095c184452f841a14ba60ac6a50e0d304e2f6854e98230f8c8604c0f981e3fbc73e4c0f981e08dc1199066981f416411e9088859b0b3416c4c018d8e1b240cb4bff805a009400f8017061e4f72501c6c70d960a3a4e8ca03041a27425fec9c506fe00325f7c6ad269245925f3c5eb0aa92f860b481631de9204e34b86068e271a8c2eb8be10e661734409861f0e252f86419870b0c3a1b6a5cbc6f5172e1a5a0b2ced11eba05947b14bc78b562f1a5e8c20904162b2a5e5cbcb14ce08244fa4bcb841a082c4e74bc78b4a166c6404bc5a40604b40908ff297872f0c09681211fd12f0e5e28e4c86c72f0c0968362978b048c74e4bc39cf6048c7244bbf83ee2e1a5dbc313032d2ece0ff825c974b0f647dc4ad582ba0baa4ccc2a30ef519e633c8ad51c6d257603580691ded0e06016802b07011c86390871e929314a42d7854e926b07e48eb493188b20e140af4837a51a0ae441b492799b21832483c4ed09c914be48386250a5d241e717867c91ff013c10f48eb8d764a52474c72f0f6d231e2fc8d2d118e1f6c466c3190ffa42fa463d28d241623ea107c20f0ddd23060278a0c914720bc67240e380b64efc071802e913f158c2ad90ea901706cc0ab48058bde0b02382c37300861c120fdc1fb04551f0e0af802d04551db61ab834d0d9919e609381211e9912fe25f878086c704847eb42239882495a103c3190d2d0186113822300c24dd443c88a302ea22d2030c8c123d2018405080ab03c6017c00e80110cf2018405080ab03c60d8c113820700b63f24723823b05ce1a4c7e64679893639a408e81051ed10d8e02f805d00b63f1424d902c840f0d8c103887886c7088c1b1937511450d8e46084af0156028402d801d0022078c08289e2840f230425787c3044602ac050805f00b6081c1b181e313be19e447f81cb1f96126c82346798cd238321b1c05b0dea1a5c46983510cd2277c7064207859601048c588af040e16cc46388c9041a1e72030c2270446230405580a100b612bc030920724124004090904d03c60d8c1a8869680c301842644227844e1db433c84c88edb23043b6889b1332227a3b6c76d176d089e8fc88c100be016c4028227101522ee08e8fbc844f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x376a5c8d04317223afa5b1c46d08d22d8a7add22526093bce1d38c46942b285416c862f0c6a4b82634c6950c861542296c52d03e2153a4eecc3d13b9058e0b18c68958f26bc28189bc82d3184c30c90ca82cf01c4941416382ce05a40b18ef2956b4f145638ab49eab13b4241475d8eba09ba7a9c5a51f5d3d461318f0a8f1b10a401f83d106e20a343c683a09dfb019c0368efc8e2717dc3894303861a0c0a041c445084a11c493c80829e8b123c7f84f298d561954777c48108fe00ba6dbceef1b6e10a47784f1fa162124c7f34f1b8de61452616c66718593c5e023821c9e0b1a843538b8e98df31bc7514c218cba03ec93f4c0788b6105a3f3c0690fcd03a60dd82fd01d12f3e5e78c0707323082563c503158d3c0e2818c70884f109c21085cc9bf737ec33d4ef7865a3bd61858302877f082c1df489fa1f2227c84b4c9b895612cc5984c8d993602f2644cc8919193bb603580671e353ba632386510b0938161068e190b2a3812772c5df1dc13b8e2f0881c868704cc1a14ee18b4a37a268dc6cb0d92346a76fc5b1207112fe3c0820723290d0e25f83429dbb06dc6c24e2d974e04a4670c1231c592ace0378288935b33844d680f5156529de2ef8de882df03ec0b74991932229624caca77132a03ec5ba4edb8192077276cd1cb114d30e661c80f701ea2ac276bcf6f1c62090c7b24ed59ede2eb47e64b5385961e16106878482df2d4c0b7499181ea03e44c84ed385460a7c8404de7a37a138a16dcde705b528d651a8b50996b19b49ac4b9187ae32d22eec5d7172109be2ee826e9b6313b428a49d58d5a275205fc535017d00060d480008e5308dc6d8440b8842102a1e1c4f3078510462768410804f01bc3944013804e004a5cac6f717293b4637986029af705dc6bd495d80ce2572767c1b923753b3635486410c92181c765c58908ba182a655c6a519552a4e1878a9297d70c4457c47858bb21e124f3c5d913cd292e3508a4a942b196c98c49d58d6e2852128c05704a1006e08f89d48027004c00d4179896605e25f2cbeb09fe2f92764c219043a07cc501446f819211ba75ec04b232d2b9e0dd833e94ab29541ea8ae694ab29541ef83e91d65295652a90fa8b3f13cc2f583a7086d121e29184870b224bcc2cf4eb59d2a02a274fc2b919893a562f7912c9d2314d42db4e8f8dea1a5a746d17724e539fe3399037236a40e2739c617069139c61fd880307f1398e2d990bc9caf17e43c491ee9ca34bf42b04e2f8df613d428f4d7789e6114a33ecd770cf92e660778b9899e7196c6794e218bde333a70fc5e30e0d386e3309104991f013c47f416f81f605ba644c5f70bf23222646cc8d0bea323a21fc4ef0bd6104c1d2843e9c2b01f488e82749c27196432d8bda9c1f12bc25584b117b13836035923293b301341da407780ee27647754e07819a078a1c4c2d50711380e16582da91f74d5c47d4df9841a4d5c4434df1a0563f740908e828ed7100c3b585cc99b7196c66d4d6d8cae35b26f4c20d0a75306e37a830b183514ee32e870b0d5e1c9c3b48c3b0a75289e32e8a269bc303e45194ddd8bee459a243c4a5090d373635093468c0719d430186989b7f0e9c5f34dbb884a3ad26dbceef1ff533ae02692fd076901de03b89d91fa209ac7f14b7d817600cc5be8cea9b6701dc1328a3e9b5f0e248ad4aad805200b492d8c55076925d64ba80f701ea2ab26c5c6750d2d361619986969ad744dc1fa444f889e35aa6c1c04b008e06626c0c249102935f606e81589af703740d98158878718e432083c29aeb35d46bd8e65046640a26bdc23d0462398a6bad01f1cc208dc80e4d718052005410d4d678cba44ca650cca1214641fc1198ec699433284747824120b5167e1cd859e92b3070c07a89589abb435485582ef203514be2ef852e9a6b17bc14482930d960c3467d843c9a37110421e837f0ac1240e2f0890299e703dc66d4c939926268c07a8aa6992703dc07c897098a713fc6294b8d971a324c7a7812b1c9d324e092811f1c712f1637d831319e5295657383e31d75271e5e28d1a84db09b420782d6902b175c9e6473b8bda154a243c4750736121a38dc5ef015110c62f78814881311240d8877a8453040c548414188624e8a002c4490176109426a81410e761cdc114871b0812001404048238d7a29523ebc0c5138d11462188dbe817b208c76480bd1c2a1f5c76980cd08a11f5e70a823d046e1f5c76781f11da11f5e70a82370fad02f605e8c93017a34d470a40bd817a3b4a1e1c5ef22c102f61638e15078602f476a835f1aba3b326a2c935236a0a426a0c5350b710a3622383d1051934b61be8d2c9a6b46d469a43c387863b82649cd451da120266a38c930dea46ca1e1c8231d920f0c24d8eda8787208c764802b1a8211747708ee509223b7c1e183c907e2359a1e1cd411dc2208c76484911dbe117477283c31daa184c4048ee29a8300ac8ad88231c2a35d41f88ee31a82208c764801d004602f405880cd1ae135562b0841709de13926a2c2371c29208e05e92228fab15c4498445182423b3205ece151a8a3b446aa88231db602f477285711daa11441f887d49aab08ec77148239a8a3b4402b819d088e355476481bd037206d476b8ecb1dc23b3415180690a1a03148ff877b23f61e9470a83d908e2208c2478edf1af63b946be85570aba) (ReplayFast.packedGroup 6 0x2f7e27686cc97b73c0c6284bd3a3f63592545c00b15152f36687882e97930a2c78b828e978717a470a4b9d89da3c6a5cbc6ef1a6e4a12451c4ff1bda1ebc451482b8d4220aa16dc47501f60b6c244413d827a2f225c3c4f30a3d2dde2818be496cf0c545b2c09109ee065a573c1d91c5d24ae578892b1629210e25688429027204c34d47d98fb21c942e744db8cea136c32a495985722562557c69f036e0cca556c0a5015e07721b1c363155a40940928fc2955b0d8c7304a978c2e3ac254ac6f506aa1a5a549c5231bf12a36546842508423caa546d0db08523cb200ec01d084210a47134a779d62185c74b405b80b60662254c31509510bb6176828a94e30b546d7416788ea33ca008c01102cd28f60088f289453004475e4a0d80222b9a4d2c011155924560088de289b7004426d48c180222302489c0111b5124460088a2882ab00440aa490d8022335a469c011172d232600893dc86c300441b048c780222a4a45ac011141922be00893b4915300449df48838022315243cc01122691f8e008916a867f004419f471d802236b233ec0111921199e0088ccc81630044058402f802200ba028c0510cf912860e4924e873f47f4449405180a2384c58680ab0bbe1c5c3a58ffd01564d1c4b740518942197c33386f100a23ad438e85df1c2602ac1cf85a508d21f8a38ec65f0cce1bc475a8bed08d22f32028c4a10cce197c27a86f10e3a1a441878e130d521d5c2ea8b0501561c5c3a5839b00a11c7633386a9061e1d5c2ea871c908713ec746483d97a611a45f946919c4202fa079c90701e6139a333c6670d222c1a3f8cb7709cd1f8e5128a9717e11d769e784168e3b02ac9a38a948dff17bc8b143418682091c15491388dc317bc983469182ea297233ecbdb151e19e62ef80ab1dc1162e2c590568ccf02ac5b385df1dc229c22fdc0ab14ed12862508b12895317bc04882908943384c25080ab09524b92250cbf71ea602ac2eb8bf909424f0a2c5c75d0fc513362f989a4894312a45fc413d88d22f6209dc13b027a1c221cfcee115190ade2dc839c821b177c3e940ab8d4629ac3518bdf0c5e213a030c30f1a09017e9ba864509da2e7202ec011122a33c412b8eee80b72abc0cd4041836605dc0ee402185fe474a00fc883022500766dd8e2280230e7c0088021003a04140208061003e016c4f182b703b220f405540418082043446488ae803f018400f8011021a085c10e85fb00820e7c8d5805d128247e441e805f122223242da82b718cd017e08691ab003e004410e8217128220f48fc839f00be017499488c90b6a3ed47c5855d1f7d118e2c888c6873f12ac45a42bf86e20e7a15bc02100b62e341af89e2855b11d466d4259a1ce424c2b190f2844f176c6f9421ba0f63b0411990a0834f08c465941239cce1434756410d821a0182055c05d0156048c71a82311c6d048e119823d1f01043609188430042076417291f90219048e17288d302c2016c00e801101fe21e45c684a3265622d2055c05d1ee238cc11b8f7481433e047c38e3680a312ac9294021844e199c93d802100a102663708f9a80a3014404c8e7b0cfa478c74e4099813208dc8f1821a813348c4028c12300424814028821b046e08f4907405182460084902805d00b601447268097899a392a028c1230156008404b9205014207740c2817702c222a402f805d00a209647408e871cba387490782b7055a01a40d380990e2a111c3bd42598246481402f82bf0462096215fc1230042481445482b91ce9025e02d9213057e481404b823124510afe095812504663d1a12ec12b024a3d3204bc05b2441008600f8021002208743338097044d048e0108667044e016c00f812304ba38b461d4123a3c6017402d8d75178604b4091869106c509765c380978b6a0b9a010c06123c622a402f805b0042025c15c8e4d04b3124c74d40978042495445440218042089c8d5801d003e025c12c811d0b16086c7cd86ff170e2504173425980ba016c9324097804222a415c8125025a04ac113805b003e086c7a68fc7170e3dac17340219152028402d82bf09420ac45e180211cca3f1c09290348043025c45484a10562028415f80ab003e077401087a1030a086c12c8c568437017410d812520ca08cc843421b80ba016c7e980ad84663f6a04bc8a909420ac405082bf0082016c008801f043624341058e751fa604948324021815602840ee84a1057e016c008801f08c6008418787f104ba01de62b8a3d024a01da010c463044e128405082bf235602b402d80210022007c17385fb0eae17ac04b841704b218244898b6518ad199e00f80110cce017405082bf1ec1199e02e80a1058e089c454805b0572199c1738f6b0e3a47e433c4f6ba35602ac05081e3105b25040ee466780ba0284163882d181d165e2cb86669ed3134420a4c3b80b62e9c723811f1c6119f602e823d04623a22333c6670cf91f6e3ed87611876221a33ec5d70bea19f27b3c315012217bc1494f61842e303a4a0c3150bda1d5a44dc6f31281089e113805f00b6007400888b5020a3d8444d80f91ecb3d3c7b1cfa309363ea27b0c05b002200740828b8d09464d7c43c4227844e4ca246bc6730bf9089e11387df1193130c030422791ae089c2d980ad0c1a028416388c90bf2491485d4227a6521e441ce82268d1f01343474ddb8cb2)) (q (ReplayFast.packedGroup 6 0xdb219dc3fd06753f7e33685030fb914e62ef8538979b2f3465a4bdd958a12e45584821922a20825e7c535179e0e6c5ee4dad8cb236b25ffc25717fd2ff6812907920f614345fe44e9941629aa208c4f309d210440584ab380e62aca046c4f7011a4ac27edc091062a13dc6988fd1032d36b6383938d1b593f6622e869e9fa303743be4d6d8efa11025cccb810861242e32092c48bb300b496442f5a4ae2e6417a45a1903e2a820cad2ab12160652297c5a10a5e17643518d6c8a5f14bc5354fcd82022d6a7e5c39b09153f26350870697bb0e5c5ee439f81f20e7a48ac53512293f1e379851a99231bec648413b80d204ea231c5df08c5324e0b08c929f8b066c06e8a1c9f874cc497a4c1b85ca306a48ac39b072e24527e0c31305ca0d9a16ac2d523813efe1898c529d1b0c5474640838176020a5b8c6a70d462dc231bc4750c6d3ede7bf8f9d047a390a2a7c6610a9e19243664fb587560e8c4634fb187e6145233dc0fb22f64ba433d4d6d8cd235b2762c5b1274924ae49583bd13f90a961528ec49f5f1b2c1494f9f895e468254fca9f20d115ee35485690af60f741fb805089c313842184f9585664192743ce2b248e3a1a26dc6a909b53e0615c8f808fb31f6482b4b6d83ee2db27c3cb7f094a2dca63ac59b18e9203e40791b09a73011c69c4c178bc2305a7c0c2b3142d2e162d28b848ed7149c09c876a9cfb409c7ec81211cf93de619781568a73168c29c4e998bbe3a62311c5e30c45396e2eb8e5a9ee746347fe4f71880632aa7b6c45b0d313dae51b8c0b00fa26aa5c5c6a70d462e2a7abcd851dfb06dc34b4ed5a44a1a5a761cc8d1ee5388e2648e228acf148c2b34e819d0210da74cc5e3148136de2f185df14212e965d28e429aff12ac0b3401d9a2e007408e8db6975b35fc5d68e4298a71aac8ee4a3d803200b403a8a3d03d91f7635087dc9823314c6084e858bee313a570cb3315ea0c74570483da21620f25efc6ab17bd36b632c930e98bb4a4462e4c6f8bea36b2631ceaf208204847fb4c5398a613ec6314c1198a631da602c1ff05112f666378fec944b28945ec4bfd872e0e646024b918d6a1aac359800d17fa2e425f2ce8517c906860d083e907be3a620d0cc111d39067e0cf81a105d6088424e442d9f7e10b47614e179f76181c650416382c6385a72ad22b046640ba6bfced5024e04847ab43e79caa0f9c77e4d179a2e35fc7d84eb99c6608c471a4e559dfa0f7c1f48eb8876b00ac1da4d699ad2395245dc8bb20013bf677e83e107c63b0a7b0c45d25e92eb65d68e5882cb08ec8eb90a082c7058c11981649e573cac74148d78df2235a714ceb7085238a27a9d093024a3f727a6cf4d0ab615748764f4da11e156484c4f2da1c210a47984e8587d20f7c7424f2b87b2423a70ece1d16393ca68278ec30242400a77ed0ff07d63ada777d215247e39ec11b906481333bbc11b80989ddf3e2c08e8fde9dd30ebc3744be597ca3a225fac3d920d92f961f1909a91ff152c47f4b91888207b21edc3db046e426c1e9909c96ef2ddc5f284fb17e900d601a803301790f761ee8b909d17157c1e885be8dd33a2c374416982d2442430b90c89dbb126c8764ebd9b424cea079c4ed01e53ace2d790bc9d173a2c7bc4e9b89fe2692737c6a719b53716026914513b114e632d870b0e4e0e6429c86311b8939ae73792dd1cd53a3635584f11c3523067b391391a9610c40f98073009e0dfc46088c72605080e55c821304ae15dc101406f80e601bc14847938f2602c2740c93107e939fe2eb870c9ceb17ac7f58be6865712cc1958a6b0e222cba195c5ab0bae0caa733c54b1a9539966988dfda40a3d9a69bc23721592f8e6a588b50861274e106820b13a525be07b80f912dd24560288be281db045491180e501d905466fa89148047008c0a84c9189da34da31bc65d0c6d01767e0805c8d2313dc34849a58cd637f2012c025134930b62eb8c2c839b03140e648838a56220a074c64701d100860dd802080c313c403049d58d6a27525fdc05117f514ae2958c909cc301a477e4e5d8312040a0f3c6b70d66079c1484dd98d46376272bc6f70e691e262d28788821f02ec0874e2f8b5e39fa3b5c5db0ed537f62d28e569b670aa46d94b7d884a2df24d2c01713491f5e0d287d6800b06ac00241cd834a0732382c06d0e09038e9de80e2860f1a9c6fe4155860e0552464d3bd119138b686086172201388e3f590f081d3194c07489069c3b0e6458b442d823a400a044c0890859385637985211c273b7486c4df38dea379e19688129bc71aec35f828a922b3b4437989149a730a0469c4dbba44648940da83689aeb12b46ba4dad8bee320a6d4c61521ad318681f903b09363f22001c6530c8e000c7744bdb89fe2f6a0a8c30d00560054454815101612f8620b84ea93fb27f45ab416582ca2f8463090089aeb12f45944c538a06314a45fc477117d359649883f69a6f074c28d4cd789da335a5f9cbf30515335e3218cd681d303a486c4d0f8cea4dd21eec3dd07ae0f847594d058cc217ac6bb43b187020ec2679c103017933c6556851699af193c6f38d56999b0c5470d4c91874a311a62bc0470096066a62ac529206e0df46184c3b89ea1bec8bc4bf98bda4582528c5d70bc6294240dc34b10352fde498843897e74c9c1474bf1a2fe03825f6c0fb19b5) (q (ReplayFast.packedGroup 6 0x152c21b819f0bfe03420cfcd4f04b504660cf84d2805b198418a8091005a34c45b280dd02323a5464c8e8d1fe628740578b90823300b4698831516ca037408c9277095104660f286b1005a34c418a8b6501ba01c4048866102323a1c1d2843f0a3a470418092f11ac504660168d31062a2d9406e807102323d9c0f38db5121a1cec1d2802f04ae084a0f3c315005a2d940f286b10cc2053c27081fe83cb1ac40168d31062a2d9406e80710232198432286470c862bac0f281e711061cec34183a7074a00bc12b81f90b76136c2b4880906561d8c1708a9e842749f48c841e783ca00b4698831516ca037403880911d0e0e9421f851d03ce4bc48c841e7805a34c418a8b6501ba40d40f2c64315d600b4698831516ca0374254821317c501761958b58805b0174016802b00322f8a02ec0910bda3d2c0f38db509ee16a402e81d10cc20c54653811919b20ce4460405d83ae074418a85ed03ca053402e8e870b4d079e21883570a5613dc63281e70232034c0a6856086af04647338dfc83cf04647438dfc8233046473381e684031ab497891a283cf13dc0488f6703ce34c418a8b6501ba024427b85ed1ad9079e18a85ed0cc2280432586410c9219340f389cb18ae00a43be81988233080404884f7062a17b455c852b2012046400a8beb0aaa153c46383571fb5080603a8430823314ac18a9009023234c406e8b64823313dc33086ff0bda073c08c913914020d941af836117321904324845501a22b4430284590b06293208cc0910a56085455c84f70bda09dc330811904021db4463434384ae02fa17ac65d0d4e178477183830d5e48640e082f486830d0c07792570ebe1d8490c8781068223921a1c4f701220c54698819903820d0a1a9c5e306a5285632d8a1485eb1da417a44b9838a12e22f4c5e90cba1c1a6ecc65d0d463764319914e993f19b42fb8c9e9d8743dc76e8ff898af19842a986b30ca916868838c570b423fd410e45a18b420862745c84b0a5e30e26b4c54b075d2f6e5ed898c815b02b47774c8d954608245164bd189863c6a208c5ef09e61bcc31f86c50c72139434b81bb0822022c8ed8521019a0a3a55fc3cf23520f2401581151ad12aae32c8aaa955332347614a4d8b56322245ac6fb0d960d3428d488d9fe227922c6c1d501610e1662b821684a309445e88a4c84a3083455f411182220064355802b005a0e14128800a870b044429e86ab003200ac0168251a2d222d47454111805a475c35486ad005600b4088924304be48d40df808523460bac1778adc8223141c12986ab0c92190435486ad005600b40688fbb0b1a0eec1c285c7001a002c19a825f143a0d440888267010a485c12846578cae2aa44464cbb9976332281ec3130cc21aa437a8422a06f19cc92e44658bc6119281ac2571b6a2f8a0fec1fd24ad407e2fe86730b713f4e339901e8da3072c36844b989721f42618c5290b5e19cc8da8c309f9f336430444bf81f212e48ae84be84df0ac41374e918bae37626eac65d1ba93a26159826e912332046a1911e881f18cc443426f841209bc2078890858b0b141634a1185720acc5084273896209ca743c215042600ba73cca6504e22982729cebb0922394a72fcea3211608ec86a4e5981924c9a1e8c3d1150539362a1910695071c643c791fb06e20a341d085571d21274e4e98a8304122842725c6bf0d760b0493e833f052139262d78c129c8f389499d4cf9809e012457c4b978152471a481cea91d5a135472f45cf849209bc67c85ce906b0ae45cb46df8cba1a9c2eb85f70e26375440e882f24321b7c26a8a308eb711d4253890286a708241834271894a13fc23a8cb504e220bc41a87af0eb60d4c6f64e318bd64aca715c5c5235210da678c6fb18b90cee2eb833b0b993386102830694e329c48ad4c5d8cc240da5edc0fb1661189e32e927e8767278c31383b2974f15c46d049e3888a10841ff41f7947607da118cbdb18b902b605689e3174e08c474384931c952e9e73c84931c91278e715823d046e3f3a21dc1b7260904a6095843b024a3d2200dc9e3174e338400d81291c8d33865d38ce11c6102b681a84931fa602b4726480b9016241a5fdc6ad0d520cd400683fd037e24ac2e34bd599e20f2a48ac05117f624545ea41b3833606cc0cc442d98ce10b472c811f0256393411c8e4a9cb3026474482391d3910b6216811f025639621dac015076940de2f59118a06b3a1c831401d803a2c1280bce5f07b2405a817c81121cd40b66d08698a05348347565027935a17e44ba48f38cba23ca80fc5af0c0938362518ae70fd50a760f5829d1c1940769028292a037182499d4f9f9f3e0da2804cab9005e085444150078d5613bc3704d118bae2fb23e8c7d11a2106ce0d98e068fa31f4445341698c0e05a2801c65f0d521bc464c438792620f241c384e29acb129c5f6459f9a7a167c1d38d649b97178c2cd85f91b953ffe2f18dcb9b9611927fdc65b0cba2a3a7fac9cb0dd53fce27b85eb1441108e27b8422988b3fcc11549c3938631145664ff3947607ea643c5f9190d311607d8c449557196c32e8aaa887b22d421e4ff1946e03ec4b54f9f822e0d9a505c20d1415327669587d11f3d1f2627f866d0d424c5464e87c893c308344f04c8d817a32341358f909fdf1a8498a401f803e45fc0894feba382106a7f1c6bb0d92) (ReplayFast.packedGroup 6 0x48141b2835d0012045c0ce81b525363f74769811d04f63e0c72e86cc801302cc815835d06ca09845bc8715211603246ca8d97039e0d840458ed3054e09ec84c86cd1316116c0bd8f83212a4244004900e8117422c05d80670ef606b40d4844480e700e41614071a11601c4039807518b2403c840843905de237a01dce831e22420c045878f1d06420c788803b011710a438c87ab01720984045403ba1063a0c214803f016640ac8fd87290486199401d8f8301ce423c9568f5307e2185c5d3909881cf0dc422383c1057e0e8433789090fca185c2b3403b816640ac6ca8d97025604748498fdd035e423c1f8803b032600ac0739159079106be1b883a10a6a441c0c940df8e5a04c2064c449212902ce74181c1024e3e0c9368df08073028c21f80b31f063a0c01c811d00763f72059c0a3014a19f47888e830066033401c86470ca6136c04f8d951b2e037c05980c903ea28a41b78839043a085c29a854b04c242342148b790e420e82064c0cd0cc902ce066804b0cc900ee0728192807300e484a846901460294286902b0cfa3c44066908300760984135808b84ca113c829403b81460294286902b0cfa3c44741803300a60334841844901660abc28080d88073425426d80391e2200ec81580cd1d06420c019808b21221474155808281173a0c06690830892136c059808b08e21e9c33292110f560984132844e8117029420f8429035d00ee74181c1007500e601c908f212a032c841808b0192069630b90988193425484880c92056069406590831d06029414d9081052a09542ab86088537032c94f86648117032c841844909b602cc0528d95011611c430c8617083e425c84c91bd180e325c2b78a3c835f4d74846408b8192016422480b30f521e948fd84e10196420c74180a51b2a0a6414d908b2132022c20b91bd06de28f43da86e5258d022e0659083052a4204045916d0cc900e684a81af1d0600e4848840121060334815803b8076049c7c1403b8146102a01cc449014614b43d487a70f1e0f1490880392106032c0668f112056109401d8430881710746f8403985360a541548e831072426426d858f1a5a423401c842106e6102c1d0823d0fb114b626d80b308e210942108f11211a032c841829b0a8906be84a81af1e22032c0648e83210614b430b86190802426484b90911a5a278c846452d9d06014c22480b30f4a13863f3854f1be1100630b861921321f5484b41afa12a112426d80b3014a019c2008fdd00aa06bc3bd87a508e210a484684911712424a200d095089202cc052809f09c240ac2008e832106014c29687e70a9f352480745458c32426469690968a5b136c05987a508e2185c3948429213234b4846451d9d0600cc029908300ce112426d80b3084a020c238826104ca1e9433290810fce10246c9900f05fe422a270c067212a112427087d700a63a0a270c4db016602943d28471085242345c49093025a3a0a26dc0a5079e136c84983df07aa4234408908e89b73cac05284cf17124232267c3e31d05125e2a58824889f45b48404431886237c2222d00f1a923f7221fd02b1d0637c40938431883a3e0a211c52d23ad0e9632c8d1e8727197c3788eb48707198421143798566082c2d2858a86eb1be42da863c86af181c87c433b8332091c97f42a58d26383c77742978876078a12dcecb0b0907e633984ca807b002c62e802d02d214ac55c803d0a5207e45eb84c70f3507e693581f90bee26b433a8c8a83f305a426381f90b5630e410ac6730d2907e676383e9221100f6016926b02d214ac4ba85f50b3600f41ee87391d8e0f8c881416992de267407a8a8e807b00b44ba926b0bea17b4330800b0d9a13bc62e852b108240240f3821515721514219803d03f2096c303934b02d1096e4ba926b04be280c1548813069e40142cb8c3883f300b40058c5d24d625d42fa81f90c0e1b943048671015e084e1728f9e83f325d40b4893f0d16383c2cd910882d31fac2678c390b56442201ed26b12ea17d442088af02d2198c01e82771dee23244d68319069e1b6c49f88310fd6203c61c403d9406091c01e8671183500f69358975102a1ccc41986630bea26b436d86d906320d9c1b5915f007a0f1c345879b16ed05a6457865501d6131c7078799204605a20f3c5ed1572002c0168661182640e45f386430426079c366822b08662be40fc8de70c0e409c650425799423f3c60741e79826190c18885ed2072193c005866103cd084e01681031826190c5f385ed20722ae4005866103f20c44366822b08662fac6f38e170b5a3dfc72182331f1d07e633085ed0016304c81c86430c9e079e0fd82df046906ae2538392833f0c7436f40d789e60cea063c5f500b900f661c8975185a49aa005c6490bda002c295854d074e1aac32486410d52115401e83fd22d215842e3845b07ae160c7dd80d0807b2a2c006400b8d6a17b40cf800b0a9609f4220400b8d5a067c8f6802d02ba1b4c35b86ab0c9a1924320864b083e17b41308c57074e0e9456a84d70a0e015c0638293092e002c01e8cfb0b8603440d582a4818f1ab48f6850700ae1aac20f814104f20c841338445018e0a5c30b80d11cda16fc2e18375089e06ac06b419f8c922bac35b86ab005a17b40cf82911aa20de40a0800a833f1ad42f6854b033e11020f2c32b1911067e01685ed0d6a)))) (q (q (ReplayFast.packedGroup 6 0x175c58842e3962a2c142f08dcd160d089e293822684cb18748a9424d97ea39da125d2712445091633985af18aa154210fc39d06ad07761d18fe480f7177c60b40798806176c09c8b9f1a5e495c0d187650ebe1d9c39987c124321d0c88b84dd195a05cc318847b08fa092c126807b00f2173422b870883a7198490e416f87c63eca041ca730b92020a0a9cdf90c563b920a8c84f0c5e4d1a079ce970d263a82074c063041a0ae412287db0e9d020e4278b2880bf0e7c5944035865600d40a883e1072a077497b85f30de6362c768805f1bea1aac0798907026606ec05883c10a42070433e8c3902a603a44058317238e00a400a8c5d043e020c5548a0513ca05bc51b40e980be0e540ee92f70de6362c01a890709da138c0a880e907c21aac17d82e318ba342c217857a82a705441ca86f3006a30e402f83e109da054c6728e2082a703cc37981dd1b16241c0dd805f0cea3612079c0f30de613b401a863f1c42077433a805f1c2903ce1e2815107c20e540ee86f31da2017c6fa84ed01e6054c05883c103a503ce2398151072a017c01a86f303ba362c18c8b9d09464bdc2f986ab062e31740418c3917164b9c13280f317da28da132ca751cde2ac2079cb8b04ca03cc1088bed188509965f68b7281e70b2c701875f24320bcc16d8c4a8107264c4cd8977139227044b582b50422173a01ac4011bea077476886f31b1603cc0dd80b10782017c0a8832b1a8e0f841ca8b9d0a12148433e8c3905c609442658fa51c723e4c7cb83cf006a0994041440183ba3b4437980f31b1619d40a8805f0376361417d832b1a8e335c07483e1072a2fbc61c8cec87c3040c0a8c15103b90e560ee8b9d0de6017c97b84c31bea3b441ca80b10782148433a866701d2197c3558daf05be197c355839d1fa615cc2b4805108fe1ba49b68664878b017c16f43c1819a14821cac6f308760e520eec5211bea1bcc27681dd078205dc48384e70c8a3db433343c1820607721d0c9e501f228da0eec1dd21b21914379869f09da325c27141dd80be13b40db81dd014a075c414931f0226406c02f84ed05c618246ab864509c624c41958c391ec907760db805f1bea0e84489845b066624b40ee43a1836e355c322890700be37d437980b1155a053c55741d398723e047cb405f9bea017c29081d303b602c202fc5210de6180c05783a100be13b40ec87f108b63db434f864510160d441aa8029077f08ac50d86648743017c37984ed0d560c4470d83a1068a0efc1e284e3078202bc22d81570a421a7c014801508de0d5412f910705110f061a283c1078b017c27684110dfd0f0627686f300be0e841df84e3082e00ac6488156877f19142408f790d2d0e8618886f309da241c2738fc308fe446c603437f8fbe0d4498243718dea477a1b5c2b918450d96356830f25f602a210ac5af04290d762798e2086930f34912836a8677264416e42bf81f62852157cc3509762fa2155c4a721cd09fe13f800b1c350a9e5439070854b34dc751429b9e9a227a14ac3bf149e0824566427b83b6074c137ced1016103b6936894d01d909ae2348b1684ab11a45924251987233ca10bc3e11c7507ee07b80f514c107d6537850314c505f63308bf881ff011406e817d01fd06d67be8f8d046639020d7c0fb137106a627b831501220cec25441a596ae17d45ad419d89e64bea0c9ceb1046e42ea0c3cba91d61045e2d2811682f71a84772412d8bda4a544a48e2f009e4b5a08bc5df05723b9448b862b110d04262ef820d1dc218bc3ce40e79a92253427240d587de46a2064c0d50a5e0b0450880c901ce0b9c8198e97024a04ac7f392ad1f2d039e0648a1105820b840968e968193284407382c1019216dc17090b88193284406a80e70d02205c3bc80c913a60d24160855705ce42e485a85bd07e60fc485790b11d2e1e34792812702423e5c3e68fe68193284410c82c10191039e2d580d585823e0410c825101930b8483040bb8a7613a205ccbb918f2291c5bf826f158902ce1958f8080e7303c33285b3054901c67ea8e7702424082020c1fb181d00ee1618fe280730b2c4b9400989662f72002c005016640ac00482f11f050026059902b1d0604740394005816640ac00280711fba3a0c08e8f830076040c0e79204800b01c40028f531d050016004908d007601c47ee80551e2202ec059902b007236546cb8e83023a3e0c026897d211602e40ee8e07008205840c381890a26403c366909501aa11240028593212242041bf827b1152471a05cc0b320560024846803b00e23f74741811d1f0625f402680b9178a042205cc03b016640ac1b280711fba365401c8e83023a3e0c4be908b00aa3c4405d8d9703be05840bb898b201e035484a84490b26420413d8b9680e302cc1e6902a807702cc8158e83007602cc815807100e70f347ee407180e20584004908d1d0604747c1883900e6420c69681a480e70fcc7418f11211e022c4ec85b906fe155c5be909080e300248468e832106185c30c9099212e34b4795807107e601cc7ee811d1f063714045c54b0cc901ce1f98cb102d23e0a038ce8321263d4c0958f8301b6125201dd0931ea604ac9568f828013133c7888429071e02cc815803b001225f40389204801302cc81580c91d06014c21480bb00ce36546cb897d211601cc1308b790e3e484439183ff0a12) (q (ReplayFast.packedGroup 6 0x1b8426e40018cbe1be421c800102051376104820d187a27441118a3289b712a41ba8e0e8873040c93b8a1b220e002c64c41778b8a10e2000c1a524da3f5c0b08e7b024240941a8835f030a05dc83b8eef20ca3c3c80689350002417a25cc31309ea03b40ec801a896708645e58f7a89530c4c37c85c10705129e29180f51bf1118e1af801a878b16d41e28694824b396400d409780360d7c04b405780ae266208fc11f024a08dc30b8e4483f707ec4c080f912d90f0e2a485b8824b3e1471a8f8b1f123e34092850b1e920ecc6a484d51eb9025e04b8eee870f1e6c8d483e68557091c77b41f58d42372a0d5c5d919de0fea0d2c1a509721be489f87df14de0aac53385b514ba07d48f788310efe06ac53041f5834a1f7c25c8a5d08da29941de88d703ea13b41c380e700c6394a155c1a5055629943ef8a6f09721be44d28db103e90aae0d287df14de12e42fc86f90bfa198c3c493ae844b441c93b41a5834a12e42fc84b30df244fc2c785fd11ae1f7c11285b507de136c15591ef10661c3c23289f5078608b4303861b000a08dc0c342ab89fe140c5a08b3709da3ec2112c4b30556089429a8cff09e60eba112c463097212cc46b91a905561f7c09b8ae702060892155c4dd0a6a1be446b84b32352069425c913f0fbe04dc1de82ab0951069637c913f0fbe142429a85b5026e129c25c86f90fbe44fc2da8535026e0ef446b81a48a131f7c5a884db8972118c54944b389721f7c25984db09c32d4429188870fc21d2c4498b3289b71be43ef84b30972235c89f85350b6a04dc1de81a5094f129c59941a5a1ce36840d290f28967197425c84630df217f432188d7227e1f7c27085350b6a04dc25983bd08da136c36483130aa61fa48d383c91f4513a6292846489c312e42fc86a10cba1be489f858f0a1213a418884e089d31be425c85090bf21974231913f0b1e17f428982dd0eca1c3c23284e913e9144e37c84b90cba17f45e584e9878613a2284c65d0972118c2ef84e906222f2c47d44e9897217e437c913f0b1e17f43318508878717e42ef85e1163a0f0c5958271168113867ff89f489b712e42fc86f9227e163c2fe86630a1217542f1923d121613cc4f944b38df217f423184b908da12cc27083bd0bf2197489f858f0cc6190c188873b040a13a426d85090bae2cba284c6a110561c34466450186220d9c13b8ef489d31ecc3db87310ed246b42b244e18d422d0459584a7055a1d6c2f18b1d078627d2259c3cf0965136e253919c8973235c26d8b4308da1be489f88d7097216d458744b98972118c37c913f0b1e235c3ef8b571696083435085df1b59137637c901f227d136e46b84db0bc2178c58f88d70df217f41e189f689b72b9c25c86f9227e235c3ef84db0b6a2cb45ab86a108ea26246b28b0e89b7235c3ef8b570d4212e423186f9227e163c26d820d1b59136e46b8b4a899f0e6c5038fca8973235c53444b391ae1be46a0913e88c712cc07c846303f62602254cb291d3612a45954463899e12e437c85fd0c8244fc32f831315ce136c59484a9165609ac2318c991795136e07c84b2899f12cc46b80f9165912ce0fd84b289731f7c53780f9166512ce46b87df12da29bc5348ae70bf239e2254c5b508da2c1a240c4a50df2197c24684a91c12326424044a993ea299c24ac5e302a112362348b1c8903040c4258fbc88fb17dc871446f89f626da12ec51102f904a63798efd1f8d047e08f92211d39047e12e8098812f0284094846f023e025a23dcfe9023a3a72050c0a125263ae2237c129244111ae2b8933a88c30acc44a444f8b6a0e72222c399091910fe07c8a1488631bbc041442f862a1b1c9bc44238a561762210c6730a65091626186f70b6a0b7c89f412d894a2f32012c5290b5e04b42a88245004a475a208c6a31cfd102e32e8d67060e1abc15482050eea2a0414544018bae48b21cbc84b072e0e644cf80f515350f8627a8ccc878b190c77943c18d76407441142018d5608021d1ce250845080e1688202872b039408a43858a5239221b2c6ad267109fe31d815d0d661adc35a86b113960e141408a2103761aac943821d04fe2a621abc66d11450c8e2898f5685f7178c66542f3809e23fa101c5310405081e07d8139040e34ba14cc4c30fbd087e19a81118d56044455e412d8b5e30c4295812d234d04de58a8b0d043e0bcc58282e3026e11a45854137826e25fc32e84f50dee16bc58785f90b1e02ac7ff89ed199a0d145fd41378bc2163c45888ad0cba02ac917870d0e0e2c4c3fe882f230216bc58785f9251a47bc30d846b08c20a640d882b9026e4af458387f906450bce2c78b0d0cba0bec17985af161e17e41b289ed06ae2bc415c8b110bae1ffc442436592fe02ac2f1820918422c1a1abcb0d0bd60c44005819d161609c458342f385f625fc2c78b1324ce20343b087af05e6081473a838f227a2c1a179c97f05e60b7217dc02d13da082427b85eb05f62bc441a8add06560d9458942fb805a27b410485e301560bec32b8b1285f71be417d42f381f62c1a10fc21f05c70cac589421f962a02ac17182f3043e0bec4bf80f506ae0c5c4f64357a00e002c1888b0918ba2c1c25c8b0a862f197470f8209259d0bee0168d2913da2b747448b10843f0bcc58a82df1fa62c3c2fc859b043d0bce05586f716160bcc5138b0685e7) (ReplayFast.packedGroup 6 0x8c45bb820d17f9005e00e86f9007a10847078215000232dc08185c1044a005c0c7857f008a34940148d3b23ae3bba00bc07b0df200f4210801d1c1e170433986950cbe15b40708105002e475a03dc1a50df200f410a8225084249b4000801d075e383c039835f1caa38a475b8e1d160900f600e80010df200f403d85b501ce047c59480f91616028497e87830159047e01e807b0b6a000449240e794ca11b452e407b81ce298453380e70002007401e858f00f6297c2438a6881cf00f42c7811f02ca05a42ef80e682d30074000803d0b1e09ac03d416596560074000803d0b1e01ec0ba816508d22da20b2c01d034a000401e858f00f6120427f868926ea2d4208fc001003a00f42c7807b091a000401e858f165a177c106847501f2133c58f40e7a63a4cfc3f0407b94ca2ca403d88930f661c9c0738c6b183208341cd818a81cf4c745a04099834a006c1af8098807b0694000801d007a08b407381ab02ca0fe41fd837d0576025a073ce0f075e0f9c58685a521fe289448a8e9b179d00f637c816901ce00f41fc40e782d2039c0bb811f181d05de1928e7081cf2ae42f686f90d2a19049838643182646bc0b480e702cb488c0578e7081cf0074284918b01ce040c0c484f11e5205dc0b28ec082ef166c60841698df21a54321800102d246bc08f85ed0a9a45cc3be811501cd05a60d280010df231a48b9925b0efa04541158096823f46bc50d811524ee039a085c05108d62952073c1a500360d7c21640ad842a0f2452a4077958e13fc237403d845a19cc2bc8694803b2b9c00e83cd0a2d00760fd803d003a1be410a86730d2a163c08180a1161a17ec52e401d807a000403b85c5079646a41e480a500320254081801d03f6028603184b11c7d01de081803d000201dc92d822b034a000400d809706be35a42164077807a01dc0d28103235e295400d835f160e12ac0b44077834a040c1168096807b145c01e8cff09ea0e4411681a506be040c050403d834a33fc27a810309da0e4400091af0a2e0d7c01e81fb18cd00f68d781030b6a17648838cef022a35ac1fa89a703f6047a000c1770df2069407384f30216006c1ad8001042a2e542f58c5d1c5602b2000c177034a000437c80e709e6042c00d81db06be068401e8097126a12e40da83910456273c00b809300ed06d65e5827314b905de08186f901ce13cc08581a1007a0c4c0ec8d3306c633c45e540e78002299425781b509de039c0bb84a9043a068400089cf03420864257824b034206941af91eb1dde24d403b421d834a0684000801b09660d7c23d82b3139d05de0d281b509de039c355800114ca12bc0d08103043a006c692835122be0dfc2f5860b043212cc0bb82f392c2082c425421d834a12bc1a5835b260a087427f89ad1bde25e20dac1a10002299425781b50952086427b831301da092c0d28a65095e0d7c1bf8ab52761092e5e58362843b3ef4800811b209906d60008a65095e06840da9225022a4c140148a1b156a475c10d41a18002401c0d0821d09ee06d49129305049506d60818a65095e006c1bf8ab5117606d2125c10314ca12bc55a81fb1f79087600081a114ca12bc803865f0dfe1b8455a8e08800300040d0c4f319fd042e1e68518807b13cc37c8219143608545ca85eb022a38ac01e80ad8b82127424985be807b069427986f919e20d6c28f40018df200f40568001078a0862000c6f9015a00f426d800102162f2c28481a082ef3dec51589ac821717ac2da8d14815b00f426d80011c1e02b40858177034307ec7bd4177841225847cd823d1c7d042e000803d034a0d7c125801a815b069450d811508c6469c37c8219042a0f248d78a1b022a10b4179821c807b000437c8311015a042c0bb86950ce646bc01e8349085900f680386f90d2a19cc32181a50846462c707831106be06849b6803d070e2ddc7de41a1988e441c08a801a82ef042c00084dd015a1ad418884db034a1be432f868902ee08542a58543235e06841af801b072b25341ca86548343383c37c834902d206d45f28237034108767078a5502d105de00084db015a17bc26e810b034a17649b686b5200e197c34481f7043a011c0bb9107022a383c18881b508c60a3c49a83db02d106d60fd8e3e82d305a404c8e3e8217137405686b5200e069432f810b0d1216d42d981f7043a357c0238bf707e9042e00084dd015a069437c86950c863bcc1fd910708660ea408a84631d9102b62f7900709b600040d286f9036a085468a86890b6a383c056822d034a3bbc1af821b18222ddc00d83bd00c6042c55f8eba815b069437c8ed5260a3af4116834f015906d628e81fb0ce619c4289820d045a08c40da451d834a1be434a851d260a4cec1a78e25014307ec050451d83f6144c10682311f7a06d470785b30459144e7bd8509895612bc59444dd89b60004370800b09ba126426b820d1095137688381150b861704248849c89b700040d286f90cbe0c4c27b8eb509b61374698900701220d7c02d91071ecd13760d284db0df2000427b865f1d6a0c4c07684dd0a12086407c8b29095e277c1af8f9513dd1426104820d1bc1137610c84dd1ef63d1c2488f7c80030694081865f0df210e40778eb509b6142426e8001095e017a284c6f90cbe32640488f671a960d7c4ea4001820613dc26d865f0df23ad407785c10002))) (q (ReplayFast.packedGroup 6 0x255c026807b1202011442c806d00d61a8c2eb80610e2e20743a18725194a33d44a5803512bd018632e889c809b24ec499804510b201a403380ad00d201b439e87c10131011646a807b012e0114054804d008a0194452804500c201ac43180690cda219c04640bd8ba6187c3574061809a011405e84ff00c102f643b88f100d201ac48e88a080cb019c035890510ee23c409e88a080c301a4033806b11f2253c572886d023e3422026c04500ca01a4035804d279e018498291c7202620a4489900b0a1a230a046c91d1101018698281bb06650136022806900da01ac02691c720210136022804d0de21aa432f81810306042a026c06d00ce01ac8e38f1c808b01b4033806b02e60114026808d1e3a3984030930526062872030c0bd02e60234730806700da01ac78e804d00c23ccc42e8a0c80c301b4046806702e6034c7a0804500c23cf2069c17300ce01b4046804d1cc202f40228ecf1de23cf424d84911e6e3cec5c48f350c1e034c11880dd8bda4a52069c06700da01ac78e85810ae23c4c79f85371e1a366c11c8f26817b01140268173011a3984036806700d63c740578376811b0134022808d015e4f3c22d8337017a034a046c04d008a05cc046895d021a44e493e80dc821b01ac033895d1d9e3bac790913709363bb206ed191005603749028d310829034e026933b066a019c0b9806b1e464cec790804500c23c62046c04d008a33ec99d808d066e02f60ae933b008a05cc03480671dfe3c040308ef8811b013402292f080c31b5c4a784fb12790136022817300c2013418a80bd09ee02bc0a48e51033101360b9804500c20c5405e84f700d2019c0268eff16ce06648b48efb255a126c773404d80c20e4c19c8bff029605cc03083150cbe3ad438d8d4b17c6023402683c0817b1c6c7a54061808a04349e8810d00c201140b9806700d605940b48f2103da05cc03380bd00d6034c783850d02db2ca407c8a6482d30bfc0c880d303d905960b98045021a44dc0338061017a1ab432f81ed08b6034c0d5819102d20c047f58673119608bc0b287bd01f22ad20b4c06700d63c8c79086d71e3104360b98067008a01b40358f1d1cc20bfc982810d01a63c2479e806900da01ac286891b127205b44a2410d82e6019c0368e6100d63c7417f81691e650186030810c82d3019c036860b1e823cf436b8176821b05cc73080450296052403680671cc235ec78481131de204847134061808a4bf420d404582e60c542788045029e065c069806505f213c418a814f032e01840a684e524ee194c149871d026901160229003005a2aac0b48045005a0624034806b12a223b40868a6a831301b40358cc082d301b4035895323e2256a022c3150cbe05a4378804482d313c40b9831500d2019c0c481b502d22b0c77c8469031505a60c48169036b01a4035891b129e2b9459485e10d42342432d881883670c54148828f24ee06ca0d5c75900d201b449e8923126e196c64a87c1103a176c4ad41a5921e22820d0c8d9121e22020bbc177129d05ce461809102e5062e491831d11b90626034806b11ea23642f087d3110105de234892282e711a4459416d8bc232aa0b4c46900d201b403588f51246247c67a8d4d0fea24643ba814f1a122372085c2f90d99025e0858096824b00d49e8410b82160c5409241659e2a3d0c2b18f3882bb4bc41bb410b8da6272c356825f0da608840358d231aa636f204bc6f700ce01ac04b86d3249a339c9259174812f01ec430809711021cac42f8757061e21fc0b2888a812f0494187810b01f2025c46d84bb02b9042e187810a82bb0574440885f10fe0596353865b02c7019c03582fb0bc644720aec06d00ce01ac07c8cdf012e238c43288d9006a23c417d87550e4a33d4476413d921e047e3b8840d05f5042e034806b10d62474470407b80f62354085831300da01ac09286ad0da6021419093030401042e03d88d50216000425188b7027e047c395883f10be4c1c07b84ed19be223a08fc10b0002128c37d811f062204f208fc06900ce047c41d413f82ba1b4a09ec65f05f22f7c034806701f2337c6f688510f6e1d14664411f9ee63322085c8b7021609844228313023e049617c8756823f01ac369924d0109042e7b980e780d2019c07b8172815b332444e4099992a24ca03dc8c300f622f404c88b68143131c000409990f601b40348c950f8a1ec409f40978ede243a03dc8d50df2197c45b82f91f7e230c422806900ce071407b816d00ef4d0439f404585f2314a01ecf971fce047474b402f8152076457f401d805e22bc184401b9cb62e4c01692e6802f342c68686cc800300f437c86730d2a01142b68579034a389400b8001003a108410a83af1c1e197c2e08a55161a0e5400d835f027a38b41cd8b0480e707c478b4045802e00f4000801d0df2108470782150ce6197c02291070432170408a831100e60a1c69c929f179207dc7df812480e71be401e8215008a441c08a8421002e000400e83af1c1e02647148e3f162e03e452f4045808a005c0d2801d0df200f42108e0f0ce60004039835f00f625346a4811524463b540c88163005602bc10d8be100ed01ee0d2801d007a01cc1af80170035011600b81a5008a045404b4045834a007401e807306be000437c8421042a0ebc70786730d2a197c00a82cf1a76042c7df821b156a) (q (ReplayFast.packedGroup 6 0x461af801083130c4c7e28bb6830738f41f58fb8830306dc19c41778cde18da071c80101c504de09b8a5c82e70c3c97d41178422045a0b8c6530df905ae2d786731cad05a62ca8a0a82cb453c31a8cda82c7178c4f440798bee30ca005c4f3001605f2022c04500f105760228408801f0114007415596c6020a0a5c2b30572286209fd26309b104f6350875a823f3f4c35d8948822f179c29d410d8d261ba2073c1ff1476097a06cc0d9166e03cc073410b9d761a4c75f40e7967e19c44d48e570b5e2cfc04b83cf01cd03ce07980d9166d03ce59f8001012e0f3c01280e79d7a2ce42d68063077a3afc3498ea681b3298c04b8b27041a12ec22240d3800226a205ec17515c5025e59f8097016b0cac59e40ad8b36119204cc32b1575025e5318b090de219c404b833d022e02b404c8c2e815b045c19e86f10ce212fc056833118a102b63788671067a02662da8734812f2c9c338817515ee4dd4571408f81e63a72046c0f922b901fe2f181c90e9901ee51f8db304d2418202bc6eb020500ce1ce90bd006608b4002823b0c0e184c758405581f20d5a019d0bd011a08b40198355107100ce01983110df242f41168367050208d2019c04506221be485e822d000a01ec757808d1b763fdc02a8001073a09847988033016a20e41aa90d518be0a8c0d6808f0f22025c0b081cf00fe244438a844300ad025e798915f21ea183414d90f907da115c79680d8811f023404781d9020607ec7d5408f8df224fa046c6f9062236ec631407b80f60af475783110df242f411690050c8e36ec7fb811d18c63eac1aa82351ade14045bd8d5d15d101ee85e822d107100be2188a64802300bc00880350dea19c431c86a900f61b342f5807680f700d433884ef00ef0cac96f402f802200d437a86750ce218e4323802f060a3efc2ea85b700ee14bc5a5859d1c4501de5aa8b4f14da3814576402f802200d4338802f168e2d3c536820d00ed00be01a86750a5e2d045a58a67130e12b42ce867b1655004637a867506d219c4331801103b200bc03d852f166e299c33f8b2a80f72d545a78a6d094e2632017c6f506ce00441b480cd0ce21aa416181d904ba326c08181fb1f4d0046008867106562cf427d8b46802319d433886f5045a00bc5a3836906ce004453689fb041201de5368b3101f201b662082dc805f1bd41b481c10cc600bc25b8843164d00be37a836903820d9c33a822d002201b42ce8a6513e608245328663165235d433d8dfb130a00bc041406d8ce219d45aa8b4310862ce201fc32b16a9004619586f50ce218e4354806d0bda00440e7898b0992488c5c640118ce219d437a8b5500da17b404685bb04c2033403b807b04ee353c2a5803f0022434c854901905de2bb201fc3cf0dea19c47ec90df1e5e43a45bc803f08522a0a046c0050cea190c2a6808f1fb20232047c803011b43d42ae90e880f719c433a864303a6304c2dd8e3109f101de3238c29026901b63388675178e16dc87a406b8d4e3b92034cb2908d2300a033c0ef0351019632d86ae80c321bc21291f4809b1b2421a8c011fa2066a022c32b008a01ec4554045809a018442f804500d2019c0e180f502d61d0c3c3924e80c30184104887a80c321ec32e82b500ce01ac136862f02c501160228844809b01a403680610e7a1f04032804d1179018602280611089019623c84de80c3039c45b404d80c201944508065009a011403d8035107e22045328ca503921d0c3c38cbf26090196030807700f624140468065129e329439f89370f624ae2032c06500c223c4186804d008a04fc04b4077806a230c046807b115622dc65280fb00ed023603d8045108e018442d803510a601343788671097e2132032c0450d4e019441f865d121e1dd435780450bae215a032c06500d2019c047803514ca0234594408f80c201a40338937011e1dcc3a18cc91141023e03081a480cb0184032804d00d201ac652873d2432243c17b8319260a2282032c04500f601a40338065108d023665d890e80cb220448787730e86332447b406180c20194036806b19ea1fd43ba808d00f60682046c06d00d633d43fa877500d23424452406580f60184022806900ce01ac42b88ed11fa34243b9874311ce29aa030c04d008a04fc186806100ca02340478945012f13b417c92fa811f0c340268045027e01b403585d719ea17dc3fa87ed0e8a1ff404788530dee13b470d8aa510a9023e0348067038605c2046c6a1011e175c234808d1091023e234891e811b01b40358ca50e821d1439980bc80cb0184186807b11fa23d403d80450bb6013409f806d00ce01ac67a84690fe623e43a386f709da10ac70d846710d21452030c6a100f601b4035806111fa175c67a873307722202030c04d09de011409f830d0bde4bec030864f08fe02344a284ff0cda0192046c06d00d633d439285d70d421c4c8f8881d0632196c0aa8aeb12510196036806b011e377467a4061809a13bc022813f061a17bc97d84e300ca0234030808f90ae25140e48ca50e7a1d0c88987871ce61b62046c06b0c3a189446785f71d2101962778045027e0c3402685ef25f601b403286d50e26215c4a281c923323292032c4ef09c60134022813f061a17bc97d806109fe2512030c41309de01b403585d719ea4aa4392831902aa17bc04786a108820eb4555881c809b) (ReplayFast.packedGroup 6 0x14e4c1932b164d002e000805300a2128c07986a100162c9c29c8b3680172c9c00b80c101e6014c028813d0002128c00586f9163213cc2f591b70179002e3508971154e14e46bf813d156e178c54e800b13b50306050805380020f3c261809703f62c9c0608053135d030600084a308ea12243d691130d4232d430882ac80a703dc59a404b85823e041708f2480630f7c0284017802e04840b481a7049600c40ef8cbc806319842ab865f00a6030412182371b5600146c685bd044a0b9c680812b024e36946ac83f307e20d446ce8d9f1b32369c223828d03622f4a00bc169002e198432f81d3043207cc94f826107ca00c4027804b042632e46c88ce91b8e341c0dc8b7908520f8c6e983d100a2372409583f11b9d084e0e981f307ca012c02780310cc20864130929f024205a432f8213048608dc6718d9d1a0236ac5bc84290b7a0f446cf812b0c2e15c41f88e0a8427074c94f81f307ca013c01886610432098409081690cbe32cc6518cc30372185c5bc842919a233541e88571198d074e0b481a783a6069c1098cae834f08f40d341d3802e32e410d8d78824305a400b86610cbe16dc5e3812119a105a600b86610cbe08742db8bc7045e33446e981d3002e198436286c103e205a210ec24b043a097410e825f0472092c330821904a215cc0e942518cc20864128425f849608742bc85810c2e384211cc24b043a08e412eccd10ae6185c66a42398496087411c8dff0ae6185c70042398496087412e8573187e01441fb823903a50976130824b0aae198412e825f1bee0a343ca921116f208f467b80731b11097e30b824a84bb08e4128c617047a3622125c01703be370210ec0170c3232e41f580510b1e184c6eb858107ee005c10e8239809e0c9a10ec2411af1086e1198d90842708dc6b942119d0a312a0e9c23d1b0d06e600b823b047232e20b4cbc9043104866e982371b55036e2ec915a80af0cac3b14017802e015c902835f02d1015e00b92050cbe0d7c10840178cbe0b940908cbd1ac21b0c36286b90d82074c09381b9002e036c02b421183b2383467e41df8cbe0b92090cd61024232f20e9c1d31a4d048636186c50d721b040938121002e107469341698d86198436286b90cbe1b04081816883a732f40908d60835317d4643417398de31fa0b4ce8b002d016e93b805a81ef03dc64e413789ea05ca055c4ff1d3d014602880ab026e3b9452e405185c6014433881d302d24a54717933b0b5e340c62a4169961e29740d48b1102d204da0d4c1df05c602ac7fd81a915e227b42f18c810e1a0c643fe91150be602b20d4c1df035107fe354843b105a0a5a0d4c2e300a226a437886710d52166c52e8af1160e12fc5858941035225fa0efca5d160e05d40da8adc82e71ab40b941d394ba074c57886c90d761acc3638679161a386c0e982e308c2077c32e85d5015644cc18c930483bf19e409b41d39622077c36381ff00a2074c52e8e8913d908062d28b5283ff077c09b85a516a629720efc2e303be2c549e98adc83bf1b3c09b85d50156297496a87270771076e1539074836f082431341b59a1e00e46f94183974a0f5c0c141ad8d262e9c93a41a981f23d6c19e86f10cbe00e40b081c3020606a42f681ad0a22333c19141ad9ede06ae3498a908353128c0e180f9011a1cb4098806300a1056e160906080db2cbc535926b168a0834036410194ca239404140c789ea3d6201cc1a9018e040401c8671065619d45aa864706561b3c44981750f661ccc7e68aed05562052080c67101af0cac5364039865600e406386710cea051c1958b4f06562d540ad8591006a0cac9ce86cf1f9a2cf458085f50c4606ac6ed83a513f62c8c1c7872501ad00e60638671007206b40808a6d0bae031c68286710de61aa44fd83e1061a2f6c6e88aec835b031c0808671018e19d45aa8147006a4e7401a8b3d03562c8a01cc67114da031c01a8671273a19d45aa81470c861b3c7e68b3d0bea06ac5918d0500722c04311858f0b323bcc58940398ce219d45aa8527207a0c2c4c6803915d906ae2fa82270e4a3b8a0d4c671034b0cac59840c78656031a008c01106e105f60088afe82b7148c2938c84818f19c45368671168e031c3388a22818f19c406386a316b1031e338867516aa051c0ad92e70e1a27ec06387fd0159056e0d2817d02b619c40168b59131a11d468841a58ce22cc20bec17d0ce22d3a0bec6710cea04245aa415b8ce21faa0acc6a9188900469ba81a503b20614195803517260cb40ed8c270616191c3cc8d7d02b200540158095083630e412881a90022056c1db8d171645056e354817d05ca056a0d4c32b273a3dac25582ac834b0614196830b0dea4dd40d28c27065a1bd41858185042506960088fc0830b19c49ba81848343068401e418d875e043608683dc830b4cec9828351073a363c1a681a5087619c432f86f50d5208b443e81a911a64f3c22e81ab0b6a0a647ad81df030a1b1c0c684f101ce0a3c0cc4185800a197c35486cd0be2061401e8fe1046e3a9c24d8e4e830b19c432f86a917e206145bd92fd09ce45245148c04835706949828351073a00041168d8f069a1aa433283c31a4a144426341a9a67606940528608834b1bd499d930506a20e747318fd30ae23ba4028407b947e01ec7a88f24834308dc54b4199843219920c5c6a90761))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3548319069e1e8c133921f17021e5a020cb731ba22ac201ac4c3000100962b6857701b1005e08683cf0dee146c27986c722ea000c00b83c917ae4a5401286930206368c4d6926b072e11f2012c6f70a361b1c94a84f322ea000c0818129135a49ac42583970b4617dc88140178056045437b91750f9606ac0fd81288007034c7ad933b0ce24364261805100061bdc0238017191e33ac1d784f30a3627fc0128e5705be384c5d381ad049a0bcc01e821b1421009637b804701a6130c00b83af09e6146c413867121b209ec1a882b6802f034c0238f5b0ce2436426186a90dee009400b9375068a22d40df8cf1030a25948b9851b00923d541ce834f0081005e01a8671004a005c02380031cae0b7c160808a804b034c2618024808f034c99d84c300a2011c3498ba70dd1011e069933b0ce2130c02886a91cae4dd4086845d0495008632e84068007034c26180211d7a3b4440880dd0006130c0108ebd1da2036a010c6710042436402388b5061a0c8a023c0210d52000c37b8511024200d433881f70986014470d80868043000c35486f7004213d418a81211541008600186a90dee00841438121008e0a14140827d09e62fcc05286710986014400186a9021a35a40d391b518b6406a010c0030d5200d433881f709860144010810d004a013a010c0030d5200d433881f7098601440108087821a013e1d7804f076a13cc2f7843c8043040c00184c300a204342a5818312ea16647ad8bac800700d40018021014a032c04384f30bde346c0e9408781a6130c0018021019a0af405280a3010e456c4aa92fd019e13d461b40cf80921b8a043c0d3098601440018021019a0af405186a90dee04341d7925b22e61df41c283e10456044c024818312ea095c2fa926a80931a4c11440218006008400082c68043000c33884c300a2008436386cb09e64cec024845d19b204349e9818b24b633e2024c6c70d9601bc33888d324fa02c2010c67121b21bdc4be851a800700d433886a90dee000c144826d00422f4478d933b00a2012422e80e70a3634d49ba81ff03190126001826d0ce20a2401090d90fc63f1a010c0d3000600d402484c300a2000c1448035001619c4043818503ae436499d8021024a0b7c1ce8ba72052405c26a8ea907b24392043c003019d012669a933a8007034c04384f30d8e000c2618051006a19c435486f7205a09140868049075e077c56b4003810e130c2798ed1070a0ebc001412982520fac10b412982de390a043c0d30ce2021c1098e570d26391c33240879566034c04386710dee04a4137851a83bf1a4c332400380a2043475e86a90ce2077c13880030d2615e433242718c1215c46818c0e84df061476d408789861aa437b83e1010e400c1d784c30ce21bdc094826f00a216e481683dc84db1b1c7d740678dde495c102806682b300d400540f58d4603d200bc01702b1062e00b818a84d3005c16a40e7802e039a12fc0170871097600b83888083005c0204251802e16820fbc01703ed092e00b8a70803f005c00f4245802e311211cc01716d908be00b8ca68007005c001421f802e206a10ec0171875086e00b8690842b005c6bb4213802e1bfa0f9c0171d69077e00b8dae83a7005c22941c3802e2efa0dfc017070106e600b8bb28363005c64c41a7802e2d7a0b4c0171441038600b80e08287005c507413d802e2b3a098c017199d049e00b83588243005c40f410b802e458a083c0170d99036600b8654816b13bc005409790420142026c017187607640264069a1d608ec753400b81b201a41a2800a80f31ba40284069816a000426383cf012e02d4005810701b20dd400084c300f22cd4138806880f3263c05a8001094601e43dd87af00d2224c4eb407989fe01e42fc8b3880f317cc33680b525c60eec24f8078820f02d4083810a81b3036457b410b94c6005c05a810b0df22cdc0058b35164e05d4571869110e9042e59b80d914fe03641e78097175613fc33680d9079e025c10689e7175d03665318b27092a042c59a80d90da22c9a085c9f10216048405a8107898602d437b81070015048600b80b50dee002c06c86cf067a2cdc0908c990d22050c19a81be824301442338b188217005c06c86cf067a02d4005810b09ea1bdc4f883e1005a17b41228ccf043d042e4f8800b005a21d459a40d9816a036459f80b50de219c459384bf166903a618e840a817b0824158865d11210266233805080a70e64028400b801602643888b268017002c04c866912e22a9c0e184bd0bc9002e0058053012e02643508401175d026659e8a630016048402980510132091459b409980a605ec04b405381d2026405e8c9301d20f3c005805317620abc61a81c3026103d62eb816480a7130402940bd81d225c44da84c1017a4bac4d140e981ea03a44d9800b027a0f3c09084b117aa0ef4873859900c6042a074c00b01ea265c09e812702421bdc10a89b10b4603a207ac103024e03d409e81210dee002c0318e3f09762bd40e18959249e2dbc3c084670ec2300c16e80f3041228ba09ec063024e02f40818e390b5a1a4c7214131811a1cb49c54127801629fc4b881c300c62a9c09388e91ff9049e5538c93097604c2090c9830016298c57b8b350cba12843c08411167503de251816481e7005c1ae40c1841a1f6a05ec0f501f2268a005c00b0169) (ReplayFast.packedGroup 6 0xbe03a84f5057613dc01784fb03ed00be2f086bd00721a5c18c814709ea0aec35286c700261b2c01784fb0496020c2058a64805f1a943578769103a486427d824b020200bc0d58263226501d627a832d0575012611082171d1205f200dc01300ba02f40a3801b0266053c11884790db9006e00986c700b2012400d80bf058202cc18780a9018e02f4067805d0d46175417086fd20c20b4c1688337050a21e468e8ec5215e1ccc612803e8037016400980a9017a033c0ec801b05ca300200dc05901520ce402e80ad0266053c00d808b096a050200dc6a3062d004e09f818900ea004c02e801b0d4a196c40e9113193d00260a08a6500123fba05fc0bf039d033e05181d10292450a05fc0bf017a01642f840bf8d5a087406740bd8d76016405f40ad80b204ea009c13f030601640d68075002600fc2fc80ad0ff6444c28191ee8027004c0238059035a04fc03a86a5028e08447ff40138d5a073c10e8af500b206b42f1813f00ea1a94009830f019207747f283ab115e02f40e94075829e01d2009c6ad002608740544075827a01d41ae413d80b20c3c0b8864f0ca2190c09e417186ba0aec00581cf02e20aec02c830f0ca60b3c8b2916f2712105c1a1917d0cce0a3c0cb84510aa505c6356821d061e0aec09f80af02e2002a0e7c0590151062e0e7858c827f0164187822f0151033e064805980ba035c02c828f0d463b9202cc36300360074016805d061e016406780d70bda0aac096c4030cba1a8c60a881d23021c942e691250c66091c16b820505d9016600e8345005a0d8c06b805d00360c3c11386470cc629e413b825b071e01641018479025a3ed40c584030632140c09f919280b3197402e803f03ca016212dc02d06c60d1413b85ed1fca19da113c25b06c6155c0f2834501ae197402e802d0036016611881890806089c02c937a84b70d141b1802d007e0d9c12d8276831711a40c5425b8b6214a48da825a825b07dc12281950bee04b21b3c03f068a00b42f68edf04ed0d8e18785ed045e00b403b408788d22ca200ec2bb029e0c3c1ae8087001601d4327838b0bda0074743868f0aa50d7e1ae83fd003617421aec14f05760b8a1acc42916f249e41ff42ab832a0aac122435784663dda1a7c03901ae05641a286fb03d609140da820702f90d36525818280fb04ec03e823086970a4416c4349828203ec090433b917e017219cc34503f50b9618981d909ea1bec1728bc5239e00ea19bc1d3041206b201dc36d020e032c141803a866701442df4331851e083406b41f9899607e4302432d8a0613ec0c5432b879e11c2028c3d700a10c9e1ea805086470f4c028432187b20142184c3e300a10c161f5805080c7018c028430188da014217cc3e900a10bde1de805085d7134424142e789a2106a005c4e500150b8e273800a85ab13ac005414f829e002a167c47f00150aee278800a856f13b400542b18d56002a157c5df154906061aa8180855b000c1c942ab8cb63f7a113c5270cd61a84113840308ee1fbc53d878b23890a9e2ee8d431a410a862f583a71a7a3a0214ec5a300a10a6681d8693208d0a5e5c188c518d90a4e1c3805084d319c435482690eb90a46165816e842b17bc10a404186560102108c32b04210a3e1958b4e80970cac025428d86560e32145c32b074102e619580b885130cac446428786562f6a142c32b191909fe195879e84fb0cac63a427b86562e1213cc32b1f0d09de195883c84e70cac742427186563c12137c32b187109b6195896284cf0cac4444257865622e2127c32b10e509361958b6084970cac5dc42458656302a118c32b164508861958a2c842f0cac55141ff86562e6a0fbc32b183907b6195892083d70cac4d041e9865625aa0efc32b1511075e1958a7483a70cac55841bf86562c020d6c32b146d06ae1958a4683530cac50b41a786562d1a0cac32b185506361958b8e83170cac63e418986562d720c1c32b189d05f61958b6a82e70cac502416f86562bb20aac32b16e5053619588ee82830cac56c413b865627ea094c32b13350496195899282430cac4e6411986562792088c32b12ed0436195898c81cf0cac4d540dd865624ba06dc32b1725034e07c8dd0817f0cac05f8d29169d0346172817c80370cac00d40cf86562d642fb8b5c81870cac52985f714ad02761958dcd16b9022e1958ba115b1021e0a6800a810b06a40b9405b85722c0a02cc4fd1651013e377833a809b0acc15c8a1280930c3c6c18806802f000402886c70d6607640268016808f16b40284037808e1acc189803705164a5c1278266806f011c189803706f6012201bc047068a024413c808506f6135c26980372492088424c811b093900de26985c303d21aac00586a90d5a0bac20c84d503da05045c0841b0b8e110c01b855f01a20dbc02c850d00860a8409d808280931ad435986ad15f2272c0cb404784a60c4c023800d00921ad4189835f050209fc0cb40498d56099c02481ed08b6185c06840498d6a1aac356809122724c0c02d4047808e1ad435586ad068a0984189835103120d3c8da8195023209f41338507010a487c06185c303d6027435586a90c163b34221858f053a1bb41188b531569011e10286a9005a011c024800d069e46d4133921f0c0e16c476640498d564c4c9d183f70b6a0b92023c6ad068a1c0c0aa81110d56)) (q (ReplayFast.packedGroup 6 0x4e00881ad051234aa008c0090022008481e828f00ba08040048011004240f400986a90dea06c40b9805d051e09ec5044011807e00bc008805901f2055201fc009005e00441a28149060e0cc401680f9165211a4122402f801200441a28059003705246e8804104e204b2008c009029200440e7801b015a095c19c804704120b74274876900ca0842008c16f02920d4c04d400fa512082432e86af0ed21bbc01740098022052402e86a30012074c6bf8110801300e402e805700120044351812903be09b432d81490d5e1da418b87f9035204fc12640098292004402480570012035c32d805d0d461abc3ba8769007e010c2fb800e80871fe40c6400f8cb61a8c357876901f60b7438587330e8a018418e831f029a32a415f80f1059a376431980430b9a0dcc382800f0e6e1d4c6ad8629199205143ee40618cb620ac3148ca8807f0174090812503d60c74518819f0e2604cc05a83fd05c5002602e86a3002204fc00485f7018604040a04009827e02cc02b865b029201740088411105e1ff4024861b0b1e011c0308009024207ac65a8d3d0b3e09f2004c0570cb6017409f84110ffa20bc0a480610166186c023858f0f020124004819503da32d492f924f063e071c01f4061827e0322004c01100ba1a8c0a4859f1b7e0814610800880af012402e86a30022060c57a80e7048a09cc02b813f035a0d3414781470c4601fc2c780470b3e2ca2024c05d00922bd4351818304e6015c09f81ad056a00440738147066e2f0a02bcaf50292055413382b904ca0daa024c05d029206242fb865b1f921ec48c080d708ea1a8c0a48d1d0e6603e424582d90c66109a01fc66d0db214140ae87a5065500be0d1870b081a189c88f827501fa0a7c05b808106521ddc38a4013817a004a008c02f05d2004c05e801101ae05240d2818905d2004c05e8011051a0174351830f015a19742fb803f056a08c40308cd31056091c0a79384807f01742fb86a3002602f418781ff1a3a334c4158733029e33741af402f81ae0a440b7803f00ae00bc02485750275012632e81a91b720172017c1bf007e015c0b780d7005e0d04118402f862a00bc17a403f81ae00840b786a70cba052440e86af24321da401f804900ce06a2024c16f06a6035a01fc0d70cba05240b786a70e16103402e803f02760924104910c807f0084016803e801329940a3814902220724004404581d60baa01cc1a5007203e407a805c8073008425187eb02f212ac3798b87038200e401084f30bbe0a84147403982b21a94379865d004200e46e8815501e60c5c0d6403982b21a9437980210d520ce41378af503621abc9a881ac804308c4234805d0042035c0d3834f00720d1419c81590022012407380dd008901260ac80110dea081c1a2810c807f035c02e8201051d0086024802100ba00fc147807d03a2056203ec0110402085a01fc6f30022036c35483e1007e085c09e8dd0807f1aa437983e10022017406d807d007e035c2f68ce11dbe026203ec1590806004435380db0bea34fc39988990e160444310876a8043004402480db14ca0c1c10280210b1e01f414785ed207209f203eca6500d60042010ca6501b6004418386a70496012402e8ee5040a07dc353828f0bda02640108edf03b9012600882e9009202e400880db011601f404dc28b1ba101f604581590de6017400882490cba1a9c06d88991baa1f4c47986af081a1ccc3c083190ed201f489285d103da07fc202831b05f64a24107844c8117077c0ac805d042e100c00882e904fe046437986a7028e47d4640831900f9012602e80110092299474481aa80fb17cc2fa808b0d350126008805d01b6056403e82490092085c1a2811102723dc2024c01104920ce40ac82e924ae07f43b283190e66360401f889b0be64494024407d8672056400881190442093c022834503d101de18982bb020d004603b816f002208c2025c6a300b90046068801101b6012c05681cf061e01740ac80d70d4619742f482090e2e460416b911f0ea218d41648a7c80970b0417080c90132026c03e804a8137430c04d8ec502fb08b4332401185520044059407781b6017403b817d03ca075c32e86a302b2100c77187251a7e00fc37981d70d523b9414780990bda3b7c1f08205024a30840aa41e588d2020a096c27902c901de0da80db00ba01dc351805902b2069c06b865d0e2e1d2c1438d2b034901de096807683bb17d401f412d80ba04b42f6828f0462074620184cd03a104b602e80db0462035c18681d10be604b20e8c6f300721a620c5c0b50425047673b8fd5023a3dda04fc30113b90226052809f0626062c04441979cd60c9c734405180a20c8475741718e460caa09fc1a5027e05262eb805c827f095c18680590cb62074392870d105e035c08680fb01d3453c074805c8203040418b413d848a03ec0f541018692060a074c633059218a4153818880fb01f408640cf841204ea063c2f91d4d02fe3bc9342811719d401f4075824a03ec0aa402f89ee036c27a82bb0d4a051c40e87c1005e01d419d808680eb13d415d86a5028e1abc3b48779103a4864363801309ee1b2c35e821702fa07fc183820500ea065401c808b08160c6413b869b0be63864010828f0b363b7c01f408b89ee085c363801302fa0a141834075860e0b2c36586c70f8e4a1407482630441) (q (ReplayFast.packedGroup 6 0x11c5958b711595007e0048017000e0c4c0c28671152a1be435483832006007c7318033845a066200fc009002e001c189818509ee3d6433881d5071e007c46940078012005c0ec8001098e002400386f9002e07640f9803304aa00cc00b81d9169100ce003801703b200cc01b85e11652054402340378012005c0ec86f903e62c6a019c009000e005c73186f903b207cc00084a309fe070428787cf222647bc2348b1e800f005c0ec8047000e11a42f08b2901a6020a003c0390066005c0ec81c10012011c37c80071652020c01b805d01a5001e58b80090d42011c00084a30df203e402587d102ca001c02c4033801200cc00b81d506261be403b92431f4100e6023803900d600e40228b74807300ec0044033808e00e403880330b1e005c0ec803f00fa1a9c0228b29022e11a451c8077181901f6023884f16e901c61658aee808b011c07c8152807f002401c803b80660c4c37c804516a100e6004803300e2005c000803b1cc608b403e8261010200141e683f307e200fc8839277007206040d0403997b200e47f0403f845a001400b80470cca0d5454f82a3007e0834835906d1faa047408782f11e1500fe00b81d9007d01f603e80168103002401d8e63045a00cc00b807100ee01f610c866506aa01d65e581da807700cc00b807103b2018c01d80770432027c73b407180120c4c37c80458b6a094c1c180630077002400b81d90382011c00084a300963022019c0090066005c0ec81c1008e197400084a300762ca47498fef166500ee0048033008e05d4004801703b20c4c023865d0002128c37c808315de058c3e440378012011c00084a302da3b6459440178012005c03a401f9ec201e200bc009003e01141898e63002e1be41b4836d064a0b0c0658bb703220aec97e889725563da43d0822b120600141198070803f002402283130df200dc00f803b176d007e004801f0df200040198687036a3b5436385b51522225c0c7822517d5007e00483130df200cc2da80010d0e00dc731836900fa2a440de801e80fb002415d800106261be401983f106d205849558c61001200d400083f30b6a0cf42e58d190a1a03140e6844916523c0c3a4839b02e101160048e6306261be41b4800100fa1ab40a782fd05fe020401986870b6a022421785d9008a08e2044c0090002020418986f906da00cc1f88369037637941b0807d036a053c3568e63002e00ec303819b08be4bf41734081801201f401a80a880fb00246a486f906260db403e844f01020af410c8bcb00e10206004800100fa0e741f986f906260da41b68de50376352409982c301624f3c040810b02fe2a42040c009002e1be4189836906320db402386c70506066c54680ef1a5e2b7a03ec0090df20c4c9208368802f002437c831306d20db418c804709ee01dc00b80351cc60dd40f9807d026635241618251011203bc44b8d2f0456020c00280710466048a03ec00906261be41b68077143d005e00480170141011e0238a5f001201f401a846914c901f60048001098e0ce403e810301021a4c034c06300d10206004807d02060004263833900ff018c71c407d801201d60008345098d011e00480010df201d418984f700ee01f426381d9002e1a4c00680ed070608640238bcb1cf9005e004831304a6005c0ce407d80ea01dc4e7800900ea0dd45338009006a1be403a81f314d60de452c407780121be401b81b080eb29ac530896d00121a8c00084a30bae059a037c219020638e41798e7680cb00240068001043e049c1b293071a4a0d6c03284c680d3011c7214065820601940fd80690106071476b406983f6317c0818c6700d201bc7db8243047e38ca037d1af0432286c0f888791fc901a663389351f3a38dc7cc8f9104820bbc7ba8f5f14364afc0ab406583f626044b6897b04462612006c6a90562003408185c30932140c4d6400d80121ad403286b70c82401407682b10df2127403484d30236126497e806f001a48ec20c406f85621adc35a86b30e020b9c057845903de05a2034c5c306a200341fe849b0b8d019603280090c8240141dd85c707fa00348f3853c80cf01448d4806080cb0ccc22a40619d4e014418290ea80bb0ac402cc5d500ed01562078ac8809703e404680de809300242c7859b00920e7402584af00aa2b4c0558a8480ab166c02c8af500aa2f0202cc4af0572072c9278cc50f0213fc0468c48809700242c780470b4a0e74373804b0946299c2d2805915ea01545de40598396493c3c0808d16550126004858f14ca166c2d28047165203e402486e70946012c02bc0f518d9012e00486730c0a1aec3738529252a0fb42c483a325a1012659480f90a1203d46394043801219cc2d78fd318aa23aa020c00504b247cc2488f44807f12345a040398dae3b0a010c6d7216d006e72784931d4d004e002805100d1004610285d70c4d002606b800902921974008803f00720104009807502e6010c00d9181004230540c54043807e004c00880750695004e00481b5027e012c02080390cba05240d58d13002501060d2805d0d4600440a481b701f6043201cc00900720c440208257001200e418883390cba0524386870b0d5e20bc399876901d20d2a01cc0390292010c04e818280871a8400483390292033c3134041842a008201fc011029209bc6e8402f862217bc03783610f25) (ReplayFast.packedGroup 6 0x38485a405b80b6163c05b801115a600ec02a8c830572177c6e18de880b702dc00880a918ee02142528c48802308b408592690cca20e400281930212016c74b80e100aa0fbc2ec90af0896057c008826108b242dc859850b07660d6426a812b1e4a405407f8f9680b702dc02d4109800a064c0c385632061004605b8219052a0042083c06b0141021e04380d5818e0a4a043c0a1010a021c2b880e105f22a5a043c0c5010b021c2428085014201ac07380c1821240bc0184087810a028403585710212439a042d0ef010a042c06a80e7020e021c02a8e70810f02dc6ef810f14ca021c6358c770182250c5d1410f89fe2b4c7728c82820f039c08340d582161212042c0b70c0e43cc08790e704b217e406a90f1022202dc87991af010a41bc1068a6e8223015417b410f81aa43c4116810d01ce1212086c3cb02be01542ec887081ab035408590f30ab2156c87387c30009042e05b860681ab02dc07390b50c2a181c87940c78062042406a80c721cd00c6085803105f23a92085d0dd06123aaa084c32706423aaa083c1071d560c2419090dd0fee439a083c03105f20c9c75287f71d4d01ee083807b017a42b2083c07b017a36a486a40e185f23a5a062c2f9064e3a9a004c58f020e0be41908008817717ac2dc40538176014c062404981c249da000c0010091016e000805a80130a640044107832e0022001c00300110136000804c8203000449540e38002038a07ec137001103ee004800102d503de2278008811f023c00440f5823e0022078c001036503be156800881d7000472540e980022842073c00119b1037e801800881bb000493e40dba06e002206bc0011cc9034e7e9800881a300046db40cf80024c22065cf5b001103260008aac818b000451a40c3800227f205ec00113d502ee0008ae08173000449340b78fbe002205ac001100902ce99d800881634c1400440ad80024812055c39d001102a634e800881431b9c004409f8986002204ec6f70011026e343800881171a1400440898ce60022043c001176902060008af280fb000457a407780020cd2038c001058d01be00081e280db00040f0406b8b660022034c00115f901960008a5a80bb000457d405980020b0202ac5b50011013e3028008808f180400440458bfa002201fc001160500ee0008bc080731a34004403580022b6a017c001058900b600082de800f001c4c0401f856e145200bc77d19d60024343854101c10046000814b02b5003e008801f165229940078099183d003e00b8001177600b452482b5083e00bc0b0865d0d5e32043bc800e805f178c2f08a49005a307a00fcb2914ca31c4029829d0a7d004653289bd000e03ec00840178d4631ea008cc7b0bae03d40188a14800f001c530800115ea2ca432e84a10f021044597400d8002002453086e30b6a16cc59581091659001e003800900062cca003ca610012000432e8af5000605ec595816b165a20dc570800703ea27ba003c0090dee17b40798131165e2c5c66982b68003002400b8035165200040038693001a004401d86f906260e0c13540118076005c01a804700722c5c0fd85eb005e02d4352831713de007c0088b2e807700ec023803f041a1694022804703f6054a022c0090bbe005c01a86f903e62dc405d403f802e2caa01dc017162e00e600b8087006b002401a83390002001c3498345020601a201bc7b30e4e0152017c0090002001c3498064802f011c00b80f9001218bc31680471bd6000200bc04701f2005c2f185d713f200242ef85e10bae175400080070d2600349838009008e00042518b21016a229c3db876905ba08145a6801f8012001c00086930df236fc0f340178012000407b8046800f001c0fd8017000e040c0178f62802f002400080070206007c002801708ea128c24487b70e5e1be47a7812f1b760454119831114363dda00fc01f045900be0048001003e001c081807f07e238e47d5823b045a001200bc009000e040c00b807f006a2ca47d484ff1665007e0048eb31cc6001c01b801f06020ce402381af1651007e01b802f002e001c023817b132a1a9c00f402f80123acc7318017000e011c32e800109461be4185802f041a00dc19c89c3007203ec4dc89bf0f9100e61808b28806f00dc004402f801200bc01bce63000e040c03f402f801242f42c78eb31cc6001c023800109460ce40178b2901f626e42ef8053140e494a017c0091cc60c0200fc0091d66005c00380471dca270a00bc01f0012005c0178219000e398c081822d03f601bc1ab8004805f002400b8671000e1be476a802f030a08a2017c0090ce23a3c19781b50df23b540238003000e19740c58037182a46040278205005e457c11440378012011c0da80030bbe175c14b8b2a802f002400b844f0601007e18080178012000c00389850012005c1888003036a020c0238b290ce2000425186f901f6081c3fc818b0ece06143a5836909120c642398d2f04d204cc16a40178012000c0da8083008e001c594839d002e007c759803712ce291452185270ff205dc3af40378012001c00181b50106011c1658b290002128c01b89bb04120b6a01bc009000606d40418e89008d007e0238a411d1231b200bc009008e0b2c2c780030f0a01b2003c0090626005c0038185055a400c37c86a907060e742c7801f006e2b0421f8046806f)))) (q (q (ReplayFast.packedGroup 5 0x6600b84f70156006411680df01760164332854b014e01e200dc09906022c6a00cc5b90155005e001806d04510046263800e8007000c0818011001e027c03f401183f6000e12980170006004400f80fd001e027c04e8547075e03cc10d80b501d200f2001c01701fa003c04f809d00f2171400d835d0042456c1e5801901f607e42bc85d90cca02d469d8a8d163a018c007809f00063a947568503012d0086007809f00f211740568a77001e027c1849048803702748ba4017801e027c00b801b003e125c01080fb075e035c5e5811c8043000c03b800f013e46a40108ea702023a8a010c00f013e018a00fc00f013e02740fc80668037003c04f809d003607e41169175015a20e200dc00f013e01e4001807704a6027404d825d079203ec2bc9175015a0014152805300c63a9200bc00f04a6027c04e92fd002201e41e4915b011207e42bc80a500e215ac02486648023003c44b809f013a2344675801704be034c1158234801f00440078089014201ac02280590075003e06a800f003602a402a8027013a140c00f401b8042006c02a83f88037008400d80278022086402c802701d22f2c83040278022016400789a5009a418410589e08043004402c822d0042057c8d386648043117405b80cf045a004402c802100aa20e2010c011001e086403a401b80220864042850b13ba123c8364011802200c400d8021015e039c08986651072015488340218042006c6a48011004e02dc08a92230056039406e815f026a1834017c005054a04240614021a44a006e0188027002202dc01080cf005e0014934804702be006c11b8f1e8043016c01380210082057c0158019020a2e32023c8390cca01542ec4041814a02bc020806f138d010604e85170a2a13d406440218022001400780730082251c00d800f032608dc01040418022009c0188041000a003c06e80e701720cfc1818647008a0274042801b008e08cc02a81db0502021a05cc0cd138d021e07380dd04a6003c19f80230606194c32380450d761af404e80eb03863eb407881fa808302dc0398041018501ce7f690cf0926434202dc027021500c606a8027814201ac02d80e7018200c440880c48023004449a8027045a022406d804500e6378a013c0dd01ce009a008c22d0112011435d86bf1a89003e00880b7001e02a45a484a51665003e0078055016e041c5ab84e114dd004604280110b1e02a2008c00f016e43c40838b570022003c08380b7045a02e4073810d04b1003e00780a9010e031a007c0b7001d021e05b8089008a0274007c301001d0046008805b811202840358045007702740434011816e004401d805b0572) (q (ReplayFast.packedGroup 4 0x260008009013a0454911802924e22b0406983be80130034004806b00aa01640194009801e0004006809b129a045491283cd244600ac07280af22b6271403c80d90a82002406881cb1d3100360088ac1247a000491180af022a00ac01480ab1a7a08ac0af860d05362942001c05100c1000600780030002131a002c0f5236a010a000c003000a01ac00680ad0002318a006c0011d5e20e485c823d236a41ca002c0170006004c0068019003601f400784a300d201943378175112600d43d6822d22261ee4002849f0ac632d401f80ef08d2020200dc0030026003400c800f09463a7a00cc00f094629945948b430032023441791ee801b000c0098017001a00645328b29001e128c281816d00be05d4104820d010627cc00e80568033003c0b68a651652128c02f820d169203dc02b400d89fe003c00984a3001a01f4032803f01ee224c07c803700b90036009800f001a128c0e58019003500360068b32803729bc07b80b10166299c18c85f305720d1c157401983961efc1cf804b0f6e08f405f40138006006c00c80170006003c00f81f3045a00e411a80131072108c07383c6803f005c11684f704a6003c00f81b1012217bc01c8c4d0025007e0028077001e128c02c82a5098a20e433280bd0b7202ec2a580a70566023c8588323215d) (ReplayFast.packedGroup 3 0xe3c4b480068023000408a802b002a00a4911800f0196002435f80e301ca489405789c5129a022c06c800d0d7a03b4294860b00221aec8838af8802300ac00a80010052038c05789c5014625349388093037235c403d400d8002045401580150052488c00780cb00121afc071808b244a02bc4e280e5045618340a1829b0186397a004c001244604540278089005208ac06e8838800b000408a80292446001488380dd23ae1992002c0090002001402a9223157203748eb8838800b00140068009002246bc00092252446032c08a80a3015e18341e58023005d00460088000801b0004006801181ba488a006c0f502f9))) (q (ReplayFast.packedGroup 2 0x4540159223015e0054051800f019625346a480090d761af435f80ed001a182c6aa8011012a000c2c38b89086d000e00081150056488c007800901ca489405789c5129a022c06c800d0afa000c0068001022a03940159225244602bc4e2800f129a002404580d90afa1afc35e80ed1a92002c00284a307ee) (q (ReplayFast.packedGroup 1 0x48949118115015e00a401580e5138a000c0028025045500160009223022a4894001800f0002253405780e50056271404d80d901ba393433240038002) (ReplayFast.packedGroup 0 0x168001129a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35043 : (runProg 6 (evenMask 217) (s35043,get4 s35043 0) p35043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h27 h28 h30 h40 h43 h46 h56 h64 h68 h76 h84 h87 h90 h91 h104 h106 h107 h111 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35043 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7287 u111 111),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5227,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1877,(R Z5704 u117 117),Z1877,Z1877⟩,⟨Z2851,Z6650,Z2851,Z2851⟩⟩,⟨⟨Z269,(R Z4263 u90 90),(R Z7568 u28 28),Z269⟩,⟨Z1114,(R Z5345 u90 90),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6807 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4463,Z7814,(R (R Z488 u76 76) u106 106)⟩,⟨Z1490,(R (R Z5441 u27 27) u91 91),Z1490,Z1490⟩,⟨(R u43 Z2408 43),Z6118,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3319,Z6931,Z3319,Z3319⟩⟩,⟨⟨Z686,(R (R (R Z4956 u27 27) u91 91) u106 106),Z686,Z686⟩,⟨(R u65 Z1694 65),Z5571,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6376,Z2658,Z2658⟩,⟨Z3615,Z7096,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7401 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5257,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1925 40),Z5738,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2936 57),(R Z6720 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4311 u90 90),(R Z7627 u111 111),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2212 43),(R Z5942 u111 111),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6837 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z551 12),Z4545,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1568,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1568,Z1568⟩,⟨Z2507,Z6184,Z2507,Z2507⟩,⟨Z3382,(R Z6979 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z5010,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R Z5610 u106 106),Z1735,Z1735⟩,⟨(R u56 Z2677 56),Z6424,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3675,(R Z7129 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u90 90),(R Z7451 u28 28),(R u1 Z44 1)⟩,⟨(R u20 Z986 20),Z5292,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1976 u104 104),(R (R Z5775 u106 106) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2954 121),(R (R Z6745 u68 68) u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4342 u27 27) u91 91),Z7708,(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5398 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u12 Z2262 12),(R Z5996 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3204 126),(R (R Z6878 u68 68) u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z621,Z4654,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5488 u27 27) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2589,Z6248,Z2589,Z2589⟩,⟨Z3455,Z7026,Z3455,Z3455⟩⟩,⟨⟨Z758,Z5045,Z758,Z758⟩,⟨Z1788,Z5646,Z1788,Z1788⟩,⟨Z2723,(R Z6494 u28 28),Z2723,Z2723⟩,⟨Z3733,Z7169,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z4194 u27 27) u91 91),(R Z7512 u28 28),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1076,(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),Z1076,Z1076⟩,⟨(R u56 (R u40 Z2033 40) 56),Z5830,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6779 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4383 u106 106),(R Z7746 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5421 u27 27) u91 91) u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2339,Z6048,Z2339,Z2339⟩,⟨Z3244,(R Z6898 u111 111),Z3244,Z3244⟩⟩,⟨⟨Z652,(R Z4921 u90 90),Z652,Z652⟩,⟨Z1650,Z5519,Z1650,Z1650⟩,⟨Z2630,(R Z6310 u28 28),Z2630,Z2630⟩,⟨Z3564,Z7068,Z3564,Z3564⟩⟩,⟨⟨(R Z807 u76 76),(R Z5203 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u40 Z1830 40),(R Z5670 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6560 u28 28) u111 111),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3782,(R Z7224 u111 111),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7294,(R u1 Z15 1)⟩,⟨(R u20 Z875 20),Z5236,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1893,(R (R Z5713 u106 106) u117 117),Z1893,Z1893⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6692 u111 111),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z288,(R (R Z4274 u90 90) u106 106),Z7586,Z288⟩,⟨Z1123,(R Z5350 u90 90),Z1123,Z1123⟩,⟨(R Z2159 u46 46),(R Z5864 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3106,(R Z6814 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4475 u106 106),Z7851,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1498,(R (R Z5446 u27 27) u91 91),Z1498,Z1498⟩,⟨Z2454,Z6128,Z2454,Z2454⟩,⟨Z3324,Z6940,Z3324,Z3324⟩⟩,⟨⟨Z691,(R (R Z4961 u27 27) u91 91),Z691,Z691⟩,⟨(R u65 Z1701 65),Z5580,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,Z6398,Z2663,Z2663⟩,⟨Z3619,Z7101,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,Z7412,(R u65 Z31 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z5262,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u40 Z1937 40),(R Z5749 u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2941 57),(R Z6727 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4318 u27 27) u91 91),(R (R Z7649 u28 28) u111 111),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5375 u90 90) u106 106),Z1182,Z1182⟩,⟨(R u43 Z2245 43),(R Z5964 u68 68),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6842 u28 28) u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4567 u106 106),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1579 u27 27),(R (R (R Z5466 u27 27) u91 91) u106 106),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2535 121),(R Z6196 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3388,Z6988,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5017 u106 106) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,(R Z5616 u106 106),Z1751,Z1751⟩,⟨(R u56 Z2683 56),(R Z6440 u111 111),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3691,(R (R Z7134 u28 28) u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,Z7472,(R u65 Z68 65)⟩,⟨Z1032,Z5297,Z1032,Z1032⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5782 u106 106),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2958 121),(R Z6750 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4350 u27 27) u91 91),Z7728,(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5404 u90 90) u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6004 u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3208 126),Z6884,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z628,Z4666,Z628,Z628⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5493 u27 27) u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2599,Z6264,Z2599,Z2599⟩,⟨Z3475,Z7040,Z3475,Z3475⟩⟩,⟨⟨Z774,(R Z5052 u117 117),Z774,Z774⟩,⟨(R Z1815 u107 107),(R Z5653 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2735,Z6506,Z2735,Z2735⟩,⟨Z3739,(R Z7192 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4211,(R Z7522 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R (R Z5322 u27 27) u90 90) u91 91),Z1082,Z1082⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5837,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6786 u68 68),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4402,(R (R Z7751 u28 28) u111 111),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5426 u27 27) u91 91),Z1447,Z1447⟩,⟨Z2346,Z6058,Z2346,Z2346⟩,⟨Z3259,Z6903,Z3259,Z3259⟩⟩,⟨⟨Z663,(R Z4933 u117 117),Z663,Z663⟩,⟨Z1655,Z5536,Z1655,Z1655⟩,⟨Z2640,Z6324,Z2640,Z2640⟩,⟨Z3570,Z7075,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5208 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1836 40),Z5685,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 Z2792 62),Z6580,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3789,Z7244,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7337,(R u65 Z19 65)⟩,⟨Z882,Z5241,Z882,Z882⟩,⟨Z1899,(R Z5728 u117 117),Z1899,Z1899⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6710,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨Z293,(R Z4286 u90 90),(R Z7591 u28 28),Z293⟩,⟨Z1127,(R Z5355 u90 90),Z1127,Z1127⟩,⟨(R u43 Z2196 43),Z5886,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3116,(R Z6818 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4494,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 Z1541 126),(R (R (R Z5450 u27 27) u91 91) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2493,Z6140,Z2493,Z2493⟩,⟨Z3337,(R Z6961 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z699,(R Z4969 u106 106),Z699,Z699⟩,⟨Z1717,Z5587,Z1717,Z1717⟩,⟨(R u56 Z2667 56),Z6406,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3641,Z7107,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z7421,Z35⟩,⟨(R u20 Z971 20),(R Z5270 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1957,(R Z5763 u106 106),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z6733 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4323 u27 27) u91 91),(R Z7690 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u20 Z1193 20),(R (R Z5380 u90 90) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z5976 u68 68),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u126 Z3195 126),(R (R Z6847 u28 28) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4582 u106 106),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1595,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1595,Z1595⟩,⟨(R u121 Z2548 121),Z6212,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3441,(R Z6999 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),Z5030,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u106 106),Z5630,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2695,(R Z6456 u28 28),Z2695,Z2695⟩,⟨Z3710,Z7146,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4091,Z7490,Z88⟩,⟨Z1046,(R Z5303 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z5817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6756 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R (R (R Z4356 u27 27) u91 91) u117 117),(R Z7737 u28 28),Z387⟩,⟨(R u121 Z1279 121),(R Z5410 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6022 u68 68),Z2295,Z2295⟩,⟨Z3228,Z6888,Z3228,Z3228⟩⟩,⟨⟨Z637,(R Z4679 u117 117),Z637,Z637⟩,⟨Z1638,(R (R Z5498 u27 27) u91 91),Z1638,Z1638⟩,⟨Z2610,(R Z6284 u111 111),Z2610,Z2610⟩,⟨Z3519,Z7047,Z3519,Z3519⟩⟩,⟨⟨Z788,(R Z5194 u90 90),Z788,Z788⟩,⟨(R u40 Z1819 40),(R Z5659 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2743,(R Z6524 u111 111),Z2743,Z2743⟩,⟨Z3759,Z7203,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4239 u117 117),(R (R Z7528 u28 28) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5328 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z2052 40),Z5842,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 Z3045 121),(R Z6793 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z446,Z4419,(R Z7764 u28 28),Z446⟩,⟨Z1464,(R (R Z5431 u27 27) u91 91),Z1464,Z1464⟩,⟨(R u126 Z2384 126),Z6076,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3291 126),Z6911,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4944 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5547 u106 106) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z6348,Z2645,Z2645⟩,⟨Z3594,Z7082,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5214 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1852,(R Z5689 u117 117),Z1852,Z1852⟩,⟨(R (R Z2821 u117 117) u120 120),Z6600,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3806,(R Z7250 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R (R Z7359 u28 28) u111 111),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5246,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5733,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6716 u68 68),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨Z297,(R (R Z4299 u90 90) u117 117),(R Z7596 u28 28),Z297⟩,⟨(R u7 Z1137 7),(R Z5362 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2206 43),Z5906,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3120,(R Z6831 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4523,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1553,(R (R Z5456 u27 27) u91 91),Z1553,Z1553⟩,⟨(R Z2503 u111 111),Z6168,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3375,Z6973,Z3375,Z3375⟩⟩,⟨⟨Z703,(R Z4987 u117 117),Z703,Z703⟩,⟨Z1726,(R Z5604 u117 117),Z1726,Z1726⟩,⟨(R u56 Z2672 56),Z6414,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3651,Z7119,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3915 u27 27) u91 91),(R Z7445 u28 28),(R u1 Z39 1)⟩,⟨(R u20 Z977 20),(R Z5276 u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1972 u104 104),(R Z5768 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2949 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4332 u27 27) u91 91) u106 106),(R Z7695 u28 28),(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5393 u90 90) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u12 Z2255 12),(R Z5986 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3200 126),(R Z6861 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z609,Z4623,Z609,Z609⟩,⟨(R (R Z1604 u87 87) u91 91),(R (R Z5483 u27 27) u91 91),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨Z2581,Z6232,Z2581,Z2581⟩,⟨Z3447,(R Z7019 u111 111),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),Z5036,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u106 106),Z5636,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6472,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3716,Z7156,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,Z7499,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5313 u27 27) u90 90) u91 91),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2016 71),Z5822,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6762 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4371,(R Z7741 u28 28),(R u1 Z405 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5417 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),Z6032,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3232 u64 64),Z6893,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z647,(R Z4718 u117 117),Z647,Z647⟩,⟨Z1643,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1643,Z1643⟩,⟨Z2619,Z6298,Z2619,Z2619⟩,⟨Z3530,Z7052,Z3530,Z3530⟩⟩,⟨⟨Z800,(R (R Z5198 u90 90) u106 106),Z800,Z800⟩,⟨(R u40 Z1825 40),(R Z5665 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 Z2777 62),Z6532,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3775,Z7213,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z262,(R (R (R Z4254 u27 27) u90 90) u91 91),Z7542,Z262⟩,⟨Z1105,(R Z5340 u90 90),Z1105,Z1105⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5848 u117 117),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3071,(R Z6799 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z456 12),Z4443,(R Z7768 u28 28),(R u12 Z456 12)⟩,⟨(R Z1472 u30 30),(R (R Z5436 u27 27) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2396 u106 106),Z6100,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u126 Z3303 126),Z6923,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z680,(R Z4951 u90 90),Z680,Z680⟩,⟨(R u1 Z1677 1),Z5561,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2649,Z6358,Z2649,Z2649⟩,⟨Z3609,Z7088,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5696,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u56 Z2830 56),Z6628,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3824,(R Z7256 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,Z7288,(R u1 Z6 1)⟩,⟨Z859,Z5229,Z859,Z859⟩,⟨Z1879,(R Z5709 u106 106),Z1879,Z1879⟩,⟨Z2868,Z6652,Z2868,Z2868⟩⟩,⟨⟨Z270,(R Z4266 u90 90),(R Z7578 u28 28),Z270⟩,⟨Z1118,(R Z5346 u90 90),Z1118,Z1118⟩,⟨(R (R Z2131 u106 106) u107 107),Z5856,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3102,(R (R Z6808 u28 28) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4466,Z7817,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1495,(R (R Z5442 u27 27) u91 91),Z1495,Z1495⟩,⟨(R u43 Z2413 43),Z6120,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3320,Z6932,Z3320,Z3320⟩⟩,⟨⟨Z687,(R (R Z4958 u27 27) u91 91),Z687,Z687⟩,⟨(R u65 Z1695 65),(R Z5573 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2660,Z6380,Z2660,Z2660⟩,⟨Z3616,(R Z7097 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,Z7404,(R u65 Z28 65)⟩,⟨(R u20 Z921 20),(R Z5258 u106 106),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u40 Z1927 40),(R Z5739 u117 117),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u57 Z2938 57),(R Z6723 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4314 u27 27) u91 91),Z7632,(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5371 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,(R Z5954 u68 68),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6839 u28 28) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z553 12),Z4551,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1574 u27 27),(R (R Z5462 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2509 57),Z6188,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3384,Z6981,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z5013 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,(R Z5612 u106 106),Z1741,Z1741⟩,⟨(R u56 Z2678 56),Z6428,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3677,(R Z7130 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4062 u27 27) u91 91),Z7461,(R u1 Z45 1)⟩,⟨(R u20 Z989 20),Z5293,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1977,(R Z5777 u106 106),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6746 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4343 u27 27) u91 91),Z7714,(R u7 Z342 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5399 u90 90) u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2285,(R Z5998 u68 68),Z2285,Z2285⟩,⟨(R u126 Z3205 126),(R Z6879 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z623,(R Z4658 u117 117),Z623,Z623⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5489 u27 27) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2590,Z6252,Z2590,Z2590⟩,⟨Z3456,(R Z7035 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z770 12),Z5046,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1797,(R Z5648 u117 117),Z1797,Z1797⟩,⟨Z2729,(R Z6495 u28 28),Z2729,Z2729⟩,⟨Z3735,Z7188,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4195 u27 27) u91 91),Z7515,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1077,(R (R (R Z5319 u27 27) u90 90) u91 91),Z1077,Z1077⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5831,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3018,(R Z6780 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4391,(R Z7747 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5423 u27 27) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2342 u111 111),Z6050,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3246,Z6899,Z3246,Z3246⟩⟩,⟨⟨Z653,(R Z4927 u106 106),Z653,Z653⟩,⟨Z1651,Z5521,Z1651,Z1651⟩,⟨Z2632,(R Z6312 u28 28),Z2632,Z2632⟩,⟨Z3566,Z7069,Z3566,Z3566⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5204 u90 90) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u40 Z1831 40),(R Z5671 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6568 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3783,Z7227,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z7295,(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R Z5237 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1894,(R Z5715 u106 106),Z1894,Z1894⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),Z6698,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z289,(R (R Z4275 u90 90) u106 106),(R Z7588 u28 28),Z289⟩,⟨Z1124,(R Z5351 u90 90),Z1124,Z1124⟩,⟨(R Z2161 u46 46),(R Z5865 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3107,(R (R Z6815 u68 68) u111 111),Z3107,Z3107⟩⟩,⟨⟨Z493,Z4486,Z493,Z493⟩,⟨(R u126 Z1530 126),(R (R Z5447 u27 27) u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u40 Z2459 40),(R Z6130 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3325,(R Z6949 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z692,(R (R (R Z4962 u27 27) u91 91) u117 117),Z692,Z692⟩,⟨(R u65 Z1703 65),(R Z5582 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2664,Z6400,Z2664,Z2664⟩,⟨Z3620,Z7103,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7413 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5264 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1949 u46 46),Z5752,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2942 57),(R Z6729 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4319 u27 27) u91 91),(R Z7650 u28 28),(R u71 Z327 71)⟩,⟨(R u20 Z1183 20),(R (R Z5376 u90 90) u106 106),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5968 u68 68),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6844 u28 28) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4574 u106 106) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1582,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1582,Z1582⟩,⟨(R u121 Z2541 121),Z6200,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3390,(R Z6993 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z5019 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,Z5625,Z1754,Z1754⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6442,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3696,(R Z7135 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4082 u106 106),(R Z7476 u111 111),(R u65 Z69 65)⟩,⟨Z1038,(R Z5299 u117 117),Z1038,Z1038⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5784 u106 106) u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2959 121),(R Z6751 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4351 u27 27) u91 91),Z7729,(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5406 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6008 u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3209 126),Z6885,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z631,Z4667,Z631,Z631⟩,⟨Z1633,(R (R Z5494 u27 27) u91 91),Z1633,Z1633⟩,⟨Z2602,Z6268,Z2602,Z2602⟩,⟨Z3501,Z7041,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z777 12),(R Z5053 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1816 u107 107),Z5656,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2738,Z6508,Z2738,Z2738⟩,⟨Z3754,Z7198,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4215 u106 106),(R Z7523 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),Z1088,Z1088⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5838,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u57 Z3029 57),(R Z6789 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4406 u117 117),(R Z7752 u28 28),(R u65 Z431 65)⟩,⟨Z1458,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1458,Z1458⟩,⟨(R Z2347 u111 111),Z6060,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3260 u111 111),Z6905,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z673 u30 30),Z4935,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1656,Z5540,Z1656,Z1656⟩,⟨Z2642,Z6328,Z2642,Z2642⟩,⟨Z3589,Z7076,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5209 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1837 40),Z5686,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u126 Z2815 126),Z6588,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3801,Z7246,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7340 u111 111),(R u65 Z20 65)⟩,⟨Z897,Z5242,Z897,Z897⟩,⟨Z1902,Z5730,Z1902,Z1902⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6712,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨Z294,(R Z4287 u90 90),(R Z7593 u28 28),Z294⟩,⟨Z1128,(R Z5356 u90 90),Z1128,Z1128⟩,⟨(R u43 Z2198 43),Z5890,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3117,(R Z6822 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4498 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),(R (R Z5452 u27 27) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2499,Z6144,Z2499,Z2499⟩,⟨Z3341,Z6965,Z3341,Z3341⟩⟩,⟨⟨Z700,Z4977,Z700,Z700⟩,⟨Z1720,Z5597,Z1720,Z1720⟩,⟨Z2668,Z6408,Z2668,Z2668⟩,⟨Z3642,(R Z7108 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R Z7434 u28 28),(R u1 Z36 1)⟩,⟨(R u20 Z973 20),(R Z5271 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1968,(R (R Z5764 u106 106) u117 117),Z1968,Z1968⟩,⟨(R u57 Z2946 57),(R Z6734 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R (R Z4327 u27 27) u91 91),(R Z7691 u28 28),Z334⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5381 u90 90) u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z5978 u68 68),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u126 Z3197 126),(R Z6856 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z599,(R Z4583 u106 106),Z599,Z599⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R (R Z5472 u27 27) u91 91) u106 106),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R Z2556 u117 117),Z6220,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3443,Z7003,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,Z5631,Z1761,Z1761⟩,⟨Z2700,Z6460,Z2700,Z2700⟩,⟨Z3712,Z7150,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4095,(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5308 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z5818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z6757 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4362 u27 27) u91 91),(R (R Z7738 u28 28) u111 111),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5411 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,(R Z6024 u68 68),Z2308,Z2308⟩,⟨Z3229,Z6890,Z3229,Z3229⟩⟩,⟨⟨Z641,Z4691,Z641,Z641⟩,⟨Z1639,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1639,Z1639⟩,⟨Z2611,Z6288,Z2611,Z2611⟩,⟨Z3524,Z7049,Z3524,Z3524⟩⟩,⟨⟨Z794,(R Z5195 u90 90),Z794,Z794⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨Z2744,Z6526,Z2744,Z2744⟩,⟨Z3760,Z7204,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4245,(R Z7529 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5333 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R Z5843 u117 117),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z6794 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,Z4422,(R Z7765 u28 28),Z450⟩,⟨(R Z1469 u30 30),(R (R Z5432 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2388 126),Z6080,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3293 126),Z6918,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4946 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5549 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,Z6350,Z2646,Z2646⟩,⟨Z3595,Z7083,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5215 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1858,Z5691,Z1858,Z1858⟩,⟨Z2825,Z6604,Z2825,Z2825⟩,⟨Z3808,(R Z7253 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7360 u28 28),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z5247,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),(R Z5734 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6717 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z298,(R Z4306 u90 90),Z7608,Z298⟩,⟨(R u7 Z1139 7),(R (R Z5363 u90 90) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2207 43),Z5910,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3121,(R Z6832 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u12 Z547 12),Z4527,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1555,(R (R Z5457 u27 27) u91 91),Z1555,Z1555⟩,⟨(R (R Z2504 u104 104) u111 111),Z6172,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3376,Z6975,Z3376,Z3376⟩⟩,⟨⟨Z704,Z4989,Z704,Z704⟩,⟨Z1729,Z5606,Z1729,Z1729⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6416,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3663,Z7124,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4055,(R Z7446 u28 28),(R u1 Z40 1)⟩,⟨(R u20 Z980 20),Z5285,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1973 u104 104),(R (R Z5770 u106 106) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2950 121),(R Z6740 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4338 u27 27) u91 91),(R Z7696 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5395 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u12 Z2257 12),(R Z5988 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3201 126),(R Z6865 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z615,Z4643,Z615,Z615⟩,⟨(R (R Z1605 u87 87) u91 91),(R (R (R Z5484 u27 27) u91 91) u117 117),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2582,Z6236,Z2582,Z2582⟩,⟨Z3449,Z7023,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R Z5038 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5637,Z1765,Z1765⟩,⟨(R (R Z2717 u84 84) u120 120),Z6480,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3718,Z7159,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,Z7500,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z5314 u27 27) u90 90) u91 91),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5824 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6764 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4375,(R Z7742 u28 28),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),(R (R Z5418 u27 27) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2318 u46 46),Z6036,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3233 u64 64),Z6894,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z649,(R Z4719 u117 117),Z649,Z649⟩,⟨Z1644,(R (R (R Z5505 u27 27) u91 91) u117 117),Z1644,Z1644⟩,⟨Z2620,Z6300,Z2620,Z2620⟩,⟨Z3531,Z7054,Z3531,Z3531⟩⟩,⟨⟨Z804,(R Z5200 u90 90),Z804,Z804⟩,⟨Z1827,(R Z5666 u106 106),Z1827,Z1827⟩,⟨(R u62 Z2780 62),(R Z6536 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,Z7216,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z265,(R (R (R Z4255 u27 27) u90 90) u91 91),(R Z7561 u111 111),Z265⟩,⟨Z1106,(R Z5341 u90 90),Z1106,Z1106⟩,⟨(R u57 Z2100 57),(R Z5849 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3092 u64 64),(R Z6802 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z459,Z4447,Z7799,Z459⟩,⟨Z1476,(R (R Z5437 u27 27) u91 91),Z1476,Z1476⟩,⟨(R u43 Z2402 43),Z6104,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨(R u126 Z3306 126),Z6925,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z682,(R (R Z4952 u27 27) u91 91),Z682,Z682⟩,⟨(R u1 Z1678 1),(R Z5562 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2651,Z6360,Z2651,Z2651⟩,⟨Z3610,Z7091,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5220 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5697,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2836,Z6632,Z2836,Z2836⟩,⟨Z3826,Z7266,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,Z7289,(R u1 Z7 1)⟩,⟨Z864,Z5233,Z864,Z864⟩,⟨Z1885,(R Z5710 u106 106),Z1885,Z1885⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6664 u111 111),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨Z271,(R Z4267 u90 90),Z7581,Z271⟩,⟨Z1119,(R Z5347 u90 90),Z1119,Z1119⟩,⟨Z2151,(R Z5858 u117 117),Z2151,Z2151⟩,⟨Z3103,(R Z6810 u68 68),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4467,(R Z7827 u111 111),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1496,(R (R Z5443 u27 27) u91 91),Z1496,Z1496⟩,⟨(R u43 Z2418 43),Z6124,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3321,Z6933,Z3321,Z3321⟩⟩,⟨⟨Z689,(R (R Z4959 u27 27) u91 91),Z689,Z689⟩,⟨(R u65 Z1698 65),Z5575,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z6392 u111 111),Z2661,Z2661⟩,⟨Z3617,Z7099,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,Z7407,(R u65 Z29 65)⟩,⟨(R u20 Z924 20),Z5260,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u40 Z1928 40),Z5742,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2939 57),(R Z6724 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4315 u27 27) u91 91),(R Z7633 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5372 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2243 43),(R Z5956 u68 68),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6840 u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4562 u106 106),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1577,(R (R Z5463 u27 27) u91 91),Z1577,Z1577⟩,⟨(R u57 Z2512 57),Z6192,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3385,(R Z6982 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z5015 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R (R Z5613 u106 106) u117 117),Z1744,Z1744⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6434,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3689,(R Z7131 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4063 u27 27) u91 91),Z7462,(R u65 Z66 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5294 u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5778 u106 106),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2956 121),(R Z6747 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4344 u27 27) u91 91),Z7716,(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5401 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6000 u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),(R (R Z6881 u68 68) u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z625,(R Z4659 u117 117),Z625,Z625⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5490 u27 27) u91 91) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2596,(R Z6256 u28 28),Z2596,Z2596⟩,⟨Z3458,Z7038,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z771 12),(R Z5047 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1813 u107 107),(R Z5649 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2731,Z6500,Z2731,Z2731⟩,⟨Z3737,Z7189,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,Z4199,Z7518,Z194⟩,⟨Z1079,(R (R (R Z5320 u27 27) u90 90) u91 91),Z1079,Z1079⟩,⟨(R u40 Z2041 40),(R Z5833 u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z3019 57),(R Z6782 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R Z7748 u28 28),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5424 u27 27) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2344 u111 111),Z6052,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3255,Z6900,Z3255,Z3255⟩⟩,⟨⟨Z654,Z4929,Z654,Z654⟩,⟨Z1652,Z5524,Z1652,Z1652⟩,⟨Z2634,Z6316,Z2634,Z2634⟩,⟨Z3568,Z7071,Z3568,Z3568⟩⟩,⟨⟨(R Z810 u76 76),(R Z5206 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1833,Z5680,Z1833,Z1833⟩,⟨(R u62 Z2789 62),Z6572,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3786,Z7234,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,Z7316,(R u1 Z17 1)⟩,⟨(R u20 Z879 20),Z5239,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1895,(R Z5716 u106 106),Z1895,Z1895⟩,⟨(R (R Z2876 u87 87) u120 120),Z6700,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨Z291,(R (R Z4276 u90 90) u106 106),(R Z7589 u28 28),Z291⟩,⟨Z1125,(R Z5352 u90 90),Z1125,Z1125⟩,⟨(R Z2162 u46 46),Z5868,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3114,(R Z6816 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),Z4490,(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨(R u126 Z1535 126),(R (R Z5448 u27 27) u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u40 Z2463 40),(R Z6132 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3328,Z6953,Z3328,Z3328⟩⟩,⟨⟨Z693,(R (R Z4964 u27 27) u91 91),Z693,Z693⟩,⟨(R u65 Z1704 65),(R Z5583 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6402,Z2665,Z2665⟩,⟨Z3632,(R Z7104 u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z7416,(R u65 Z33 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5266,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z1955,(R Z5761 u106 106),Z1955,Z1955⟩,⟨(R u57 Z2943 57),(R Z6731 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4321 u27 27) u91 91),(R Z7688 u28 28),(R u71 Z329 71)⟩,⟨(R u20 Z1187 20),(R (R Z5377 u90 90) u106 106),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u43 Z2248 43),(R Z5972 u68 68),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4575 u106 106) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1583,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1583,Z1583⟩,⟨(R u121 Z2542 121),Z6204,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3433,(R Z6995 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),(R Z5020 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,Z5627,Z1757,Z1757⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6448,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3707,(R Z7136 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4083 u106 106),(R Z7483 u111 111),(R u65 Z70 65)⟩,⟨Z1041,Z5301,Z1041,Z1041⟩,⟨(R u7 Z1990 7),(R (R Z5785 u106 106) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6753 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4354 u27 27) u91 91) u117 117),(R Z7731 u111 111),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R Z5407 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6016 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3210 126),Z6886,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z632,Z4670,Z632,Z632⟩,⟨Z1635,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1635,Z1635⟩,⟨Z2607,Z6272,Z2607,Z2607⟩,⟨Z3503,Z7042,Z3503,Z3503⟩⟩,⟨⟨Z782,Z5056,Z782,Z782⟩,⟨(R Z1817 u107 107),Z5657,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2740,Z6512,Z2740,Z2740⟩,⟨Z3756,Z7200,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4227,(R Z7524 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z5325 u27 27) u90 90) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5839 u117 117),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R (R Z6790 u68 68) u111 111),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z436,(R Z4407 u117 117),(R Z7753 u28 28),Z436⟩,⟨Z1459,(R (R Z5429 u27 27) u91 91),Z1459,Z1459⟩,⟨(R u126 Z2377 126),Z6068,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3261 u111 111),Z6906,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4937 u27 27) u90 90) u91 91),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1658,Z5541,Z1658,Z1658⟩,⟨Z2643,Z6336,Z2643,Z2643⟩,⟨Z3591,Z7078,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5210 u27 27) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1846,Z5687,Z1846,Z1846⟩,⟨(R u126 Z2816 126),(R Z6592 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3803,(R Z7248 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7343 u28 28),(R u65 Z21 65)⟩,⟨Z909,(R Z5243 u117 117),Z909,Z909⟩,⟨Z1919,Z5731,Z1919,Z1919⟩,⟨(R u56 Z2885 56),(R Z6713 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z295,(R Z4288 u90 90),(R (R Z7594 u28 28) u111 111),Z295⟩,⟨(R u7 Z1132 7),(R Z5357 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2200 43),Z5894,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3118,(R Z6827 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4499 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u126 Z1546 126),(R (R Z5453 u27 27) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2501 u104 104) u111 111),Z6148,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3372,(R Z6968 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z701,Z4978,Z701,Z701⟩,⟨Z1723,Z5600,Z1723,Z1723⟩,⟨(R u20 Z2670 20),(R Z6410 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3644,Z7114,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z7440,(R u1 Z37 1)⟩,⟨(R u20 Z974 20),(R (R Z5273 u106 106) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1969,(R Z5766 u106 106),Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R Z6735 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4330 u27 27) u91 91) u106 106),(R Z7693 u28 28),(R u7 Z335 7)⟩,⟨(R u56 Z1197 56),(R Z5390 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2253,(R Z5980 u68 68),Z2253,Z2253⟩,⟨(R u126 Z3198 126),(R Z6857 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z605,(R Z4586 u106 106),Z605,Z605⟩,⟨(R (R Z1601 u87 87) u91 91),(R (R Z5481 u27 27) u91 91),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨Z2560,(R Z6224 u111 111),Z2560,Z2560⟩,⟨Z3445,Z7010,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u106 106),Z5633,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2706,Z6464,Z2706,Z2706⟩,⟨Z3713,Z7154,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4099,Z7494,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5309 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z5819 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),(R Z6760 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4363 u27 27) u91 91),(R Z7739 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5413 u90 90) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2310,(R Z6026 u68 68),Z2310,Z2310⟩,⟨Z3230,(R Z6891 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z644,Z4707,Z644,Z644⟩,⟨Z1640,(R (R Z5501 u27 27) u91 91),Z1640,Z1640⟩,⟨Z2612,Z6292,Z2612,Z2612⟩,⟨Z3527,(R Z7050 u111 111),Z3527,Z3527⟩⟩,⟨⟨Z798,(R Z5196 u90 90),Z798,Z798⟩,⟨(R u40 Z1823 40),Z5662,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2772,Z6528,Z2772,Z2772⟩,⟨Z3762,(R Z7205 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4250,(R Z7530 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5338 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5845,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z3055 121),(R Z6795 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4427,(R (R Z7766 u28 28) u111 111),(R u12 Z452 12)⟩,⟨(R Z1470 u30 30),(R (R (R Z5433 u27 27) u91 91) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2390 126),(R Z6092 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3294 126),Z6919,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4947 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5550 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,Z6352,Z2647,Z2647⟩,⟨Z3596,Z7084,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5216 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5692,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u56 Z2826 56),(R Z6620 u111 111),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3809,(R (R Z7254 u28 28) u111 111),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,Z7398,(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5250,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z5736,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2933 57),(R Z6718 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4307 u90 90),Z7614,(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5365 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2208 43),Z5918,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3123,(R Z6835 u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u12 Z548 12),Z4531,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1557,(R (R Z5458 u27 27) u91 91),Z1557,Z1557⟩,⟨(R (R Z2505 u104 104) u111 111),Z6176,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3378,Z6976,Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z4992 u106 106),Z705,Z705⟩,⟨Z1732,Z5607,Z1732,Z1732⟩,⟨(R u20 Z2675 20),Z6418,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3666,Z7126,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4058 u90 90),(R Z7449 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z982 20),(R Z5288 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1974 u104 104),(R Z5772 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6741 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4339 u27 27) u91 91),Z7698,(R u7 Z339 7)⟩,⟨Z1222,(R Z5396 u90 90),Z1222,Z1222⟩,⟨(R u12 Z2258 12),(R (R Z5990 u28 28) u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3202 126),(R (R Z6866 u68 68) u111 111),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z618,Z4647,Z618,Z618⟩,⟨Z1606,(R (R Z5486 u27 27) u91 91),Z1606,Z1606⟩,⟨Z2585,Z6240,Z2585,Z2585⟩,⟨Z3451,(R Z7024 u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z748 71),Z5041,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u43 Z1773 43),Z5642,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6484 u111 111),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3719,(R Z7167 u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4190 u90 90),(R Z7502 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R (R (R Z5315 u27 27) u90 90) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2022 71),Z5827,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6766 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4379,(R Z7744 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5419 u27 27) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2319 u46 46),Z6040,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3234 u64 64),Z6895,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z650,Z4730,Z650,Z650⟩,⟨Z1646,(R (R Z5508 u27 27) u91 91),Z1646,Z1646⟩,⟨Z2623,Z6304,Z2623,Z2623⟩,⟨Z3534,Z7055,Z3534,Z3534⟩⟩,⟨⟨(R Z805 u76 76),(R Z5201 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1828,(R Z5667 u106 106),Z1828,Z1828⟩,⟨(R u62 Z2781 62),(R Z6554 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,(R Z7217 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4256 u27 27) u90 90) u91 91),Z7563,Z267⟩,⟨Z1108,(R (R Z5342 u90 90) u106 106),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z5852,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6804 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z460,(R Z4455 u117 117),Z7801,Z460⟩,⟨Z1485,(R (R Z5438 u27 27) u91 91),Z1485,Z1485⟩,⟨Z2404,Z6108,Z2404,Z2404⟩,⟨(R Z3315 u120 120),Z6926,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z683,(R (R Z4953 u27 27) u91 91),Z683,Z683⟩,⟨(R u65 Z1689 65),Z5565,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,(R Z6364 u28 28),Z2655,Z2655⟩,⟨Z3611,(R Z7092 u111 111),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5221 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5698 u117 117),Z1871,Z1871⟩,⟨Z2837,(R Z6644 u111 111),Z2837,Z2837⟩,⟨Z3827,Z7268,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3837,Z7293,(R u1 Z11 1)⟩,⟨Z869,Z5235,Z869,Z869⟩,⟨Z1888,(R Z5712 u106 106),Z1888,Z1888⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z6672,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z287,(R Z4271 u90 90),Z7584,Z287⟩,⟨Z1121,(R (R Z5348 u90 90) u117 117),Z1121,Z1121⟩,⟨(R Z2157 u46 46),(R Z5859 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3105,(R Z6811 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4474 u106 106),Z7828,(R (R Z491 u90 90) u106 106)⟩,⟨Z1497,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1497,Z1497⟩,⟨Z2425,Z6126,Z2425,Z2425⟩,⟨Z3323,Z6934,Z3323,Z3323⟩⟩,⟨⟨Z690,(R (R Z4960 u27 27) u91 91),Z690,Z690⟩,⟨(R u65 Z1700 65),(R Z5577 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,Z6394,Z2662,Z2662⟩,⟨Z3618,Z7100,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7409,(R u65 Z30 65)⟩,⟨(R Z943 u27 27),Z5261,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u40 Z1936 40),(R Z5748 u117 117),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u57 Z2940 57),(R Z6725 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4316 u27 27) u91 91),Z7639,(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5374 u90 90) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2244 43),(R Z5960 u68 68),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6841 u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4566 u106 106),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1578 u27 27),(R (R (R Z5465 u27 27) u91 91) u106 106),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u57 Z2518 57),(R Z6194 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3386,Z6986,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z5016 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z5615 u106 106),Z1750,Z1750⟩,⟨(R u20 Z2681 20),(R Z6438 u111 111),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3690,(R Z7133 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4071,Z7470,(R u65 Z67 65)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5779 u106 106) u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2957 121),(R Z6749 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4346 u27 27) u91 91),(R Z7727 u111 111),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5402 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6002 u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3207 126),(R Z6883 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z626,Z4665,Z626,Z626⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5492 u27 27) u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2598,Z6260,Z2598,Z2598⟩,⟨Z3469,Z7039,Z3469,Z3469⟩⟩,⟨⟨Z772,Z5050,Z772,Z772⟩,⟨Z1814,Z5652,Z1814,Z1814⟩,⟨Z2732,Z6502,Z2732,Z2732⟩,⟨Z3738,Z7191,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4206,Z7520,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1080,(R (R (R Z5321 u27 27) u90 90) u91 91),Z1080,Z1080⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5834 u117 117),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u57 Z3020 57),(R (R Z6783 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4399,(R Z7750 u28 28),(R u65 Z428 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5425 u27 27) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2345 u111 111),Z6056,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3258 u111 111),Z6901,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z657,Z4930,Z657,Z657⟩,⟨Z1654,Z5526,Z1654,Z1654⟩,⟨Z2635,Z6320,Z2635,Z2635⟩,⟨Z3569,(R Z7072 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z811,(R Z5207 u90 90),Z811,Z811⟩,⟨(R u40 Z1835 40),(R Z5683 u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u62 Z2790 62),Z6576,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3787,(R Z7238 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨Z881,Z5240,Z881,Z881⟩,⟨Z1897,Z5727,Z1897,Z1897⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6708 u111 111),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨Z292,(R Z4283 u90 90),(R Z7590 u28 28),Z292⟩,⟨Z1126,(R (R Z5353 u90 90) u106 106),Z1126,Z1126⟩,⟨(R u43 Z2194 43),(R Z5871 u117 117),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3115,(R Z6817 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z4491,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R u126 Z1536 126),(R (R Z5449 u27 27) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6136,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3335,Z6955,Z3335,Z3335⟩⟩,⟨⟨Z696,(R (R Z4965 u27 27) u91 91),Z696,Z696⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨Z2666,Z6404,Z2666,Z2666⟩,⟨Z3635,Z7105,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z7419,(R u65 Z34 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5269 u106 106),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1956,(R Z5762 u106 106),Z1956,Z1956⟩,⟨(R u57 Z2944 57),(R Z6732 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4322 u27 27) u91 91),(R Z7689 u28 28),(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z5974 u68 68),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6846 u28 28) u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4581 u106 106),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1589,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z1589,Z1589⟩,⟨(R u121 Z2547 121),Z6208,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3439,(R (R Z6998 u28 28) u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z723 7),Z5029,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u106 106),(R Z5628 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2694,Z6452,Z2694,Z2694⟩,⟨Z3708,Z7145,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4084 u106 106),Z7484,(R u65 Z71 65)⟩,⟨Z1044,Z5302,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5788 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4355 u27 27) u91 91) u117 117),(R Z7734 u28 28),(R (R Z386 u68 68) u104 104)⟩,⟨(R u57 Z1245 57),(R (R Z5408 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6020 u68 68) u111 111),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3211,Z6887,Z3211,Z3211⟩⟩,⟨⟨Z635,Z4671,Z635,Z635⟩,⟨Z1637,(R (R Z5497 u27 27) u91 91),Z1637,Z1637⟩,⟨Z2608,Z6280,Z2608,Z2608⟩,⟨Z3509,(R Z7043 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z787,(R (R (R Z5193 u27 27) u90 90) u91 91),Z787,Z787⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨Z2741,Z6518,Z2741,Z2741⟩,⟨Z3758,Z7202,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4231,(R Z7527 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5326 u27 27) u90 90) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2050 40) 56),Z5841,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6791 u68 68),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z440,Z4413,(R (R Z7763 u28 28) u111 111),Z440⟩,⟨Z1461,(R (R Z5430 u27 27) u91 91),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6072,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3263 u111 111),Z6909,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4940 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,(R Z5543 u106 106),Z1659,Z1659⟩,⟨Z2644,(R Z6340 u111 111),Z2644,Z2644⟩,⟨Z3593,Z7080,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1847,Z5688,Z1847,Z1847⟩,⟨(R u126 Z2818 126),Z6596,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3805,(R Z7249 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7355 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5245,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z5732,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6715 u68 68),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z296,(R Z4291 u90 90),(R Z7595 u28 28),Z296⟩,⟨(R u7 Z1135 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2202 43),Z5902,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3119,(R (R Z6829 u28 28) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4506,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1547 u90 90),(R (R (R Z5454 u27 27) u91 91) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6160 u111 111),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3373,(R Z6972 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z702,Z4983,Z702,Z702⟩,⟨Z1724,Z5602,Z1724,Z1724⟩,⟨(R u56 Z2671 56),(R Z6412 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3645,(R Z7118 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,Z7442,(R u1 Z38 1)⟩,⟨(R u20 Z976 20),(R Z5275 u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1971 u104 104),(R Z5767 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2948 57),(R Z6737 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4331 u27 27) u91 91) u106 106),(R (R Z7694 u28 28) u111 111),(R u7 Z336 7)⟩,⟨(R u20 Z1199 20),(R Z5391 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2254,(R Z5984 u68 68),Z2254,Z2254⟩,⟨(R u126 Z3199 126),(R Z6859 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z606,(R Z4587 u106 106),Z606,Z606⟩,⟨(R Z1603 u87 87),(R (R Z5482 u27 27) u91 91),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2576,Z6228,Z2576,Z2576⟩,⟨Z3446,Z7016,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),Z5035,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1763 u106 106),(R Z5634 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6468,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3715,(R Z7155 u111 111),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4107 u117 117),Z7497,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5312,Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5821,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6761 u68 68) u111 111),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4366 u27 27) u91 91),(R Z7740 u28 28),(R u1 Z404 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5414 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2313,(R Z6028 u68 68),Z2313,Z2313⟩,⟨Z3231,Z6892,Z3231,Z3231⟩⟩,⟨⟨Z646,(R Z4715 u117 117),Z646,Z646⟩,⟨Z1642,(R (R Z5502 u27 27) u91 91),Z1642,Z1642⟩,⟨Z2613,Z6296,Z2613,Z2613⟩,⟨Z3528,Z7051,Z3528,Z3528⟩⟩,⟨⟨Z799,(R Z5197 u90 90),Z799,Z799⟩,⟨(R u40 Z1824 40),(R Z5664 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6530,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3763,Z7211,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z247,Z4251,Z7535,Z247⟩,⟨Z1103,(R Z5339 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z5846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3069 u91 91) u107 107),(R (R Z6796 u28 28) u68 68),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4431 u106 106),(R (R Z7767 u28 28) u111 111),(R u12 Z453 12)⟩,⟨(R Z1471 u30 30),(R (R Z5435 u27 27) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2394 126),Z6098,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3302 126),Z6920,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z679,(R Z4950 u90 90),Z679,Z679⟩,⟨(R u1 Z1675 1),Z5559,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2648,Z6356,Z2648,Z2648⟩,⟨Z3606,(R Z7085 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5217 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5694 u117 117),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u56 Z2827 56),Z6626,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3823,(R Z7255 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,Z7400,(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z5254 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R Z6719 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4310 u90 90),Z7616,(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5366 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2210 43),Z5926,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3124,(R (R Z6836 u68 68) u111 111),Z3124,Z3124⟩⟩,⟨⟨(R u12 Z550 12),(R Z4539 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1562,(R (R Z5459 u27 27) u91 91),Z1562,Z1562⟩,⟨(R Z2506 u104 104),Z6180,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3380,Z6978,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R Z5002 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R Z5609 u106 106),Z1734,Z1734⟩,⟨(R u20 Z2676 20),Z6422,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3670,(R Z7128 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4059 u90 90),(R (R Z7450 u28 28) u111 111),(R u1 Z42 1)⟩,⟨(R u20 Z983 20),Z5290,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1975,(R Z5773 u106 106),Z1975,Z1975⟩,⟨(R u121 Z2952 121),(R Z6744 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4340 u27 27) u91 91),Z7705,(R u7 Z340 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5397 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u12 Z2261 12),(R (R Z5992 u28 28) u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3203 126),(R Z6867 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z620,Z4648,Z620,Z620⟩,⟨Z1614,(R (R Z5487 u27 27) u91 91),Z1614,Z1614⟩,⟨Z2586,Z6244,Z2586,Z2586⟩,⟨Z3454,Z7025,Z3454,Z3454⟩⟩,⟨⟨(R Z754 u111 111),(R Z5043 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u43 Z1779 43),Z5645,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2722,Z6492,Z2722,Z2722⟩,⟨Z3722,Z7168,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4191 u90 90),Z7508,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5316 u27 27) u90 90) u91 91),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5828 u117 117),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6769 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4380,(R (R Z7745 u28 28) u111 111),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5420 u27 27) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2320 u46 46),Z6044,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3235 u64 64),Z6897,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z651,Z4731,Z651,Z651⟩,⟨Z1649,(R Z5517 u117 117),Z1649,Z1649⟩,⟨Z2625,Z6308,Z2625,Z2625⟩,⟨Z3563,Z7057,Z3563,Z3563⟩⟩,⟨⟨(R Z806 u76 76),(R Z5202 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u40 Z1829 40),(R (R Z5668 u106 106) u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6555 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3780,Z7223,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z268,(R Z4259 u90 90),Z7566,Z268⟩,⟨Z1113,(R Z5344 u90 90),Z1113,Z1113⟩,⟨(R u121 Z2126 121),(R Z5853 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6805 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4462,Z7813,(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1487,Z1487⟩,⟨(R u43 Z2407 43),Z6112,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3318,(R Z6929 u111 111),Z3318,Z3318⟩⟩,⟨⟨Z685,(R (R Z4954 u27 27) u91 91),Z685,Z685⟩,⟨(R u65 Z1692 65),Z5570,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z6368,Z2656,Z2656⟩,⟨Z3613,Z7093,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),Z5222,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z5701,Z1876,Z1876⟩,⟨Z2842,Z6646,Z2842,Z2842⟩,⟨Z3829,Z7279,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35043 ok35043)
