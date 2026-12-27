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
private def s24884 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126455380754476) (lf 155653) (lf 155653)) (node (lf 16644571321) (lf 8265123235300205346880) (lf 16644571321) (lf 16644571321)) (node (lf 128108474179749) (lf 134702523875376) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 1071957878195994672) (lf 3195205) (lf 3195205))) (node (node (lf 1812127763) (lf 688180) (lf 1812127763) (lf 1812127763)) (node (lf 46734412128323) (lf 9150593979034708475980) (lf 46734412128323) (lf 46734412128323)) (node (lf 130307430383788) (lf 90162369576968) (lf 130307430383788) (lf 130307430383788)) (lf 3187075)) (node (node (lf 8117414157133615939732) (lf 126450951569460) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14631403723) (lf 9372063005305799114848) (lf 14631403723) (lf 14631403723)) (node (lf 1693419988130267224) (lf 828753600296828940) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 16643981323)) (node (node (lf 58827831877675) (lf 126458467762266) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769429) (lf 16443179030) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 972868784883023894) (lf 3293443) (lf 3293443)) (lf 10469687324))) (node (node (node (lf 4630585349) (lf 9150449846254446313516) (lf 4630585349) (lf 4630585349)) (node (lf 9224218816401005428890) (lf 8265060189303468556360) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407143297191) (lf 134703329247300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 107764488323140) (lf 3539285) (lf 3539285))) (node (node (lf 10000416900) (lf 981890277923356724) (lf 10000416900) (lf 10000416900)) (node (lf 8412634141899923931268) (lf 1035947767908483156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007735) (lf 1071946878649925640) (lf 1007735) (lf 1007735)) (lf 774704900767711243)) (node (node (lf 35736342732817) (lf 139650460008506) (lf 35736342732817) (lf 35736342732817)) (node (lf 1062970472097415308) (lf 137999446966280) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007675) (lf 747678904554274836) (lf 1007675) (lf 1007675)) (lf 105560230330379)) (node (node (lf 59926403915789) (lf 16643981418) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033349713947) (lf 1130514567479771162) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 828753601639006240) (lf 3293455) (lf 3293455)) (lf 9150503880653881835548))) (node (node (node (lf 139273) (lf 981879282807242796) (lf 139273) (lf 139273)) (node (lf 139650863194298) (lf 109958277021768) (lf 139650863194298) (lf 139650863194298)) (node (lf 860261) (lf 1130531062570352702) (lf 860261) (lf 860261)) (node (lf 3514795) (lf 8781695132953935151192) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 112155958018100) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 119853881704534) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 12348801032) (lf 2056439) (lf 2056439)) (lf 94563637493771)) (node (node (lf 12013854883) (lf 123158724870216) (lf 12013854883) (lf 12013854883)) (node (lf 794697) (lf 138003205521416) (lf 794697) (lf 794697)) (node (lf 2007229) (lf 6494001592850987663380) (lf 2007229) (lf 2007229)) (lf 136347495596039)) (node (node (lf 8707709974640019669132) (lf 981886980462428218) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 69825498701915) (lf 138001058660388) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408169) (lf 882806693040783396) (lf 3408169) (lf 3408169)) (lf 9150593952646429409308))) (node (node (node (lf 94568470126724) (lf 8486511174787770613804) (lf 94568470126724) (lf 94568470126724)) (node (lf 141300197695665) (lf 981896874993287244) (lf 141300197695665) (lf 141300197695665)) (node (lf 109412288176133265261412394) (lf 666609712007053320) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3285391)) (node (node (lf 18143888236557) (lf 7114244148) (lf 18143888236557) (lf 18143888236557)) (node (lf 128107668906181) (lf 9371972930014716657754) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007269) (lf 7305577262904345001996) (lf 2007269) (lf 2007269)) (lf 125351036878859)) (node (node (lf 1026915284114751620) (lf 14630469716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232775720983) (lf 1103473178103300116) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118619838) (lf 101165002637332) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 136347495776267)) (node (node (lf 532529) (lf 8043699256020504772672) (lf 532529) (lf 532529)) (node (lf 140752589619360) (lf 1130514568285077542) (lf 140752589619360) (lf 140752589619360)) (node (lf 3391803) (lf 909828290939273254) (lf 3391803) (lf 3391803)) (lf 981879282806980652)))) (node (node (node (node (lf 548899) (lf 8412553061706957799468) (lf 548899) (lf 548899)) (node (lf 16644571321) (lf 9371927879724791709760) (lf 16644571321) (lf 16644571321)) (node (lf 9003074083391570215076) (lf 1103489672657010736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 8781541988576371720240) (lf 3342663) (lf 3342663))) (node (node (lf 14161240211) (lf 15301640244) (lf 14161240211) (lf 14161240211)) (node (lf 55531042086981) (lf 9371972922318135263308) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523735143) (lf 108856348950536) (lf 8523735143) (lf 8523735143)) (lf 3416479)) (node (node (lf 2214846491) (lf 139646433312820) (lf 2214846491) (lf 2214846491)) (node (lf 5167996997) (lf 1117018059967381604) (lf 5167996997) (lf 5167996997)) (node (lf 141303956185305) (lf 828759097855049740) (lf 141303956185305) (lf 141303956185305)) (lf 102260219002891)) (node (node (lf 10994736881380184383498) (lf 125359358771296) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8120901717) (lf 138003205521430) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 104465953177622) (lf 3514795) (lf 3514795)) (lf 126454307012636))) (node (node (node (lf 4630814725) (lf 8043681230626878980140) (lf 4630814725) (lf 4630814725)) (node (lf 12685107357) (lf 9150503904843137646664) (lf 12685107357) (lf 12685107357)) (node (lf 9076870067985174806694) (lf 118759604838488) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 1044943977549987910) (lf 3490135) (lf 3490135))) (node (node (lf 10256777031044682629126) (lf 105560230330420) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1630279) (lf 1026943867054456916) (lf 1630279) (lf 1630279)) (node (lf 1007715) (lf 972868784883023880) (lf 1007715) (lf 1007715)) (lf 918820090991050763)) (node (node (lf 12886220956) (lf 12885606464) (lf 12886220956) (lf 12886220956)) (node (lf 909391) (lf 137999849668616) (lf 909391) (lf 909391)) (node (lf 1007725) (lf 6493974571253223391252) (lf 1007725) (lf 1007725)) (lf 1026930672914726923)) (node (node (lf 11068532857727317475340) (lf 9150449853951027707962) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12765696388194831515674) (lf 1103473178908606496) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522841) (lf 909815091967901728) (lf 3522841) (lf 3522841)) (lf 1116978477548601372))) (node (node (node (lf 352267) (lf 1116987273641623596) (lf 352267) (lf 352267)) (node (lf 1441187619047604256) (lf 9150566955237920948296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 860233) (lf 1130534361507938372) (lf 860233) (lf 860233)) (lf 3457381)) (node (node (lf 85232590957989897477251082) (lf 1117004865827602484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964745) (lf 1117015860944044118) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056419) (lf 972885277557686280) (lf 2056419) (lf 2056419)) (lf 94565113888779)) (node (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 134706147213320) (lf 6107619411) (lf 6107619411)) (node (lf 9445858999802391134396) (lf 8560036929110215540756) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 7114244107)) (node (node (lf 1564849) (lf 9371981919621785370682) (lf 1564849) (lf 1564849)) (node (lf 69825364418639) (lf 1130534359360454692) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375405) (lf 1044936279626416164) (lf 3375405) (lf 3375405)) (lf 1035913683316555804))) (node (node (node (lf 918828892453707908) (lf 8486529189186280128556) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9445602263833815416992) (lf 1117004865827668044) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315742821) (lf 972854491231649800) (lf 7315742821) (lf 7315742821)) (lf 3457393)) (node (node (lf 1279039888305635340) (lf 1026940568519524404) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 127557845983430) (lf 1117012562409242714) (lf 127557845983430) (lf 127557845983430)) (node (lf 8121147479) (lf 8781316788803793485836) (lf 8121147479) (lf 8121147479)) (lf 12482723851)) (node (node (lf 3288653861) (lf 868436) (lf 3288653861) (lf 3288653861)) (node (lf 103367511432038939215151126) (lf 1130500273425743892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249067233) (lf 8560172037099036901396) (lf 17249067233) (lf 17249067233)) (lf 774704903452196892)) (node (node (lf 1466419) (lf 9371864829330008408128) (lf 1466419) (lf 1466419)) (node (lf 7181492323) (lf 1103509463195516966) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 1071957877524906022) (lf 3522875) (lf 3522875)) (lf 94565113954348)))) (node (node (node (node (lf 1597573) (lf 7527136367765052981292) (lf 1597573) (lf 1597573)) (node (lf 11585104751532957909018) (lf 9371954901322555981888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029942616103) (lf 1130514568956166192) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 8781695110963702595632) (lf 3490125) (lf 3490125))) (node (node (lf 3557007381) (lf 17046683700) (lf 3557007381) (lf 3557007381)) (node (lf 125907571876035) (lf 123151745466452) (lf 125907571876035) (lf 125907571876035)) (node (lf 909421) (lf 101165807435784) (lf 909421) (lf 909421)) (lf 3539325)) (node (node (lf 4228112411) (lf 12482936890) (lf 4228112411) (lf 4228112411)) (node (lf 12249124496039062568972) (lf 1144050653250650218) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9445854497302812360888) (lf 909828289194442764) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 102261695397899)) (node (node (lf 12550758563) (lf 139653010145376) (lf 12550758563) (lf 12550758563)) (node (lf 8120901705) (lf 1130493676758532122) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 130854232637462) (lf 3244301) (lf 3244301)) (lf 9371783744745506291740))) (node (node (node (lf 11074183301) (lf 918828887755554860) (lf 11074183301) (lf 11074183301)) (node (lf 1564735) (lf 1008916274136907848) (lf 1564735) (lf 1564735)) (node (lf 7047274597) (lf 138004280049768) (lf 7047274597) (lf 7047274597)) (node (lf 3473755) (lf 1071975470918910040) (lf 3473755) (lf 3473755))) (node (node (lf 2214780937) (lf 109956800512052) (lf 2214780937) (lf 2214780937)) (node (lf 98531217821735768226848774) (lf 1144039658134208596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811059) (lf 882802288551657480) (lf 811059) (lf 811059)) (lf 1026906483658555403)) (node (node (lf 2885984291) (lf 126456722931776) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 16443179016) (lf 6375989319) (lf 6375989319)) (node (lf 2056413) (lf 8560009907512451268628) (lf 2056413) (lf 2056413)) (lf 1008918473160097803)) (node (node (lf 95119232770189) (lf 981886979388637242) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224362949183415074970) (lf 138001058627616) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293467) (lf 8560036937906308562980) (lf 3293467) (lf 3293467)) (lf 85769021210652))) (node (node (node (lf 42333143932933) (lf 1035922479141011500) (lf 42333143932933) (lf 42333143932933)) (node (lf 106115691389105) (lf 1008916274808094792) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904835899593) (lf 1103512763877933126) (lf 136904835899593) (lf 136904835899593)) (lf 3424615)) (node (node (lf 120409073885339) (lf 123151745450036) (lf 120409073885339) (lf 120409073885339)) (node (lf 4899512329) (lf 136347495776342) (lf 4899512329) (lf 4899512329)) (node (lf 1859763) (lf 1044953867785797640) (lf 1859763) (lf 1859763)) (lf 102258474123275)) (node (node (lf 6778429477) (lf 119860458373196) (lf 6778429477) (lf 6778429477)) (node (lf 14698569875) (lf 1130496974353940492) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 7010555462912068419604) (lf 69826438225983) (lf 69826438225983)) (lf 1144034160575987723)) (node (node (lf 1958059) (lf 7527172407557188288576) (lf 1958059) (lf 1958059)) (node (lf 1843297) (lf 1130500274633703462) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 8781695104366632828964) (lf 3522861) (lf 3522861)) (lf 9372062967922403770396))) (node (node (node (lf 3288473613) (lf 1035922479409578028) (lf 3288473613) (lf 3288473613)) (node (lf 5033746499) (lf 1117004865827684428) (lf 5033746499) (lf 5033746499)) (node (lf 893005) (lf 747678904554258440) (lf 893005) (lf 893005)) (lf 3252619)) (node (node (lf 88521223397517) (lf 1026943867054456884) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979639883) (lf 1026943867457142880) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114800375) (lf 101164465176588) (lf 17114800375) (lf 17114800375)) (lf 13690830855)) (node (node (lf 7046832167) (lf 15033172054) (lf 7046832167) (lf 7046832167)) (node (lf 66526426882133) (lf 1130514567077117972) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248821441) (lf 101165807435798) (lf 17248821441) (lf 17248821441)) (lf 900805692213329948)) (node (node (lf 12550824099) (lf 1035933474257272896) (lf 12550824099) (lf 12550824099)) (node (lf 1876069) (lf 138001058709546) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 828759099868315690) (lf 3375425) (lf 3375425)) (lf 105564659515436)))) (node (node (node (node (lf 106663500726404) (lf 8265006130714777223212) (lf 106663500726404) (lf 106663500726404)) (node (lf 105015911211163) (lf 1116998268758081600) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563847118798886) (lf 1130531061630828592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 1071961177267748926) (lf 3391829) (lf 3391829))) (node (node (lf 46732801122309) (lf 1144016568389681204) (lf 46732801122309) (lf 46732801122309)) (node (lf 125907571875973) (lf 136347495612500) (lf 125907571875973) (lf 125907571875973)) (node (lf 1657385143260479536) (lf 792723697592205320) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3441023)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (node (lf 1062970472097464516) (lf 137998104625160) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056315) (lf 909804096851623948) (lf 2056315) (lf 2056315)) (lf 105558753935371)) (node (node (lf 26941055131661) (lf 139653278580836) (lf 26941055131661) (lf 26941055131661)) (node (lf 16644833497) (lf 138001058578458) (lf 16644833497) (lf 16644833497)) (node (lf 3162383) (lf 7969732114849716273178) (lf 3162383) (lf 3162383)) (lf 9150449837458353291292))) (node (node (node (lf 188423) (lf 918828889097732140) (lf 188423) (lf 188423)) (node (lf 1432213954964701214) (lf 1117002666804412488) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 8121032807) (lf 1130512370872401982) (lf 8121032807) (lf 8121032807)) (node (lf 3375457) (lf 8560181070686570725444) (lf 3375457) (lf 3375457))) (node (node (lf 5972959253) (lf 1026930672914726964) (lf 5972959253) (lf 5972959253)) (node (lf 15436677319) (lf 139646433312852) (lf 15436677319) (lf 15436677319)) (node (lf 2056437) (lf 104465953177608) (lf 2056437) (lf 2056437)) (lf 94561490010123)) (node (node (lf 11208532131) (lf 112163608428616) (lf 11208532131) (lf 11208532131)) (node (lf 6510190665) (lf 138001863180296) (lf 6510190665) (lf 6510190665)) (node (lf 2105565) (lf 828752501322055700) (lf 2105565) (lf 2105565)) (lf 1144026463994478603)) (node (node (lf 6936768500368374268044) (lf 1008908577555529786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101305037) (lf 1103473179177041956) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 7969786163542802956324) (lf 3490077) (lf 3490077)) (lf 8486484144393913319452))) (node (node (node (lf 81000834017446539126980612) (lf 8265123224305089069100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 141300197744801) (lf 9371972920119112007752) (lf 141300197744801) (lf 141300197744801)) (node (lf 136355080077512) (lf 138003205570648) (lf 136355080077512) (lf 136355080077512)) (lf 3441003)) (node (node (lf 119859250954395) (lf 139646433132596) (lf 119859250954395) (lf 119859250954395)) (node (lf 7047028745) (lf 1008926170412744794) (lf 7047028745) (lf 7047028745)) (node (lf 958565) (lf 6272559594774731063308) (lf 958565) (lf 958565)) (lf 5637570571)) (node (node (lf 125905692565637) (lf 13691076684) (lf 125905692565637) (lf 125905692565637)) (node (lf 12544308436063486623764) (lf 1130514566540247052) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544365527102) (lf 855785094202769428) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1144037459110920203)) (node (node (lf 1450033) (lf 8412616123096857378880) (lf 1450033) (lf 1450033)) (node (lf 141302345441441) (lf 1103489671985922086) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473717) (lf 8560081975002093977638) (lf 3473717) (lf 3473717)) (lf 900814488306352172))) (node (node (node (lf 139273) (lf 12482723892) (lf 139273) (lf 139273)) (node (lf 14161600707) (lf 9371927886321861476428) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 972858889278226440) (lf 7315497005) (lf 7315497005)) (lf 3449251)) (node (node (lf 103914654638221) (lf 1144037459110920244) (lf 103914654638221) (lf 103914654638221)) (node (lf 99740291233317385855918090) (lf 9150621011627589025888) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2039929) (lf 693631314737446924) (lf 2039929) (lf 2039929)) (lf 14630469643)) (node (node (lf 7046733833) (lf 16643981398) (lf 7046733833) (lf 7046733833)) (node (lf 66526426882121) (lf 137999446966294) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 101166075904022) (lf 3195139) (lf 3195139)) (lf 1116978477548339228)) (node (node (lf 1387172460461703188) (lf 981890277923536960) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 107598678076771388835266596) (lf 1130514568553513002) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506497) (lf 891813893100847152) (lf 3506497) (lf 3506497)) (lf 11543429164))))) (node (node (node (node (node (lf 286725) (lf 11543593004) (lf 286725) (lf 286725)) (node (lf 16644571321) (lf 8486484164185122619456) (lf 16644571321) (lf 16644571321)) (node (lf 9003074085041039229124) (lf 101166881923120) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 7305793455477668479024) (lf 3227973) (lf 3227973))) (node (node (lf 10403094675) (lf 704564) (lf 10403094675) (lf 10403094675)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 91262015422472) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 8117414157133615939724) (lf 1117019159478976564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119860459299010) (lf 1035953265735155812) (lf 119860459299010) (lf 119860459299010)) (node (lf 141303956300009) (lf 828755799320117260) (lf 141303956300009) (lf 141303956300009)) (lf 864793387331960843)) (node (node (lf 58827831861283) (lf 14630600794) (lf 58827831861283) (lf 58827831861283)) (node (lf 6510288981) (lf 16845832214) (lf 6510288981) (lf 6510288981)) (node (lf 3318163) (lf 792726996127137814) (lf 3318163) (lf 3318163)) (lf 119857237147676))) (node (node (node (lf 1409392645) (lf 9371810775139363586092) (lf 1409392645) (lf 1409392645)) (node (lf 9224227823600260169882) (lf 8412634141893413404744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394310) (lf 138001864130628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359063) (lf 1071964475802632260) (lf 3359063) (lf 3359063))) (node (node (lf 85771907383428) (lf 1008911876090232884) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026930679425286276) (lf 119853881704532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974947) (lf 792724797103849480) (lf 974947) (lf 974947)) (lf 85765396856843)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (node (lf 647243) (lf 134701180551176) (lf 647243) (lf 647243)) (node (lf 2089211) (lf 101165002047508) (lf 2089211) (lf 2089211)) (lf 1116998268757737483)) (node (node (lf 11068262641749675245580) (lf 17046683754) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12765696389844703002698) (lf 137999044821018) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326223) (lf 7969741125347505913888) (lf 3326223) (lf 3326223)) (lf 981870486714220572))) (node (node (node (lf 598025) (lf 1008900880974118956) (lf 598025) (lf 598025)) (node (lf 1581121) (lf 1117002666804428872) (lf 1581121) (lf 1581121)) (node (lf 8121032805) (lf 1103512763341062206) (lf 8121032805) (lf 8121032805)) (lf 3375461)) (node (node (lf 50031738724379) (lf 981896874993221684) (lf 50031738724379) (lf 50031738724379)) (node (lf 5973286983) (lf 1117012562409111638) (lf 5973286983) (lf 5973286983)) (node (lf 2023651) (lf 127555697704968) (lf 2023651) (lf 2023651)) (lf 94563771711499)) (node (node (lf 15235080355) (lf 125357748158536) (lf 15235080355) (lf 15235080355)) (node (lf 12396644405983100600336) (lf 16845094920) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1941725) (lf 828753600833699860) (lf 1941725) (lf 1941725)) (lf 136347495596043)) (node (node (lf 8707709976289488437388) (lf 9371927876426256826426) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332690034719) (lf 1130507971080994852) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457321) (lf 891813892295540772) (lf 3457321) (lf 3457321)) (lf 9371954881531346681884))) (node (node (node (lf 112160656171140) (lf 1008900881645305900) (lf 112160656171140) (lf 112160656171140)) (node (lf 9445602264933595545776) (lf 1008918473160163404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 109412288167125515646877738) (lf 738667307118723080) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375473)) (node (node (lf 10477894764999764770828) (lf 136347495612468) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1044953874296258756) (lf 1035947768177016922) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543)) (lf 7113965579)) (node (node (lf 125355869642884) (lf 15033172052) (lf 125355869642884) (lf 125355869642884)) (node (lf 48934106488855) (lf 1130494775867523092) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118554302) (lf 1044936278552674324) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 139646433312779)) (node (node (lf 401425) (lf 8412634137495366893632) (lf 401425) (lf 401425)) (node (lf 1153045214430691488) (lf 1103500667102363686) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3440955) (lf 972878685722574886) (lf 3440955) (lf 3440955)) (lf 1008900880973856812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764095804915756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1531963) (lf 8486511185782886891584) (lf 1531963) (lf 1531963)) (node (lf 9003074085041038983332) (lf 1130511270421233712) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195211) (lf 972874282844225584) (lf 3195211) (lf 3195211))) (node (node (lf 1220629) (lf 15435874356) (lf 1220629) (lf 1220629)) (node (lf 46734412128261) (lf 1117004865827848268) (lf 46734412128261) (lf 46734412128261)) (node (lf 69826438324327) (lf 118753161560072) (lf 69826438324327) (lf 69826438324327)) (lf 3441021)) (node (node (lf 2214846487) (lf 1144050653250650164) (lf 2214846487) (lf 2214846487)) (node (lf 5167996941) (lf 1144039658134257764) (lf 5167996941) (lf 5167996941)) (node (lf 141303956185273) (lf 7969786150348663422988) (lf 141303956185273) (lf 141303956185273)) (lf 102260353220619)) (node (node (lf 10994736881380117200906) (lf 126458870415456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526963769417) (lf 16845094934) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 108863999754262) (lf 3383707) (lf 3383707)) (lf 10469851164))) (node (node (node (lf 10000375941) (lf 900814490588217388) (lf 10000375941) (lf 10000375941)) (node (lf 12953559213) (lf 9371864833728054919240) (lf 12953559213) (lf 12953559213)) (node (lf 1908841) (lf 138003206307928) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 1071965575314260038) (lf 3359067) (lf 3359067))) (node (node (lf 2214780949) (lf 1116998268757737524) (lf 2214780949) (lf 2214780949)) (node (lf 56630687899719) (lf 123152416637012) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007699) (lf 1044926379994693640) (lf 1007699) (lf 1007699)) (lf 85767544340491)) (node (node (lf 15033704604) (lf 119859653066816) (lf 15033704604) (lf 15033704604)) (node (lf 5302214727) (lf 138000118136840) (lf 5302214727) (lf 5302214727)) (node (lf 208915397509228) (lf 828750302298767380) (lf 208915397509228) (lf 208915397509228)) (lf 109958276907019)) (node (node (lf 11068532859376786243596) (lf 8412616119798322495546) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1126020867820241098) (lf 1130496975696117792) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195163) (lf 6494001601647080685604) (lf 3195163) (lf 3195163)) (lf 981870486714236956))) (node (node (node (lf 614411) (lf 1144008871808499756) (lf 614411) (lf 614411)) (node (lf 1441187619047604256) (lf 9371927884122838220872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136904835916005) (lf 1130514570432561222) (lf 136904835916005) (lf 136904835916005)) (lf 3506533)) (node (node (lf 85232590957989897410068490) (lf 1144026463994478644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259986953) (lf 125351439925334) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056403) (lf 1044942872669356040) (lf 2056403) (lf 2056403)) (lf 1116987273641295879)) (node (node (lf 29140078338083) (lf 139651399532616) (lf 29140078338083) (lf 29140078338083)) (node (lf 6107586627) (lf 138004682096648) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 6494019607249497178132) (lf 2089087) (lf 2089087)) (lf 136347495612427)) (node (node (lf 1958065) (lf 1116994970223198266) (lf 1958065) (lf 1958065)) (node (lf 105784551419033653416149022) (lf 1103475378334548006) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391789) (lf 1071957877390688292) (lf 3391789) (lf 3391789)) (lf 9371981903129110954012))) (node (node (node (lf 9961593097067841011718) (lf 1026915280154820652) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1597507) (lf 1144026463994544204) (lf 1597507) (lf 1597507)) (node (lf 7315742797) (lf 81365337014280) (lf 7315742797) (lf 7315742797)) (lf 3482023)) (node (node (lf 1279038238836817932) (lf 119853881704500) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 127557845983428) (lf 1144034160576118874) (lf 127557845983428) (lf 127557845983428)) (node (lf 8523800679) (lf 738667307118805004) (lf 8523800679) (lf 8523800679)) (lf 12885426187)) (node (node (lf 2617548809) (lf 16643981396) (lf 2617548809) (lf 2617548809)) (node (lf 1777753) (lf 134702523645972) (lf 1777753) (lf 1777753)) (node (lf 17249067201) (lf 972858889681436692) (lf 17249067201) (lf 17249067201)) (lf 774704904928591900)) (node (node (lf 3959857203) (lf 105558888316992) (lf 3959857203) (lf 3959857203)) (node (lf 15504023779) (lf 1130531060959739942) (lf 15504023779) (lf 15504023779)) (node (lf 3162431) (lf 7969876236634862157862) (lf 3162431) (lf 3162431)) (lf 1116987273641361452)))) (node (node (node (node (lf 1335443) (lf 864785692092792876) (lf 1335443) (lf 1335443)) (node (lf 11585104751532957843482) (lf 9371972915721065496640) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 57731273252903) (lf 1103500667773452336) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 882809992917844030) (lf 3178833) (lf 3178833))) (node (node (lf 5704491029) (lf 900822184887795764) (lf 5704491029) (lf 5704491029)) (node (lf 125907840311491) (lf 125351037157460) (lf 125907840311491) (lf 125907840311491)) (node (lf 909417) (lf 972865486348091400) (lf 909417) (lf 909417)) (lf 3359103)) (node (node (lf 6375596059) (lf 12482953274) (lf 6375596059) (lf 6375596059)) (node (lf 112713566560397) (lf 138001460928574) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445854497302812229816) (lf 101164465766412) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1116994970222804999)) (node (node (lf 102266125508770) (lf 126459138850916) (lf 102266125508770) (lf 102266125508770)) (node (lf 136904298930377) (lf 1130494776270176282) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 118753564753942) (lf 3260685) (lf 3260685)) (lf 7379562406379015110684))) (node (node (node (lf 13221666949) (lf 8043699245025388494892) (lf 13221666949) (lf 13221666949)) (node (lf 69823350956091) (lf 1026930672914825288) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121032807) (lf 134706147819630) (lf 8121032807) (lf 8121032807)) (node (lf 3490139) (lf 130854232637534) (lf 3490139) (lf 3490139))) (node (node (lf 5972959255) (lf 109956934729780) (lf 5972959255) (lf 5972959255)) (node (lf 13423403202) (lf 126450951569492) (lf 13423403202) (lf 13423403202)) (node (lf 679987) (lf 972874282441244680) (lf 679987) (lf 679987)) (lf 85769020735499)) (node (node (lf 2886000675) (lf 12885770304) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 16845832200) (lf 7449731143) (lf 7449731143)) (node (lf 2056381) (lf 6125057704176870785044) (lf 2056381) (lf 2056381)) (lf 1026932871938015243)) (node (node (lf 97318390243469) (lf 102261695610938) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101305051) (lf 1130522264463933472) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 828755800930730020) (lf 3375389) (lf 3375389)) (lf 1116978477548617756))) (node (node (node (lf 42334217805837) (lf 94565114232876) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115691389089) (lf 9150593976835685220424) (lf 106115691389089) (lf 106115691389089)) (node (lf 136355080093924) (lf 1130534361642156102) (lf 136355080093924) (lf 136355080093924)) (lf 3457383)) (node (node (lf 120409073868947) (lf 125351037141044) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933166948361) (lf 139646433312854) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 1071984262045827080) (lf 1728691) (lf 1728691)) (lf 105557411659787)) (node (node (lf 29140078338053) (lf 123158993305676) (lf 29140078338053) (lf 29140078338053)) (node (lf 119860928987282) (lf 1103478675124649996) (lf 119860928987282) (lf 119860928987282)) (node (lf 14093884496544902529118) (lf 7969786154746709934100) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 123152416636939)) (node (node (lf 1564839) (lf 900825484362317888) (lf 1564839) (lf 1564839)) (node (lf 6510338137) (lf 138001058676774) (lf 6510338137) (lf 6510338137)) (node (lf 3375413) (lf 828755801064947750) (lf 3375413) (lf 3375413)) (lf 11543150636))) (node (node (node (lf 139277) (lf 1116987273641803820) (lf 139277) (lf 139277)) (node (lf 13356277955) (lf 8486484170782192386124) (lf 13356277955) (lf 13356277955)) (node (lf 892973) (lf 792714901499052040) (lf 892973) (lf 892973)) (lf 3375481)) (node (node (lf 103914654638235) (lf 1035951066443415604) (lf 103914654638235) (lf 103914654638235)) (node (lf 58829979607107) (lf 9150612004428334268512) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791)) (lf 13690830859)) (node (node (lf 7046750217) (lf 15301640278) (lf 7046750217) (lf 7046750217)) (node (lf 5973401685) (lf 137998642167828) (lf 5973401685) (lf 5973401685)) (node (lf 1157564758855778496) (lf 972865486348091414) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 85767678754844)) (node (node (lf 12550824083) (lf 105560230494272) (lf 12550824083) (lf 12550824083)) (node (lf 57731139018789) (lf 1130507971483648042) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 7969786166841337839658) (lf 3408193) (lf 3408193)) (lf 109962706092076)))) (node (node (node (node (lf 1089541) (lf 8412580083304722071596) (lf 1089541) (lf 1089541)) (node (lf 9224227824150620029098) (lf 1144019866924957760) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407277777095) (lf 1103512762401538096) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 891820490707484740) (lf 3424597) (lf 3424597))) (node (node (lf 85771907383428) (lf 900825483422728244) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311429) (lf 139646433149012) (lf 125907840311429) (lf 125907840311429)) (node (lf 974965) (lf 101166075904008) (lf 974965) (lf 974965)) (lf 3473791)) (node (node (lf 1318945) (lf 126456320278586) (lf 1318945) (lf 1318945)) (node (lf 990904631520952460) (lf 137998641561608) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1040507) (lf 8781559983183671934988) (lf 1040507) (lf 1040507)) (lf 105558888153099)) (node (node (lf 24741897609229) (lf 15435907174) (lf 24741897609229) (lf 24741897609229)) (node (lf 16644776136) (lf 1130507970409906202) (lf 16644776136) (lf 16644776136)) (node (lf 3211535) (lf 828753601236353050) (lf 3211535) (lf 3211535)) (lf 900805693018800156))) (node (node (node (lf 319495) (lf 9150503889449974857772) (lf 319495) (lf 319495)) (node (lf 140200686117051) (lf 1144024264971288648) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047274569) (lf 1130514569895690302) (lf 7047274569) (lf 7047274569)) (node (lf 3408225) (lf 8560262135479863541828) (lf 3408225) (lf 3408225))) (node (node (lf 5972860937) (lf 109958276907060) (lf 5972860937) (lf 5972860937)) (node (lf 15436669122) (lf 1144050653250650196) (lf 15436669122) (lf 15436669122)) (node (lf 2007267) (lf 107764488110088) (lf 2007267) (lf 2007267)) (lf 11543085067)) (node (node (lf 11476967587) (lf 13422461000) (lf 11476967587) (lf 11476967587)) (node (lf 630857) (lf 134703462531080) (lf 630857) (lf 630857)) (node (lf 2105533) (lf 7969732111551181389844) (lf 2105533) (lf 2105533)) (lf 5772050443)) (node (node (lf 8707709976289488486564) (lf 1116994970223034426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101304989) (lf 1130494776941264932) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 8560081973902582349860) (lf 3522845) (lf 3522845)) (lf 9150566931048665137180))) (node (node (node (lf 112710479093893) (lf 981879283881033772) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115557171377) (lf 1035937872572366920) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030076604459) (lf 1103512765085892696) (lf 61030076604459) (lf 61030076604459)) (lf 3457387)) (node (node (lf 981886983818403986) (lf 119852807929908) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 119310502125765) (lf 9150593986731289870426) (lf 119310502125765) (lf 119310502125765)) (node (lf 958549) (lf 6493920523659648335884) (lf 958549) (lf 958549)) (lf 5771788299)) (node (node (lf 94569074278532) (lf 136353133035596) (lf 94569074278532) (lf 94569074278532)) (node (lf 12544308434414017740820) (lf 1103512759985618956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304358953151) (lf 882806691967041556) (lf 141304358953151) (lf 141304358953151)) (lf 125351439925259)) (node (node (lf 4362477613) (lf 900825485704495168) (lf 4362477613) (lf 4362477613)) (node (lf 140752589652184) (lf 1130511269750145062) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506485) (lf 855785095410728998) (lf 3506485) (lf 3506485)) (lf 918828887084269612))) (node (node (node (lf 401425) (lf 12885426228) (lf 401425) (lf 401425)) (node (lf 15235342531) (lf 8412724216084984234060) (lf 15235342531) (lf 15235342531)) (node (lf 15906676941) (lf 81370168852488) (lf 15906676941) (lf 15906676941)) (lf 3473785)) (node (node (lf 121506840682637) (lf 125351439925300) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233317385788735498) (lf 9371981940512506298464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13872496543863466164312) (lf 8781343810401557757964) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 15033171979)) (node (node (lf 7046832137) (lf 17046683734) (lf 7046832137) (lf 7046832137)) (node (lf 5973401673) (lf 137999849668630) (lf 5973401673) (lf 5973401673)) (node (lf 3227907) (lf 972867685371379734) (lf 3227907) (lf 3227907)) (lf 102265050841116)) (node (node (lf 11363716796102272647188) (lf 105560230510656) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 107598678076773038304034852) (lf 1130522265135022122) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522881) (lf 972878686393663536) (lf 3522881) (lf 3522881)) (lf 119858310889516))))) (node (node (node (node (node (lf 286739) (lf 136350985551916) (lf 286739) (lf 286739)) (node (lf 2031801) (lf 981890278997311552) (lf 2031801) (lf 2031801)) (node (lf 9003074085041039229092) (lf 138001058758704) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211591) (lf 7969876242132420296752) (lf 3211591) (lf 3211591))) (node (node (lf 12013707411) (lf 14630469684) (lf 12013707411) (lf 12013707411)) (node (lf 55530505183301) (lf 8486529206778466173004) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960551) (lf 96760244649992) (lf 7449960551) (lf 7449960551)) (lf 3375485)) (node (node (lf 8117414155484147122316) (lf 1144040757645852724) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14631395522) (lf 9150621013826612281444) (lf 14631395522) (lf 14631395522)) (node (lf 136905775456473) (lf 7453250294686092181516) (lf 136905775456473) (lf 136905775456473)) (lf 900822184887795723)) (node (node (lf 10994520700901422022666) (lf 136354072559706) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 66526426865737) (lf 138001460477974) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 101166881308694) (lf 3350935) (lf 3350935)) (lf 123155772080156))) (node (node (node (lf 2483134469) (lf 7527172396562072010796) (lf 2483134469) (lf 2483134469)) (node (lf 12953559227) (lf 8486421118188385828936) (lf 12953559227) (lf 12953559227)) (node (lf 9076870068535266394278) (lf 138001998348358) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408215) (lf 972886383511928902) (lf 3408215) (lf 3408215))) (node (node (lf 10470203524) (lf 1026926274868150324) (lf 10470203524) (lf 10470203524)) (node (lf 1026932878448541828) (lf 1117012562409111636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974931) (lf 101166210138120) (lf 974931) (lf 974931)) (lf 10469212171)) (node (node (lf 6510092321) (lf 112163071557696) (lf 6510092321) (lf 6510092321)) (node (lf 647239) (lf 137999715434504) (lf 647239) (lf 647239)) (node (lf 2056411) (lf 972858889278242836) (lf 2056411) (lf 2056411)) (lf 1144019866924613643)) (node (node (lf 11068532859376786292772) (lf 139654620758136) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12765696389844703002650) (lf 1130534358689366042) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227927) (lf 1044936279357980704) (lf 3227927) (lf 3227927)) (lf 1026906483659014172))) (node (node (node (lf 106507) (lf 1026915279752036396) (lf 106507) (lf 106507)) (node (lf 175926223028272) (lf 1144024264971305032) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032777) (lf 1130534361105285182) (lf 8121032777) (lf 8121032777)) (lf 3391845)) (node (node (lf 85231410240267290920763402) (lf 1008918473160097844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7047028807) (lf 1026943867054456918) (lf 7047028807) (lf 7047028807)) (node (lf 2023635) (lf 130854232637448) (lf 2023635) (lf 2023635)) (lf 1008900880973791243)) (node (node (lf 15235113123) (lf 126457259802696) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 134705744510984) (lf 5839167571) (lf 5839167571)) (node (lf 1941693) (lf 7969741118750436147220) (lf 1941693) (lf 1941693)) (lf 139646433132555)) (node (node (lf 1450155) (lf 9150593969139103825978) (lf 1450155) (lf 1450155)) (node (lf 69825498701911) (lf 1103509463061299236) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 972878685588357156) (lf 3195179) (lf 3195179)) (lf 1026906484061798428))) (node (node (node (lf 112161729912964) (lf 9150593961442522431532) (lf 112161729912964) (lf 112161729912964)) (node (lf 9445602264933595545760) (lf 1035940071327039564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941613) (lf 765688905285599240) (lf 1941613) (lf 1941613)) (lf 3408241)) (node (node (lf 10477894764999764770828) (lf 139646433148980) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 118760746303684) (lf 9150621008329054142554) (lf 118760746303684) (lf 118760746303684)) (node (lf 8523817079) (lf 7969660049559096819724) (lf 8523817079) (lf 8523817079)) (lf 136347495333899)) (node (node (lf 1324114368157466630) (lf 15301640276) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 52232641372183) (lf 1130496974890811412) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148555360443678910) (lf 1071957876316946452) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1144050653250650123)) (node (node (lf 12953460909) (lf 918839884214009920) (lf 12953460909) (lf 12953460909)) (node (lf 6913040483) (lf 134701315244070) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 101166210596902) (lf 3473723) (lf 3473723)) (lf 1026915279751774252)))) (node (node (node (node (lf 1204357) (lf 9150422824656682041388) (lf 1204357) (lf 1204357)) (node (lf 34638576050203) (lf 1008911876761583680) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 1103490772168654896) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 8560262124484747264048) (lf 3244363) (lf 3244363))) (node (node (lf 29139004465171) (lf 868404) (lf 29139004465171) (lf 29139004465171)) (node (lf 97926090784102505085681668) (lf 1144026463994724428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114718439) (lf 127550328324104) (lf 17114718439) (lf 17114718439)) (lf 3473789)) (node (node (lf 4228128799) (lf 105565599039546) (lf 4228128799) (lf 4228128799)) (node (lf 7315497029) (lf 1117019159479009382) (lf 7315497029) (lf 7315497029)) (node (lf 136904835801273) (lf 882806691430170636) (lf 136904835801273) (lf 136904835801273)) (lf 981886979388424203)) (node (node (lf 12550774955) (lf 15033253984) (lf 12550774955) (lf 12550774955)) (node (lf 6510288969) (lf 138004682096662) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 118759604551702) (lf 3178765) (lf 3178765)) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 9371846803936382615596) (lf 11074117765) (lf 11074117765)) (node (lf 12953559197) (lf 109956934828104) (lf 12953559197) (lf 12953559197)) (node (lf 7047274597) (lf 16845832286) (lf 7047274597) (lf 7047274597)) (node (lf 3391835) (lf 118759604600920) (lf 3391835) (lf 3391835))) (node (node (lf 1543675913) (lf 1144019866924613684) (lf 1543675913) (lf 1543675913)) (node (lf 98530627489893313900199942) (lf 1117015860944044116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007667) (lf 792726996127137800) (lf 1007667) (lf 1007667)) (lf 981870486713761803)) (node (node (lf 15033958561) (lf 123158187999296) (lf 15033958561) (lf 15033958561)) (node (lf 6375989323) (lf 134701985955848) (lf 6375989323) (lf 6375989323)) (node (lf 2105595) (lf 7453205263087864905748) (lf 2105595) (lf 2105595)) (lf 112155958018059)) (node (node (lf 97318390292645) (lf 8412634134196832010298) (lf 97318390292645) (lf 97318390292645)) (node (lf 1126020867820241050) (lf 1130500274231050272) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244315) (lf 828753601907441700) (lf 3244315) (lf 3244315)) (lf 1008892084881113116))) (node (node (node (lf 1155085) (lf 981879282807259180) (lf 1155085) (lf 1155085)) (node (lf 175926222913568) (lf 8412724213885960978504) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608659657) (lf 138001997611078) (lf 128108608659657) (lf 128108608659657)) (lf 3539301)) (node (node (lf 102814874558611) (lf 5772050484) (lf 102814874558611) (lf 102814874558611)) (node (lf 5973286981) (lf 1144039658134208598) (lf 5973286981) (lf 5973286981)) (node (lf 2056371) (lf 972886377069330440) (lf 2056371) (lf 2056371)) (lf 1144008871808172043)) (node (node (lf 3557138469) (lf 13690896460) (lf 3557138469) (lf 3557138469)) (node (lf 6107586579) (lf 1103473177566429196) (lf 6107586579) (lf 6107586579)) (node (lf 69826975227967) (lf 828755799856988180) (lf 69826975227967) (lf 69826975227967)) (lf 139646433148939)) (node (node (lf 1400999) (lf 1144016568390074426) (lf 1400999) (lf 1400999)) (node (lf 105785658228184424664121374) (lf 1130496976098770982) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440941) (lf 7969849213937586257956) (lf 3440941) (lf 3440941)) (lf 1116978477548781596))) (node (node (node (lf 1140957193) (lf 9150611975841031946284) (lf 1140957193) (lf 1140957193)) (node (lf 4765294659) (lf 981896874993303628) (lf 4765294659) (lf 4765294659)) (node (lf 7315742765) (lf 720657306387382280) (lf 7315742765) (lf 7315742765)) (lf 3359091)) (node (node (lf 1279039888305586188) (lf 1117012562409111604) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1663051) (lf 9372063002007264231514) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 765688905285681164) (lf 8523800663) (lf 8523800663)) (lf 13422362631)) (node (node (lf 7046750245) (lf 17046683732) (lf 7046750245) (lf 7046750245)) (node (lf 53332287348821) (lf 138001058529300) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018081) (lf 8560262109091584475156) (lf 17249018081) (lf 17249018081)) (lf 9150359765465805717532)) (node (node (lf 3557187619) (lf 981890277923520576) (lf 3557187619) (lf 3557187619)) (node (lf 15369789635) (lf 1130534359494672422) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 7969885243834116915238) (lf 3277119) (lf 3277119)) (lf 1144008871808237612)))) (node (node (node (node (lf 1597587) (lf 864785692227010604) (lf 1597587) (lf 1597587)) (node (lf 11585104749883086422042) (lf 9150620994035402981440) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029808136231) (lf 138000521216048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 891817192172601406) (lf 3342673) (lf 3342673))) (node (node (lf 5704687637) (lf 1008908577555300404) (lf 5704687637) (lf 5704687637)) (node (lf 125907840344261) (lf 126450683002964) (lf 125907840344261) (lf 125907840344261)) (node (lf 909361) (lf 747687700647411720) (lf 909361) (lf 909361)) (lf 3383707)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (node (lf 121509793800333) (lf 16845283422) (lf 121509793800333) (lf 121509793800333)) (node (lf 9187586568371679461560) (lf 1071957875780075532) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1144016568389681163)) (node (node (lf 1417261) (lf 15301689444) (lf 1417261) (lf 1417261)) (node (lf 136354476007624) (lf 1130496975293464602) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 1044953867785797654) (lf 3293453) (lf 3293453)) (lf 8043645193033766928412))) (node (node (node (lf 13221798021) (lf 8265060173910305767468) (lf 13221798021) (lf 13221798021)) (node (lf 1432179870104240158) (lf 1035937872303784008) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 7047274569) (lf 138004682702958) (lf 7047274569) (lf 7047274569)) (node (lf 3277151) (lf 1071984267011932264) (lf 3277151) (lf 3277151))) (node (node (lf 5972877321) (lf 981894675969933364) (lf 5972877321) (lf 5972877321)) (node (lf 126457260597442) (lf 1144040757645852756) (lf 126457260597442) (lf 126457260597442)) (node (lf 111830139851395718072385586) (lf 1044931877552914440) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116978477548142603)) (node (node (lf 3422904355) (lf 136352327729216) (lf 3422904355) (lf 3422904355)) (node (lf 7449862223) (lf 138001460477960) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 6272631656766815633428) (lf 2105589) (lf 2105589)) (lf 112157300195339)) (node (node (lf 130304007577741) (lf 1116994970223018042) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853197) (lf 137999447474208) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 7969759141945038684196) (lf 3440925) (lf 3440925)) (lf 8265123215508996046876))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641639980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 141300197744825) (lf 1026930673317609544) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108541542600) (lf 138002266046538) (lf 128108541542600) (lf 128108541542600)) (lf 3359083)) (node (node (lf 102265051635858) (lf 7114227764) (lf 102265051635858) (lf 102265051635858)) (node (lf 7047159881) (lf 1144050653250650198) (lf 7047159881) (lf 7047159881)) (node (lf 9224480056518695862450) (lf 666609712141336588) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 109955995041803)) (node (node (lf 55528894341157) (lf 125358016593996) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933972254741) (lf 1130500272888872972) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902529086) (lf 792714904586289172) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1117015860944044039)) (node (node (lf 1958055) (lf 8043681241621995257920) (lf 1958055) (lf 1958055)) (node (lf 6510338081) (lf 1103486373450989606) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 828759099599880230) (lf 3391797) (lf 3391797)) (lf 837764092583641132))) (node (node (node (lf 2214731785) (lf 1144008871808679980) (lf 2214731785) (lf 2214731785)) (node (lf 13624713411) (lf 981896876067078220) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 101165002031112) (lf 7315693645) (lf 7315693645)) (lf 3408249)) (node (node (lf 86322065875085) (lf 123152416636980) (lf 86322065875085) (lf 86322065875085)) (node (lf 99739700883462732043010058) (lf 9371972933313251541088) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114783975) (lf 7010456379322219577356) (lf 17114783975) (lf 17114783975)) (lf 688139)) (node (node (lf 3288637449) (lf 15435874390) (lf 3288637449) (lf 3288637449)) (node (lf 66526963769431) (lf 1130534358286712852) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 765702099425329174) (lf 3162371) (lf 3162371)) (lf 981870486713958428)) (node (node (lf 102266595197074) (lf 1116998268757901376) (lf 102266595197074) (lf 102266595197074)) (node (lf 107598678076773038304280644) (lf 1130511270018580522) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 855785096081817648) (lf 3440961) (lf 3440961)) (lf 112161729380396)))) (node (node (node (node (lf 872488965) (lf 8486367059599694495788) (lf 872488965) (lf 872488965)) (node (lf 9224227824150620029082) (lf 9372062987713613070400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407277777063) (lf 1130534360165761072) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473749) (lf 909834889216999492) (lf 3473749) (lf 3473749))) (node (node (lf 85771907383428) (lf 918839882200645684) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026932878649893058) (lf 1008926169741606996) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 958563) (lf 972867685371379720) (lf 958563) (lf 958563)) (lf 3506559)) (node (node (lf 4362346525) (lf 12483117114) (lf 4362346525) (lf 4362346525)) (node (lf 1062962225558880396) (lf 16844505096) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007723) (lf 720657306387398676) (lf 1007723) (lf 1007723)) (lf 1008911876090232843)) (node (node (lf 26941055082509) (lf 136354877866086) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 1130511268944838682) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 7969732118148251156512) (lf 3244303) (lf 3244303)) (lf 900805693153017884))) (node (node (node (lf 581639) (lf 9371864818334892130348) (lf 581639) (lf 581639)) (node (lf 17114341567) (lf 1008916274136924232) (lf 17114341567) (lf 17114341567)) (node (lf 8121032805) (lf 1130522266477199422) (lf 8121032805) (lf 8121032805)) (node (lf 3440993) (lf 8781623064364780814404) (lf 3440993) (lf 3440993))) (node (node (lf 5972959241) (lf 1144024264971190324) (lf 5972959241) (lf 5972959241)) (node (lf 1646665) (lf 1008926169741606998) (lf 1646665) (lf 1646665)) (node (lf 2007251) (lf 108863999754248) (lf 2007251) (lf 2007251)) (lf 837764092583575563)) (node (node (lf 12013838499) (lf 13422477384) (lf 12013838499) (lf 12013838499)) (node (lf 794701) (lf 138001997414408) (lf 794701) (lf 794701)) (node (lf 2007277) (lf 738671709057744916) (lf 2007277) (lf 2007277)) (lf 125351037141003)) (node (node (lf 8707655931444491223180) (lf 1144016568389910586) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832738461) (lf 1103478676735262756) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 8781442902787499622436) (lf 3227943) (lf 3227943)) (lf 8412724189696705167388))) (node (node (node (lf 112711552835717) (lf 9150566939844758159404) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115557171361) (lf 9371981927318366765128) (lf 106115557171361) (lf 106115557171361)) (node (lf 109412288176133265261609034) (lf 138004682096734) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506539)) (node (node (lf 119859250946194) (lf 123151745466420) (lf 119859250946194) (lf 119859250946194)) (node (lf 128106595147973) (lf 9371954915616207143002) (lf 128106595147973) (lf 128106595147973)) (node (lf 958517) (lf 7010429357724455305228) (lf 958517) (lf 958517)) (lf 119852807651339)) (node (node (lf 125355869642914) (lf 139651667968076) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544308436063486509076) (lf 1130488178797658132) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1153061709118619886) (lf 891813891221798932) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 1144039658134208523)) (node (node (lf 401453) (lf 9371846814931498893376) (lf 401453) (lf 401453)) (node (lf 123709823844512) (lf 1103490771497566246) (lf 123709823844512) (lf 123709823844512)) (node (lf 3522869) (lf 882806693175001126) (lf 3522869) (lf 3522869)) (lf 94563637559340))) (node (node (node (lf 1204243) (lf 13422362676) (lf 1204243) (lf 1204243)) (node (lf 14161633475) (lf 8486511192379956658252) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 1044916484389896200) (lf 15906676909) (lf 15906676909)) (lf 3506553)) (node (node (lf 103914386137229) (lf 1117018059967332404) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410282221763) (lf 1117015860944126048) (lf 120410282221763) (lf 120410282221763)) (node (lf 1693419988264583272) (lf 828752500785184780) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 15435874315)) (node (node (lf 1333122667527831560) (lf 123159932829786) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 8120901719) (lf 138000118136854) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 1044925280483049494) (lf 3252619) (lf 3252619)) (lf 109961632350236)) (node (node (lf 1387172460461588500) (lf 1116998268757917760) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 128108474425541) (lf 138000118562858) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 101166881685552) (lf 3547567) (lf 3547567)) (lf 123156845821996))))) (node (node (node (node (node (lf 548883) (lf 139649520484396) (lf 548883) (lf 548883)) (node (lf 16644571321) (lf 9150566950839874437184) (lf 16644571321) (lf 16644571321)) (node (lf 9003056068993060733092) (lf 1130507971886301232) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227975) (lf 7969885249331675054128) (lf 3227975) (lf 3227975))) (node (node (lf 14161191059) (lf 15033172020) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 1026932872340865100) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523735147) (lf 12348211208) (lf 8523735147) (lf 8523735147)) (lf 3391869)) (node (node (lf 8117414157133615890572) (lf 136347495776308) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1679437) (lf 9371981942711529554020) (lf 1679437) (lf 1679437)) (node (lf 136905775456441) (lf 7969759128750899150860) (lf 136905775456441) (lf 136905775456441)) (lf 918836583665713163)) (node (node (lf 10994736873683535806474) (lf 139652607492186) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5973385289) (lf 138002265882646) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 972874282441244694) (lf 3482023) (lf 3482023)) (lf 125354795368476))) (node (node (node (lf 4630618117) (lf 900814489246040108) (lf 4630618117) (lf 4630618117)) (node (lf 12685107373) (lf 918844282260521032) (lf 12685107373) (lf 12685107373)) (node (lf 9076843046387410583718) (lf 134704671424600) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424599) (lf 108863999950918) (lf 3424599) (lf 3424599))) (node (node (lf 5838725143) (lf 1035933474257109044) (lf 5838725143) (lf 5838725143)) (node (lf 1026932878649892996) (lf 1144034160575987796) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 974899) (lf 882796790993436680) (lf 974899) (lf 974899)) (lf 864776894657298443)) (node (node (lf 123708011454621) (lf 12885590080) (lf 123708011454621) (lf 123708011454621)) (node (lf 778319) (lf 134701314785288) (lf 778319) (lf 778319)) (node (lf 2056379) (lf 6493947549655459119124) (lf 2056379) (lf 2056379)) (lf 109956800512011)) (node (node (lf 11068532859376786292748) (lf 864793390150582330) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12765696389844702937114) (lf 1130493677161185312) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3408153) (lf 7453367399271520305184) (lf 3408153) (lf 3408153)) (lf 85769021194268))) (node (node (node (lf 221195) (lf 94565114216492) (lf 221195) (lf 221195)) (node (lf 175926223028256) (lf 981894677043822664) (lf 175926223028256) (lf 175926223028256)) (node (lf 991337) (lf 1103512763743715396) (lf 991337) (lf 991337)) (lf 3424613)) (node (node (lf 85232590831888008332066826) (lf 112157300195380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4899528713) (lf 123152416637014) (lf 4899528713) (lf 4899528713)) (node (lf 2023603) (lf 891820483057057800) (lf 2023603) (lf 2023603)) (lf 1026915279751708683)) (node (node (lf 8338730055520019054755) (lf 13422641224) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 138004279394312) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 747678908312502292) (lf 1810621) (lf 1810621)) (lf 123151745466379)) (node (node (lf 1450151) (lf 9150611983537613340730) (lf 1450151) (lf 1450151)) (node (lf 69825364451415) (lf 1103512761596231716) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 101166076379172) (lf 3309867) (lf 3309867)) (lf 9371972895929856196636))) (node (node (node (lf 112161730035853) (lf 9371954890327439704108) (lf 112161730035853) (lf 112161730035853)) (node (lf 9445602264933595480224) (lf 112157300260940) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 893035) (lf 792710503452475400) (lf 893035) (lf 893035)) (lf 3441009)) (node (node (lf 1279039888305635348) (lf 1008926169741606964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 127556839325892) (lf 9371981937213971415130) (lf 127556839325892) (lf 127556839325892)) (node (lf 8121147495) (lf 8559955859918876213260) (lf 8121147495) (lf 8121147495)) (lf 139646432870411)) (node (node (lf 15436406946) (lf 15435874388) (lf 15436406946) (lf 15436406946)) (node (lf 103367511432038939215151174) (lf 1103478675661520916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249067257) (lf 7453367392674450538516) (lf 17249067257) (lf 17249067257)) (lf 774704901304713244)) (node (node (lf 12886352044) (lf 9150503900445091135552) (lf 12886352044) (lf 12886352044)) (node (lf 7181475939) (lf 137999850127398) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 1044936279760633894) (lf 3506491) (lf 3506491)) (lf 1035922479140732972)))) (node (node (node (node (lf 1335429) (lf 7379562415175108132908) (lf 1335429) (lf 1335429)) (node (lf 11585104751532957909034) (lf 9150593972437638709312) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029942616135) (lf 1130512369932877872) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 8781623053369664536624) (lf 3457357) (lf 3457357))) (node (node (lf 46732801122323) (lf 16643981364) (lf 46732801122323) (lf 46732801122323)) (node (lf 97926681079912863791333380) (lf 9372062994310682837068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17047609574) (lf 738678302235164680) (lf 17047609574) (lf 17047609574)) (lf 3506557)) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (node (lf 5167947789) (lf 9372063008604333998182) (lf 5167947789) (lf 5167947789)) (node (lf 9445854497302812360920) (lf 891813890684928012) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1026922976333217803)) (node (node (lf 102815948431523) (lf 136354475212896) (lf 102815948431523) (lf 102815948431523)) (node (lf 8120967257) (lf 1130491477735243802) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 12348801046) (lf 3195149) (lf 3195149)) (lf 9150422815860589019164))) (node (node (node (lf 13221601413) (lf 918828887621337132) (lf 13221601413) (lf 13221601413)) (node (lf 12684992669) (lf 981894675970031688) (lf 12684992669) (lf 12684992669)) (node (lf 66527500755045) (lf 134705745166440) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 1044953873154637912) (lf 3440987) (lf 3440987))) (node (node (lf 5972877333) (lf 918844280247222324) (lf 5972877333) (lf 5972877333)) (node (lf 98531217785703672605851654) (lf 1144037459110920276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811091) (lf 101166881308680) (lf 811091) (lf 811091)) (lf 1008892084880637963)) (node (node (lf 123158188531868) (lf 125357211287616) (lf 123158188531868) (lf 123158188531868)) (node (lf 7449731147) (lf 138000520839176) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 7969714097152671875092) (lf 2056429) (lf 2056429)) (lf 981896874993221643)) (node (node (lf 97318390292621) (lf 9150503897146556252218) (lf 97318390292621) (lf 97318390292621)) (node (lf 1126020867820175514) (lf 134702523744288) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3277083) (lf 7969741127546529169444) (lf 3277083) (lf 3277083)) (lf 1026906483659030556))) (node (node (node (lf 42333143965709) (lf 1026915279752052780) (lf 42333143965709) (lf 42333143965709)) (node (lf 106115691421881) (lf 8486511190180933402696) (lf 106115691421881) (lf 106115691421881)) (node (lf 136904835915977) (lf 1103509465343000646) (lf 136904835915977) (lf 136904835915977)) (lf 3408231)) (node (node (lf 120407060603027) (lf 119852807913524) (lf 120407060603027) (lf 120407060603027)) (node (lf 7047028805) (lf 126450951569494) (lf 7047028805) (lf 7047028805)) (node (lf 1859795) (lf 1044943972181000200) (lf 1859795) (lf 1859795)) (lf 425995)) (node (node (lf 6778363941) (lf 13690912844) (lf 6778363941) (lf 6778363941)) (node (lf 14698569923) (lf 1130494775330652172) (lf 14698569923) (lf 14698569923)) (node (lf 69826975096895) (lf 828759098391920660) (lf 69826975096895) (lf 69826975096895)) (lf 1117012562409111563)) (node (node (lf 1564843) (lf 9372062984415078187066) (lf 1564843) (lf 1564843)) (node (lf 105785658223678075989245982) (lf 1103478676869480486) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457325) (lf 972867685774458916) (lf 3457325) (lf 3457325)) (lf 1144000075715657756))) (node (node (node (lf 2214731789) (lf 9371972904725949218860) (lf 2214731789) (lf 2214731789)) (node (lf 5033730115) (lf 1008918473160179788) (lf 5033730115) (lf 5033730115)) (node (lf 893029) (lf 738671705165299720) (lf 893029) (lf 893029)) (lf 3391859)) (node (node (lf 88521223397525) (lf 1144034160575987764) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979623499) (lf 8486529217773582450784) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 792710503452557324) (lf 7986798679) (lf 7986798679)) (lf 13422362635)) (node (node (lf 3288653833) (lf 14630469718) (lf 3288653833) (lf 3288653833)) (node (lf 48934106603593) (lf 1130507970007253012) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018049) (lf 738678302235164694) (lf 17249018049) (lf 17249018049)) (lf 10469408796)) (node (node (lf 3557187603) (lf 1008911876090396736) (lf 3557187603) (lf 3557187603)) (node (lf 15369789603) (lf 1130500274902138922) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 972868785286086694) (lf 3350935) (lf 3350935)) (lf 102266124582956)))) (node (node (node (node (lf 1597603) (lf 8043645201829859950636) (lf 1597603) (lf 1597603)) (node (lf 105015911276699) (lf 9371981922920320254016) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118798918) (lf 1103509463866605616) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 972881985465417790) (lf 3375445) (lf 3375445))) (node (node (lf 46732801187861) (lf 1116994970222805044) (lf 46732801187861) (lf 46732801187861)) (node (lf 112713432342661) (lf 7114244180) (lf 112713432342661) (lf 112713432342661)) (node (lf 860209) (lf 765702099425329160) (lf 860209) (lf 860209)) (lf 3408255)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (node (lf 130305886822541) (lf 134699569741832) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445854496202495295672) (lf 7453340366678639755276) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 918839882200645643)) (node (node (lf 26941055131685) (lf 136354743648356) (lf 26941055131685) (lf 26941055131685)) (node (lf 15034163400) (lf 1130500273828397082) (lf 15034163400) (lf 15034163400)) (node (lf 3326221) (lf 1071984262045827094) (lf 3326221) (lf 3326221)) (lf 864776897476165660))) (node (node (node (lf 73735) (lf 8412634126500250615852) (lf 73735) (lf 73735)) (node (lf 11732696719620923932702) (lf 109958277005384) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 860263) (lf 1130511271360757822) (lf 860263) (lf 860263)) (node (lf 3318163) (lf 7969885260326791331908) (lf 3318163) (lf 3318163))) (node (node (lf 2214764553) (lf 1008916274136809524) (lf 2214764553) (lf 2214764553)) (node (lf 126457260597442) (lf 136347495776340) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023669) (lf 1071953475719790600) (lf 2023669) (lf 2023669)) (lf 1144000075715018763)) (node (node (lf 6644129827) (lf 139650862661696) (lf 6644129827) (lf 6644129827)) (node (lf 647245) (lf 134703328296968) (lf 647245) (lf 647245)) (node (lf 2105581) (lf 6493992585651732906004) (lf 2105581) (lf 2105581)) (lf 1117004865827602439)) (node (node (lf 130303739076749) (lf 1144016568389894202) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832853149) (lf 1130534359092019232) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 828759099465662500) (lf 3473693) (lf 3473693)) (lf 8412697168098940895260))) (node (node (node (lf 81000833945388945089052676) (lf 1144008871808516140) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106115691323553) (lf 9150611991234194735176) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080093896) (lf 1130534361910591562) (lf 136355080093896) (lf 136355080093896)) (lf 3391851)) (node (node (lf 119857237680274) (lf 136347495596084) (lf 119857237680274) (lf 119857237680274)) (node (lf 5973286921) (lf 8412724223781565628506) (lf 5973286921) (lf 5973286921)) (node (lf 991349) (lf 6124985642184786214924) (lf 991349) (lf 991349)) (lf 112155286732811)) (node (node (lf 125905692565667) (lf 126457528238156) (lf 125905692565667) (lf 125905692565667)) (node (lf 12544308436063486623812) (lf 134702523580428) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14093884496544902398014) (lf 8560081965106489327636) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1117015860944044043)) (node (node (lf 1958079) (lf 8265042170506912530496) (lf 1958079) (lf 1958079)) (node (lf 1585320401457315872) (lf 1130507971215212582) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 7969786164642314584102) (lf 3424565) (lf 3424565)) (lf 864785690750517292))) (node (node (node (lf 3288473609) (lf 9372062976718496792620) (lf 3288473609) (lf 3288473609)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 882786895388639240) (lf 7315693613) (lf 7315693613)) (lf 3424633)) (node (node (lf 88521223348365) (lf 1117015860944044084) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291179273090748661770) (lf 1035951066711900256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654621749478) (lf 7453178237092054122508) (lf 139654621749478) (lf 139654621749478)) (lf 704523)) (node (node (lf 7046832165) (lf 868438) (lf 7046832165) (lf 7046832165)) (node (lf 6510288983) (lf 137999044263958) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 792723697592205334) (lf 3187075) (lf 3187075)) (lf 1026906483658752028)) (node (node (lf 1387172460461703204) (lf 1144019866924777536) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 107598678076773038304280612) (lf 1130512369530224682) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 882806693846089776) (lf 3473729) (lf 3473729)) (lf 11543412780)))) (node (node (node (node (lf 1409359877) (lf 864785693569187884) (lf 1409359877) (lf 1409359877)) (node (lf 9224227824150619963546) (lf 918844280784126024) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108608413863) (lf 138001461477438) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 972885284000301124) (lf 3490133) (lf 3490133))) (node (node (lf 10470203538) (lf 105558753935412) (lf 10470203538) (lf 10470203538)) (node (lf 918844288368394372) (lf 1026940568519524436) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 958547) (lf 1044925280483049480) (lf 958547) (lf 958547)) (lf 3539327)) (node (node (lf 6509830173) (lf 136351925076026) (lf 6509830173) (lf 6509830173)) (node (lf 1062970472097464460) (lf 137999044263944) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007707) (lf 738671705165316116) (lf 1007707) (lf 1007707)) (lf 1026926274868150283)) (node (node (lf 59926672416781) (lf 139653412798566) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232909840411) (lf 1130512368456482842) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 8560027928508030550048) (lf 3260687) (lf 3260687)) (lf 8412616103305648078876))) (node (node (node (lf 73733) (lf 94563772039212) (lf 73733) (lf 73733)) (node (lf 17114325179) (lf 1026930672914841672) (lf 17114325179) (lf 17114325179)) (node (lf 7047258185) (lf 138001460740158) (lf 7047258185) (lf 7047258185)) (node (lf 3490145) (lf 8560262136579375169606) (lf 3490145) (lf 3490145))) (node (node (lf 1261056276323008520) (lf 112155823800372) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4899528773) (lf 1026940568519524438) (lf 4899528773) (lf 4899528773)) (node (lf 2007219) (lf 118759604551688) (lf 2007219) (lf 2007219)) (lf 918828887084204043)) (node (node (lf 15235063971) (lf 119860189937736) (lf 15235063971) (lf 15235063971)) (node (lf 630801) (lf 138002265882632) (lf 630801) (lf 630801)) (node (lf 2007261) (lf 8560027921910960783380) (lf 2007261) (lf 2007261)) (lf 7114227723)) (node (node (lf 8707709976289488486540) (lf 8265123232001670463546) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332690034775) (lf 134702523777060) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 855785095276511268) (lf 3309863) (lf 3309863)) (lf 1008892085552283676))) (node (node (node (lf 112711552966797) (lf 8412724198492798189612) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288670369) (lf 1144024264971468872) (lf 106115288670369) (lf 106115288670369)) (node (lf 109412288176133265261609002) (lf 1103512766159634536) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539307)) (node (node (lf 1286173) (lf 125351037157428) (lf 1286173) (lf 1286173)) (node (lf 128107668906183) (lf 1026940568922259546) (lf 128107668906183) (lf 128107668906183)) (node (lf 2040053) (lf 7231790286609372577804) (lf 2040053) (lf 2040053)) (lf 123151745187851)) (node (node (lf 125355399856260) (lf 704596) (lf 125355399856260) (lf 125355399856260)) (node (lf 52232775721031) (lf 1130491477332590612) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445881521099734106302) (lf 972878684514615316) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1144040757645852683)) (node (node (lf 4362477613) (lf 918839882871832640) (lf 4362477613) (lf 4362477613)) (node (lf 140752589652128) (lf 1130512369261789222) (lf 140752589652128) (lf 140752589652128)) (node (lf 3359035) (lf 891813892429758502) (lf 3359035) (lf 3359035)) (lf 94563771777068))) (node (node (node (lf 1812111379) (lf 13690830900) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 1008918473831350348) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 87963077885960) (lf 15906480301) (lf 15906480301)) (lf 3539321)) (node (node (lf 121506572181645) (lf 1144039658134208564) (lf 121506572181645) (lf 121506572181645)) (node (lf 13691871426) (lf 1144037459111002208) (lf 13691871426) (lf 13691871426)) (node (lf 1693419988264583256) (lf 7969732107153134878732) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 868363)) (node (node (lf 1400875) (lf 125358956118106) (lf 1400875) (lf 1400875)) (node (lf 53332287332425) (lf 138000520839190) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 101166210138134) (lf 3260675) (lf 3260675)) (lf 10469670940)) (node (node (lf 1573049) (lf 1144019866924793920) (lf 1573049) (lf 1573049)) (node (lf 130307766132933) (lf 1130534359763107882) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 1044936280431722544) (lf 3178821) (lf 3178821)) (lf 125355869110316))))))
set_option maxRecDepth 524288 in
private def p24884 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f26292892a97572ffc0d68bc88e8f14c4296804900962eac5fb836507be0f543a340f5803a007c5a780f516c52ec616082ae974f0cd47624b998a4a148c2938987046624525c1c6610bd913e65d581ad174d01062238043008200fc5e9816f02d613e45e08c05186206b45f881c9183e2e0c0998037015a02d40588b6d18562ec46118b9901de3b2a611c1150092149c040820d121e0b8416f8c23184a09b41928637801601ac76685788b8f18dc2e34f179e2e2e920d6c13b03593c5e1068bfe8c0719c43014bd397a613e627c82048c1318240354f15805a06c4789c13b02b53c462cd806a9d9f08340358ecf01893c265f7820d180d06b629381ad032517c658985f09dd308340c24e9986920efc1d24c3d877e2bd2616c04903092ed626b8f14976707240dd4b8f9d72020c0834b7983b6093230ac233048917be34b85e18d1217822cbc6150bde165a5bbc031014116562e386370b29177e0d98ee8821719dc2fa40db81b6042c2ef8f1301562dca2efc523134614944c1811b0bbe2e2a5aecb8b0aa22e324d3c4fd0ce714ac33a86890d0d170e33585c2821719cc29289830a46268c06d810b1e12269c2938b7716ba0364093898d07822dca5bbc10b16f23c244d380ad16ee14944c185231346149c06c8127131a0f045c54b798216148c4d1852513063c244d38527163e0364093898d07822d0a5afc09712d119ce06d8b5f16f202b459040db8a4a148c29386730106036c0778b8f185a02c45d98bb4985b2d0c29285231767268c4c185df8782177c4c64b8f9e262e2a5c4c6610b3d2c4e5898b79017a2c72589c0b501662c822f8cb89176602c45a045df8a6214b41ef44ff89ae0d1c1c484fe8b13162430f44b99d320f5a085c527123a146425c81490216223225cc4b90be2177c0e7893304a214cc28c852f0376223440184dd03d605345c746738a4a260c29189a31e222e8a2efcf13185912e660f888d16262e1429189a30972132428c852f03d608442ef86950ba619cc0fb81f9029205444ca840508563c544d0850d015e30f278ac4e509f916962d28bd08c5b1a5c344862c9e2714944c1852313463c461e389768be3146444681eb0422177c34a85f11e1f078412246778cf219da2d0c5a100d53c3631486410d39186634486189e1713740f581f89e13090c2938f091239269e29389a71e13148c4d182331265155e27683c50aad3c1e0f581f69e0b149c0c980131d7103d62928527010603d406d4f03972a116c5d04e6d9cda2c7a5ddc17517753c060418eb8821713740854eff83ae1692085c1eb171d04260858b7702122de25fbc52517f23a345fb4efd826610540b24efb80ee01c458c4ef982d205bc5924ef78a4a2cfc7468b3c8b4b125476140a9807201ac2d280a89deb01ec0354b8f83ee3aa4108410f8d2a177a085c10b021e2e3a625cbe1082a312a779c6830b1d3bc62928b93174210547468b9e9cbf12d42958e5f0cd93bbe2c585569ddb39343214eeb890a2baa774c02d00c13b9e34185c481c30424070806b00ae18262cc86810b19168e197833318951616304806b0b0a168a2bec57d1dcb16740354ee38ce2181a770c03b007a2f7a5d6ced117593b7e292832f06663b766088e8d181d3b6e7468c4c8b4b1694338859c9db3116c5c34ed7808e01245ca4ec781ee3b1a2d7c6610b5d3b560a88ac49da7149c291825104813b460788eca8aef0c9401e811300d616642ce85770afa184c3038343077e0ab2767c5ab1d9b1a0c2cd4ecb8a4e149406c4ec98a6614b429385230482195e0e482688b7f1a5c2c1c6890cad058e2df806b0b0616820aec15d001e058a763c02b00c13b162928331065a314c7468c569d87074c0e48bed183a05bc5a54ec182de3072334c4990b0f161c3344e4f9c9e13ea75fc273056d3af6008801702b53aee27586938aaa162e349858b0d0b1a142954eb98a4e149406e4ea99d52177a33ec1410286135227fc3590c3e13fc2c4c5890cf93ade08f83d69d6b030c07345d58d121752759c4db068a0d62758c4ef05560d9a757c5f9048d18f61eb84db068a18f430d83589d5b0494123463b8c321a2431d4eab8a36155a754c6950ba539ee0fc85d78a5639ec2eb4ea789ae13fa752c5b50c3719e430d4ea38a4613c42af4ea18c2e18ae34a862a8c471a543114e9f8b6a3a7633c85d69ccf132425d8e669d3708b42a44e998cee19e431e4e978ace144274ac00d002a0a7a749c13d02763a22748c21d039e3a22747c23b04393a3613b83049d173a0c1628ccc8a2f15b428b409b8136004c0af42218a4e089c1104e898a4e08822f5c6810bd53a1e291856b1d0b08ac2a44e8385aa0b0c6674e8188de39fe26c83fb1cfb14ac3238e7b8cf21a2a73cc13d027e135273bc4f30a2939d600a80a29ce70ee41904e7189be145a737c4df09e2144a736cb3f073e2d0a735c52b048a1a1c34485f29cd30ef411785489ccf08b4732c3bd0a91398e28f82ef08d60e8c730c52b0c56397e34a86849cbb147c23582ef08c1396e26b84fd07ee19d4322c6890c89396628f84791caf069472ac52b0b9e19ac34644bd899612f423f8e5387721522728c51f05de0ea2727c6731c9b1a543494e4b89ae13a41be84fe9c93135c27f84a703ed391e28f83bf06920e8a722c1df08e6069227dc4d709f5390e19d83411501) (q (ReplayFast.packedGroup 6 0x10417a43cf8316123a0c4c0070012149426484c10a460aa42f6818903a63b0c21484950a9a2f420c4c1890bda1f2c0e68009000e0f3a3e5c0070bda00243e589c1892a13e23e5c2a90982132421485250a46301c5e88c1d182a154420a8ae68bdb075c0ea8189008e00dc2f6806b0b361a0c2d585c50f9615f4106816f17ad1f2e0238037000e01ac2cd86830b5605fc0048f09019602045bf45ed8bda074458a45ed800e07445f743cf8542011c01b806b0b361a0c2d585c5079e15f410685bd892a1f2a2bec009008e032c00281dd03090a8629285230a4e3c241508c1c8aef30541b28b7e89f305bc5f643cf9d8a2ffa063c325018d04d603581350b35001e0e3800685630f1456042a19382121c4e141898222044c61f40078392001a020c5230a4a292c26484c104d60aec212844f00822bb209ac6830c15032601b82c70561001e0048047006e14941e780c7000e30fc5eb8c3902263a3461d81cb0f9601ac2cd86830b56182c1508ba6818f1494193832317e1001e1e780090a4a148c29381cb1756001c5f38bed0aa2270c106857c800f14947468047022200dc035859b0d06182c00485230a4e001c06380c9041a270c2bb8111008e00242cd86830b5604d2064c59f0cc218d42cd86830c160444004804713920622063c2bd04d60aca003c5251d1a166c341860b0b56044400480470a46149c00380c7041a270c06480df09f215de09b89cc89f315dc2de8c34818f14942cf86610c6a166c341860b022200240238523031217b42a883cd14960f4c0e28bf717f60bd416d830917e9001e2cd86830b5604440048047000e032c063816b041a037c5e081890b7a13e25d5c525099213042918c4d18a610a42a88eeb15cd2e9e09b81c517e50a862928e8d1876002402385310a5e09ac003826f018e30dc0b9816b01be31045e182dd080200d42ef831f054127362a88c54939317b42a883cd06720bd40e28bf68bdb07145fe45bd84be04a227cc5310a4a148c29683df09f2047c56e85a5890e2b621e7c0090a4a132426085230552072c21483cf17ae15343e543cf83960c940048047018200dc088806b0b36167c34186610b5618d40e283ce8afb07145e645778a5a14c41ef80090a4a149c62e8bb703120f5460242b185520ab4158826b04e20bec6258c568a9b1054573848715c50bee2928304846f1254607419385a20d0a0c5c16f02e6307a0c4cbff039a2fb40b58baa801315dc0c48009032608dc61f818b05f508de03c80470222317411b8495182908de2928e8d18ba3134199803700d6167433885bd038e317462680371dfa2f9a0c9c18917fa073411b400980f2062462a8009187e064c17dc1d317cd064e0c4818b8392064a004c577031231741978047006e0444035859b0d0616ac2e2860b031607340048bfc831715dc0c48c5d065e011c088803700d6166c34185c517ce0bec5fe845b041a04cc0c542fb831208de5f381c5032705bc60a4189831215dc5e9854d03261f2c11b81d3092a301a11bc1c70a99064e0898047041a01e40e38ba7006e01ac0c985990b3a154434086710c26181c2918527139a14947468ba7006e121424a8c0f058e30ac158826b077e0bec1814193974e00dc035859f0cc217b42ce86710c0e166434086130a4a3a346298c1d0326078411b454d80f215dc5e9818913921f2c292830504ea09ac7468ba70226011c01b806b0b3a19c43038bb1039215342be84150b492ec62bb87cb006e30945eb8bb1186d2726292830504ea09ac7468ba70226011c01b820d13922d7603c806a9393130426484290226148c29389c90b3e19842f6859d0ce2181c5d3803718a6312411c82c1078e0ab24e4c5511391064e01b82c70a4a0f1c1e082ad068609ac1838302831306240c981cd03a62fca0c9c1890326073c0e28bd702de301a3e5cec31889064e0c48bf303922f820c4cbd30a4a0c04182830704d6064c0e6818883272f4c2928305002e149c5ae81c5032615dc260852517a63a342648429060a09d41808ec10aa214c4291852f0a4e0c8402f8c310a461f2a760cec117d92d765e98525060a09ac1808307031306245ae4ec5892a2fba618c0c31393273424289c897f3007402c47cb8f9e12143e54bd38aee0e7c5d38113008e00dc03c806b0b3e19842f68c3117f22f4c61d81d3039214625e9c39f17a6315a618cc57038a12546084bd382262f4a2bbc5770396075460a816f17cd2f6e191803704e22f6a615c03717b70b1c157457d806e0cc42be8bda96ab01dc0368b5497b700dc30382af05822f6c0b78c0a97c32fbc58ac16f179915de0ea81cb073e149428c8e8d06020c14183826b031215365ef816f181d146660883a182de2f820c4c04700f20b1c2bb4135971a3114040820d0195002610685190a46149c22d839f074200244e6818903160bdc58a854d026930962928c39187e3a341cf8c3a96bb2fdc1cf8bfc879f3b5c29285230a4e0f3c4e180cb01022d721e7cf17041a2df45fe855106ca0f3a17dc30706850bce06d8f03174904de22d82fa826b04dc09a84791cbd002610680070012032c179818a8b47168c629832b18ad308e2cc806a983f306420d8c0e980b08344df4bf19db631525c8cb9302de2e5a0d6c1ad02d62e425d8c41517612f4e2a8820d04712f065f881ad178119be344866f0969) (ReplayFast.packedGroup 6 0xfee26c83fa87eb13641fa43f789b20fda323c6790ca1189e33c86268c8319e432346098d1218222e5c6890b9515ee338857a8bfb1a0461145758d0215d22fdc5fd0bf517a62fe85e88bbb17f42ee45d18bfa17422ddc5fd0b7516a62fe85a88c7f190431f46338c8218ca314c6410c51187e320861e8c23190430845b98c8216e232dc66b0cb5194e33586528c1f19ac30746498cd6192225ac6950969195634a86548c6b198431a46018d061802295c6910a55182e347852a8c131a1c29546078d1a14aa2c0c68b0a5512d633684b480171604005457f8afe002a2bdc57b001515d62ba800a8bdb137478345cf8a3e3a622abc51b0aad171626f8e968a2f137c28b45bd89be39da202c4e10809159629185648ac7148c2b1455f8a46157a10ec52704391576291855c8ac3148c2b0450f89be143a1d6c52507590ebe29283ae876314941d843ab8a4a0eaa201c4e10805102e270840a880f1384203440989c21022288c4df0a21145626f85148a27137c28942238a4e088a10fc527043d086e293821a800f001c77b45ab84ee0aca2d1c0071685167e0038b408b3b001c59e459b800e2ce22ccc0071651163e0038b248b0b001c590457d800e2c722bcc007163515de0038b188a9b001c5a3452d8ad2152228cc47b0a9113e62ec83d58cd6173a1e7c47f045606ea1e6c47f03750e8623f8318865703dc01580a4818f14e42a3826280ff072400f4023878a213200fc2f900fe007c003832b167e2cd40258ecb01de037c7688007165e2c7477d8b19163600e408a8023074201542c786830b36031a1d0c007032a06647828b2a865714b4299807f04ce07fa17cc007166501fe03f801e81b7054472d407f8182036c0038b3f03962d2c22d81c51655007e00f807f03110bce0038e6c80ff075403f42a18272057a0d6c007167d01fe03f818b800e2c7a03fc0a9003e01fc0c4c07d030b125409b406b879a01ac5c4863480ff074403f4137800e2cba07ac0071df22ca203fc00700fe2cfa064c59f00d501fe00f807e818f0c8c77a407f8222011c0038b2916562cbc01d807b06460834099806b0b361a0c2d585c5030a06540cc819716322c9401680c71d8e2c6c030807f01be0312063c20d0a5a14c41ef80070a4a149c7368b4316420f544df40a9800e2cd203ec0071695007e0e2801e8083182402c401f800e2c7c00480070a4a149c59a8e6d0081002659580078012074c00385250a4e01dc05440078012074c00380db003e00240e781d700fa3b0c5f0845b074102a62a6801f8392002600385250a4e06b4064800903aa1494293801f01ba020c0c584950c15007e0038ba5092a2e5a004c0c9003e002203bc0dd00eb0054182401f800e0bec00a8eb91721002600f8009039a0bcc292852701ba020c4e0801f0012073417985250a4e0374041800701b60734054400985f2032403b80750742002203ac01f01921534063817f00ea04dc197818880eb3c140ca804b0a4a149c06e80831d96037c03a803700d61664340858d031605bc07a8055169e06c45dd418b96fe02b45b440c789f20a8203bc01f00ee07342be82f2815302a41e7845b0bd902a63e58b8c80fb30445f7845b183901de17c80c90a9a149429380dd0106167400f80c90a9a149429380dd00fa01d415485a302de30445bf8577009602a200fc1d50192007c03b85250a4e037400a80c717a22f7c15d841b02f62faa063c0c9003e01dc292852701ba00540b780c9181e062c15d4077800e031c5c9401f83aa161417c80c900ea074400f851880eb01d403b8bad16a9007e138832b0096149429380dd010600dc035859b0d0615e45f0801f0b3b2dec0568b62803f149429380dd010601f401b81330016007c0b78b688b0b0754064854d800e2e42064c0070a4a149c06481ad973615345c240c9838e001c2928527019206b47468305173e005406e41ad839606b40e2857d8a4a149c06e80830542270427cc5250a4e0374041800701b6116c27c42a18a4a149c06e80830c15032626081cb09920aa42148007006e149429182f901920bb4182801504d609d475c8b9d174a2e8c77882c106661544157875f0c0e19c42ce8b5c8193072c15485a3000e0be406d80370a4a149c03c82a101ba020c0e2857d0b7a0124035859d0ce2181c064860b06ca3b62150c0790552168c0038ba517262e8420a82a085e7001c179457d89821324154842917fa16142be41ad800e036c5d28b93035a3c0a4e0cb87015a2dc23e5c45b16f9182e5c685ed815a2dd22decb8b015a2dca2c2cbff082a2f322bec52317fe15444cf454d81ba020c0568b6e89f32df41e7c0ad16c90be608a811917150a8601b804b0b0a2f6a003c079000d08de5cc8bc883132ffc0e684f8826f3b7c60e40c78a460f3a003c0c7000d010610689148013149476e40078bda010476184950312001c2f6804103a63b0c11b8047006e2f44004806b02263052004c59b0d06182c00481cf17dd00262928e8d18220024023845b026e0be413781730676302c60c82dd148d010602084950bda15340e68047006e01042de811100d6166c34185c50b560304150454d808217b44e042a197fe3c5c2be4041800e17b40c480090a4a301c6078c1d05423a340e68c11182a0444023803700d6167c33086350b361a0c30585ed001215441e68341067a))) (q (q (ReplayFast.packedGroup 6 0xfac2024cab9e3e32aa22bc45908ae0fac20440e1808e03827a4c5d503f93d1e23f805f06413d1633a8f438baa07da7a0c1510bd93cfe70d8cbc8b8b13c42e24eb1868a3ac270dc2c705a2386a79ec3e100ad3cee23e8e869e7311f42a44f37812a0d7279ac34506ad3cce2f98f3183c20932797c16902d632ca796cc1f1baf3a640fb4daf9952375c6d74f2b9af632740588d9c9e5305bc05d8d369e4f32140578c729b4736040588da29baf05d46eb4f258156321a6b8cd71016202dc6914d719a5602b46b84d8f9982363c0568d609e47389c20a8e329e4312242a9469f848a17ec34f4f1f82d232d25f8c22f17e13c4611d822504cd3b9e1db85488cf3355c63981731a8118366298f0a8b6305bc0b58db68b2b0fac213459382de37e202ac09517d50016113821c8007180c3064001841a066400180c5000200142ca40038b6216bc2e385930cf2000c02a4e6584523992065c39f0195078e01982a4830f012c22d813303ba061c77381e31e213c7617683ae989b181c32d83f88c63196c31847a5818631323bbc777012202543d247778eee024c4694f1b8cea19141fa4f198a4e08942a44f1789ea1572784c4e709f53a162b88e849e0f12c40fd4f0387ce0fd277ec4a5094e315a77dc3bb07bd3be623383c11df212bc25283f90b7f16fc2a94ef98782119c5f98ef49def11bc0a881fb0bb2176c324861f07ee12bc1ac4ed787d63b5a77ac3c107453bc624283e907f13bbe117847f00be06fa775c29105320062034c02f00d13ba613181d909313a4626e8e908ccf19043334edf89e63b762b785109db7160474e81f69db3024c62e4ed7889a100a681c19d1a053b3e0e58262980b30141eb4ecd8c3e0d5a762c0a102093b0e1de831e9d8307e42ee867f1d4d3aee1fb8e998c92176274bc08b02092f465e8852a9d23175c2f64e8f8cea17542f64e8b87ce0fda741c4d70ce6111c27e4e7785de0fe2737c44107ed39b604a81f918a6381a733c2ef0745381e1c18e03868e0d6262ec34506e60d6262bc35918ab07e4629c5dd0c4131362368181042a117432d85e4989719a43034c498c0e19241fa4c4596d21172620c5210c1130fe21e83f6985714846154c3b83d639ea61cc3c1074930de2c3860697132e242c04c3597820d5a0d0c4dd0baa18240d081fc9863146c236848b1d7530ae23681810d0a043c10745a180921682330c2730cc130960bd8de6984713ac2aa4c1f88de2fb260ec347074930661f382ae982b0c2c1848cde9823077c7354c0f816a3352605c62d0749301e0ff851285eb0e7c17a4595833201542ca8c2c980b18fc3054bff806a10040af41318262066c6164bfb8ad215725fcc40908f611f40344bf788ba2fd6118817f04352fce319869d0c62196c24383f90946154a0dac1b500c917d674e85f497e30ef402f810697df111c22088fc966b08c459a4bed87ca0fda5f5c34506da0d625f3c56f0a91027e052800d013d2f86243855497bf11bc3424bd789b6181a5e9c27705692f462dd80ea979b190432c42a789ba181a14ec29d00220a9a5e4c65f0ba239125e1c50f098610125e0c61f0c152eee1e083d69747119c5d14bb78466084a5d8c0d102092eb623686850caa11825d5c57107b52e9e303865b08bd178e2f18e9d1e152e8e2438460973b049c1324b9b876e03441d64b9983d207e25cbc4930aa52e461e083a6971b011c0258b2b068e2e2e3178b898c360d625c3c6751d4d2e1625183f496ff0fbc1f6801896f70e041ab827f06412dd6113854896e7077c0d34b71812e03aa5b7c37116812da632d860696cb08c41234b63821e16ca5aec52b09423a9a5aac68503d6043c10a4b4f8ce613ea5a5c1eb04292d1e0258049165d2d0e33b8658968319cc7534b3f808e011409180e8967b173c59ccb330c5d2cd608d8264966719dc7534b2f87ce117a595c34707512ca6006815a964b00bc0314b218062057a1f0cef30c090b4e270815e85930b2470382d31c050b2616082c91c090f761f0853907b9036604180ef01a901660398027061e0162044c0d501b202241d54b1f8056028213dc27b04f2135258ec0491d9d198616e82b4814700c4051866084b7096c2a44b1b84da0ab258cc01301412c560f5820e95cf0c3c02b49cd802e057a4e4c6330745270e12a85489383043c34249bf84e60aca3e5ce9302b51d7e13982ba8d2b11c4346469183ae15720dec26d007906e60de854503711a3e14a847b1cce100a051c01301451a3629585fb048d1a2e2b38e6e8d13162c2a94687868e0a0c1ab4683802239d2020c04500811a0628d8eee81c301bc070467980923ba20c9c079032519c62158e8a813700c404d466d8a4e3a42335c04517f11986018815a8ca30b5c74144638a4e3a3a230c51d08c1117e28e846288bb147422f43f98a3a11721d3c51f074d0e8e28f83a2855f13641fc40c5808e031202cc04500b1061e02481868197011c065403d807a0aba02ac04500a90bde02582f6855b00f415641658076059217ac04b05e9015e022805683f713740fd41f989ba07e20fec4dd03f90d7626d835c86b7136c1ad435989b60d620fbc4dd03ed13f626b84fc8aa7146c2a9420f8a42083a1d4c51f07510e9628f83a4842b148410a42138a42084a108c5210421140626b850086af136c1ab45558a3615522acc51b0ab1) (ReplayFast.packedGroup 6 0x25c7e84ffd805a018a7fdce9903f53f4677e8fd09ff305240fb4ff782a22fb27facbeb15953fce2ed85dd0c3e14ac255835a9de3025c778835a9fe313745a0463d878a18f27f7c3c518093fb636a85609fd714741f384691fd339f41fb4c4d8a3a0f9c2348c4c96eb149c5ba4fe7877e30127f2c4ed078e1a02727c487078e393a7f1c3c5157d2cce2728b329fc308ac5f34fdf8ace3cb27b0cf6104993f7634e8f209fb703045a54fc788de3f1a7ecc015002202827ebc4df0ada15227eac375152513fe04a84fe965f11a45974bbf84122efa5bdc3bd0cea18645bd4f178ad23c5a754cea9162930ee29084dd18752e9e30f864a8e4f1c9c24e849f08be18c41d447278d0a2e9c3158726828b051409d84049f7b233c7de88d49687139c5a18b46967313941c08b391f653c262198f089fa70a5476b4fd19d4e3f3e33a8fcd8baa186477c4fcb89660d6262bc36b18ad3d167a285009e8f08ec7a34f918a363e427e4cb1115d2146c7df4b8b9f660d1c1c08b8a9f7b3ef446c4fc7887a19ca7a7c6090b0219d474e8f4f09f93f1622583eb08453f0e1e38ac698930f94216846f18913d6e2258f5a9f832f041ad4fbf9cc23eca316c3c11f6618b4790c4eb1e413ef65d288d09f770f9c36b4fb98cd612640b48418884713cc2114fb79d3a07f27dace47152d3ece1a38ef49ea30d5c15f83668ce33d441b788dc8ca319c43284ea1868e2cac75083569f6317d412640db8886036a085c24d021613f27d7c01102bd3eb625b85489e8f15ac7a34be789be2f9a7d5cb4b1d5217b220bc2ab082d3ea61a08a5e9f4f0e4c1ed4fa5806a0c827d1c9090aae23827d0cba3090e3e7e32d869b0aa93e7614d8159081135966ac8d650aa235825b4c51b16d13e6e74e81f89f33135c26d88d69f2f12246114f9585360c827c9c15108823a027c8c6090cea2ed27c6c36d15a12e9e28e8ba69f1712843044f898a363e162728e8296d32e8c2338b689f0718642c18357095e117a1aec35d1ef3314c0fe4f5989b239ba7a8c37f06da22ca7a3c1d10ac53cb627885609e370dfc1c0836d14853a8e2338ea29cdf14742348e6e9df30d64778c4b303f12d562908b549d4711bc3e24e6f87ce2e9a5e8c4db012e2f42725c51b09ca2d0260fc46f161119ce3398500983310b47964b1d82222c72217c42f1e352fce2758f588daf11bc36b4bad88d23de25d2c4871df1032e08980ca9743119c5f94ae780e62b9a38fc3b70e3d2e7e0a08166972b0ef47a34b9388d230625a3c4671de119ae2168c1e80db01b43354463844a118a371c0470a4a012c5d08e8d173e01245ca81cd172607445d284c909821b8a39fc5671ea11cce2b38ea28e570194394c01105fd1c9e25783a88e3f03441d7470f81a20eb42698e888dfb011c0248b4a8dc7105421486fc8b9b03ac04b873e8b13146c30342158c1e173410a8589067a1d4a370c4dd0a42181a36ac4c70435162630785430a6e0f6c2e682150e7e0cec39583930ec21d2436f85891c951b260938efa8b9b11942e68537009601243648b4708c22e8c77884830dfa3c5c366847d0eb91b26232851d09ba2da235fc3930e520a2439345cd8a3a13740258049175a01140248e55092a069a10ac4dd0a6e119402580450092085423e847b0e6a1afc28e8b6908c22e8c778845f09061ce437e84b109ea157c2e686c79caa069a2e6c23103be1c5c61586d4842b173426e853708ca0114024873308fe1b1c3ad851d0d92069c0ef871f16d21474023804b009211845d18ef108be120c3ae86fd09621a1427a810f0abe085411d870e8d93147472a45cd88ca1734364847f0dc21cd22e6c465009201140aa81a90b9a3a742e884dd03ee12b429546c988ca1b24370cb4707ce196432086d68dbf025462e46d782a239ba36ac70704761ce2307cf831f16183c36a847f06761b5a307cf8d0dc2119402580450dc61b5c19e86df1f12183c7c246e39f06125426c804b009211fc35c86e31f1f14745d64f898cf63e0c24b85430a6e3e227c6cf8308fa3e2e0ee86b89f130f6c1b583930dca1b6c27484fa9f0f13b42a94f859f0a0c427c1c6e31f0e196432084651f061ae423e847f0dc21b5c1f384411f0a0fd27c3c465168e1b8423e8f830d713e1614486d89f07119402280491f06197c2e881a69f0714dc232804b009211847788ba309061bf478b86e69f0310c40a7847717d93dfe009800d02bd3df609c816696872d0c7534165826605927bdc5690ac13de61448c189eef119c238846f150d3dd623988469ee735c465f4f719ae2321c6b880b3192138fe1638e3894bb38fc52e848514bd38fe244848714b519c671f86708ca338fc3288cd08f3f22e451980970f3d38fe1638e3e9edf11242238a568ccf199c24c404180e60ca40204e4f89ca393c2a94f6d88360ad27b5c37306ee0df455640a784da0c94187802700b201042c880a71dc60ab27b4c47507e93c6e27383e51e3613f27b3c16919013d961a383569ec711bc1fd4c2d82b610222d0cc2d0b8e16827b0c63f0bf138e616882d91c7103e607c85489ebf0afc6654f5d857e32ea7adc3eb080534ce0b781751a6509860b58d3684b7098412d4f598912105a7abc5dd03f93d562748ea69ea705bc6fd4f5189e2143a7a7c4a703f138fe16b82d91c7d3d362c484fa9e970f9c23483f69e3f)) (q (ReplayFast.packedGroup 6 0x8a480f82ed021641ec4c6879709ba0e2c26e851b0d0a18ac7d98982855f042c83d82ed0aca0bb43d882af15d51ec628d904d02aa110473f4797a0f6137455c862d0a360bb47da8aa28217042c4c687b1052a0d044a3472b8682291a33dc51f207915967df887489cf1824158c5f30499069e18183b70e55042e0d382b1131a042c3d844a1a0e203b2085cf472056042c7ba847310e640043b5410b821626841c084a1012e3e6a250c47b0ed61e5c0ef84e7094212b475386750cf619fc2ea85870bf607dc12281490462102420584c3085615943d3c4830931139e23d84dd0b023fc433b84e70a021f247e98a5a821711ec42387a713e62adc0ef810b0866421452d42b1931a0ac43d8c33d12b10b8e19e89e48563263415881a70a4e0ed423d82e31eea41243d8847310e640143b58097103e048c429863d86da18f23d8cf75070211cc7ff876a85c70ac417e898d034e0b8c3d88b1108f63d6c15d8fa908a20b9a3d8c1a7056226341da847b05c6272426e85270a36160430d87b1044a2f9c3e6809720211ec64c681a705620ed417189c909ba146c30585b90d0a39342c0861b08f62e2c7ad8fc917d61ec44fd812301da01341904fc9812e1f248418f2097171f3404b9012939311ec26e8ab9156e146c7ad8685156639348118f208563069c18082ed08f627241588f7520922e2c239885b10e60f047d98f5b0c663f744384b8b9eea11cc3b5809717150ac623d89c905da0b8c26e90531f923d6c158838aa0a72ae455b8f5b05610b8e26e9087157240043e741a784520b8c0d383b7203d2e66269866c834f069c1804b7b8a3e0cf453a41a7834e11cc40141a7a0562e647a384dd05da069c8298ae8834f11ec114908b0702423442d8a0503be423c25084ab095a3a9c33a867f16f6172c2ea85fb009a07dc12281a7029208c40bf90610811423e26e85811fe219dc273850115c63b5c52d508d87020c1c06f83f109ba082c176851f068e16043428c350c3618ac1ac8b2b0746026404783c3018a16b43018341051e09ac182508b89ba0bb4551851f1f6b1a143158fb4a11305241f58f8b8856101a5cccf4709ba0bb45558ad910c6283428f847303be1a143158b2b01820c047a384dd0c1217cc2c08e9d141a08a41de824d1cd6046c118810117320872171c2e30c5b0edc810872a85c70b8c18089c904521384293847b077a15247c58f750c5a15bc83cc47310e518b6824862d0ae5412623988748c5b3d6c176847310b618b44384f8b85da3e2c2b78ab715d241245884f8b89ba0bb42b98f5b1f160ac626e851b0d0a39343158b391f662b8c1588f2096732a8c83e8ab285c7272459c8e8d09ba41fc1714b39a0f23dd4239885b167221d283cc4dd210e2ae457583810a3e41e45a0508788f63e44725843314b60e04842cfd315650b8e17182ed1c963e2e55c838b95d60d1c1c549c989ba0bb456c886308e62722085c12309ba09340858f8b0be5420e1e287b09d6f0f1475b5075833a07f2563c43d09ca41d252dc42b088a10cc20183eb14b527264e48ac6855f147c26e838b0b0212bc1a486411596214c0aa82aea10309d4181507f88e211cc41c507d87823c82804c567201127261a4851f15fe182c1e389c8a057159c11f8f2c9e8f08947a3856b205541ee239846f10d541e627289a28717147c30586331c8e3bd456942e386ea0e2c1718ad2a0ef13a47f84f9b9f3612842568ec0a0eb2ed47a1ce5b0cea12c47a15073894e375a829c51f0d0a18ac829507189ba16d42dd8e9d0a5612b40fc506f9d322fb21c5c375071629027f1c3c11fc541b61f48b04a0d73a747835069878e0f045645067808602fa7cdc4d71f352d3e26b8b4ea0cb0304831c231043d042e091810aa0c3134410d505f89723a9a82ec14f1fd53e6e7f88581094e3e6a757c5b91d5d2e660458b98a0b713745589031109541667238a98a0af182c3198e47153541561a48a98959f139c2748acea0a72bf45688e4715d13b367818ecd0c9541461a38345158539f673e8f029f7f146c26d885b1f7e218a827c51b09b629fc7df8a74a09b146c26d8adf1f7e2bc2825c09506b12ce61768b38a093136c59c8fc8a08f0a2461a4e658a4e3992822c0350545410e236860aa08303040bf8e88a07f122c2758552a07b0d1c61a503b878e2b1281cc14f1cb540de74e84a703ed40d604a8fd09717216c5c58862a067030410f503182aa3faa817c5511cd540b60bf8b2ea05708ec7f650298b023a7476250278a3a2eb2812c3c50aa51f96234846d0fc9408e1e28a969ea33a640fe46298c52187c2768345078a3d42810c229076a407e068870f075a134c0e7821ca03b1344336501b8bf62de280cc1490809405e26d8971131a0d142368b88870b0dc41c28a3c986b136c61a501589b64034305501389b62c4457e851b0b02186c808cbeb15a1403e5f58852a01b187c36f500b98aa1b7a479c8f9091623ca804c4f10ab90b8e27284dd0a36182433a8ff1176a0dac21582e2a00f0d545c94bad851211ac26d860b0b0239bc30886410622066c5d6470f876e08a43874f579eae14aa802c22517cd400e1b8838115893b160aa81fc906f11a441b4a8788da11ac3ed472ba0061ca4395822901a23b1223aca8708ee11d441c4a8790d611e4543483788da11ac41b5003802a0bfa800c3811fff) (ReplayFast.packedGroup 6 0x391c4af4379824a0932145c28b0216421c443428b8216037c5338687051626145c8895b06f219ec1418948878705247c5428b9ee20a2c553838109ba404c49f860b0506187c1ab84a51fe10a2e7b88aa7068e147c1c084dd04161b5433d860b0a5619d414582830502187c31985dd0dde1bb44a387f306b23944731808f078603142d68e490af7052c2bd4f71868224e2343cfb31b9e2ce481e868694cf258c4a6833912751a1e26e860b0c3e254c4a0868712f920be417847908d6211a417ca6708da20ba789ce6118392a1e54390530fd12b6e45f88cf11ab23541778fbc828f2a040a38adb1ca22bf2749c0650209382e1a38e509bdf003c00b829e8dab1864304851f0956147436a83569b9f147c28e8ad88f2f14743cb4c3996ba17740fb84ad094e2d02616c34718712ce659c846b08da20d259cca7f08f2218a53ac4ad03ed0fbe1f783ed20991b5653a8283148d15ce114901d08f6100c20282931d2641322adc4671ee913de28f851d154511161de847b00b63e521cacf1302b607c410d438596722ae212cc229043a07c4826425589c2149c81984d48323076c122414795b60d1c556410ba042042a0a2c3451869042e08584f704520a4c14d87cd206641347b9855b0322086a085c4f7028e11ec824825909ee0a541bc839505360a4c3e682290216051461682551e35096627b829506f20e5414d82930f9a0ef423d822909c2149c20082590ae611144728dcf1c5a095412d8f711c1605a46f7425989ee042c0a3c29b0452051c33680cd0141051e0f980a08217412427b829b05261f3423d8229021605140a382590daa3e0a0a3c47b09ee0a4c14d82290216051482487cd070a095410d84d103e2056c2024145828a4132085c229209213dc14d82930f9a0ff4200810b04aa3dc47c184c7028e4132085c4f7085608a4824829505360a4c3e68379070a09647c184c709c6087410d80c101e205fc0854f83a09a3dce00983531f693dc60e68f1ba066086a1c2c29506f20e547b941478322051a1bcc3791e360e3c7b58a9886f30de41c28f7082170ef423d831f09ee09fc17681a702163a844c284fb0cea119c7c1437995222ab41bc8a30a09315cc3e64c2d888a239471644f788f630b427b4f7194a60dbc5644f539bc63d4c65f4c2d985a1f341de847b04520c84824805b098e156c845821a89ef11ec7b8881f185a13dc824c3bd08f60c84824805b1f6a41327b8c47b185a1f342b98395077a11ec114832100b6422c82690330026423410d80a104aa09647b8508d8ae6004c0f880a10436095412c8f72a117064482650498452134c8248352985b005c00883ed1859421e19e8341115d42162788ff4a1070fa4242845ca0ff147c28e88eaa0f313a44415071868222d2830c3bf11c5239683088ef077e2392830c3c50782236a460c3bf11810e8e17783a29c9f0e3c1be88dc888b393c47b8445116d415e26b86729c9f239c46e88f511f2393c47b505388f2231a827d03304394136114903300324126066866ca07b0df41c88a3ca06707c40f98018a01f0874263900e9cf7137473d502b84760992814c51f0a3a2ba2811c98512f2256c4d0901f877e398a809c51f0a3a260a5aec67f16b940462b38c06a01f15ac11d821f03a2157a800c1d104353fd62b5823b0ac13f7628e897d12a63f4e342862b1ca13f2613a82fe9f7f0bbc3df4fb589c2149c0f883ef09a93ece540833b14a53e461778ba49f0f119c8244ef58a3a41da74bc4ed090e154a73fc46708e6216a5d0c46720f12e465c8846b08da20ea5c8c87308f22a2a5c5c4a5046211741d2817f20652bae2258514954f119c83f4aa1878a27e2546c0c10439296e34f8554945f0f1c7c349fb890e0bbc72e82af07f205fc11884af043e030472849c9a03a100a3e7c14d03ed1c3e1598426834f042c176862d034e21044218ba51095069e085846d0a3a13741768e8d12c6069c3e786070cb62d1c55a84f30e1d1f3e236822909ba0bb43df8960834f042c4b1846d0a3a137417681a720ae2a9a0d3c10b12c611b411484dd05da1efc55287cf07d60d04517844d103e069c00b801104ea056c203481f88f63f4a3e7caa108663e423e6c4e108f63992387c3eb08961c3a3e4c42b09311efe28e86850c56181c32d83c117223bd406084af094a117c34087b182fe418a1d1c349078e2e841d1476b878e154a387cfc503aa109a157c48707f2128c2aa42498462046c124410b821641ec157870f131a25a440184dd132a05543c580971f6e160425484ab095a07ec2ec85db0c92187c1fb8beb06b210ac21e836b0e7e2b42387c2af021641ec4b4870f0f6221d426e851b0ed6025c2c0861b201d1ec608582af12d21c3c83d84dd0f6205543df85810a3612a425687cf012e07ec3e2c5d90c921b5a3dfc61b0f16025c5f589768f63137458587c50a36025c2c0861b1fe91e5e28d851f15d51c3e83d84dd10c62bfc3df8af10a36025c81442af821608a41578f47131a1e5c068870f173605fc269821d0462200c4ca87c9126506a626e85810c0e3a741ea81fb0f6206a23e4c15503be39141ea85f704891ec60268e968f2f0bb483d898309ba147c342862b1c8e25da2b2c08b0717046c08042af821626343cb838b034e09f45cd810b20f60bb41578565209a0a24827456596160a24546438b877a)))) (q (q (ReplayFast.packedGroup 6 0x182434b84d1130225bc1e2903e89a31efc61682ef12990e163cb815b034e1ca41c28395154e268c26e860b0c6613cc1f5896909a203044c1856589ba160430d852b0bba08a41a383c10bfe14dc2a1850f06d60d642b28c048bff19b420281e91ff10e5639484f307d608a423d8445080a100c149904d072a04e40eb8424870b1e5c26e8385154e182434b887113450e1623d84450ae603042ff850b070917fe42c855a8a170a541f7c3ef08050e163cb86090c16199434b8633070a142c6168fa88a172b8c5028a4710b6140e21a87c889a325a4616898282b71ca40ad850b0896114421581a70a3a137455386090cca0cf41a089d10f92209212ac2ef168d056e810872908a211ec2228229034e10ac225850b04aa03042ff84d103e2056c20482932065095622287290f9a140c23d8229203a1f2c20482931eea134c12a45ff88ce147426e872b0c1618cc2ff8813068220b2409cc2d068220a22ffc51d09ba182433285ff0f920d044ee47c983be12641a08a5c8bff147434286550c1618cc3048665185a17fc243882e8e57147426e86090cca1cac409884b090e078424c472b8a3a1824332872b156a27dc242882e8e57147434286550c1219945fb8487105e27c2285c10b0e5211442858aa70896069c26e87970c122722285d021034e1ca422587cd0a161f2423d845109ba08a43cb84450e56030480e87cb081209fc4e486190c1239fc2398f6506fe20aa4e4c6971f5221c64c1907d13352186009801706a51cae26e872b10b33e1c73f8c2d078218cc34e84731e4221c2395c7970c1618cc7d48c2d0e551f2624781e713e6211c55c8ab303be122470041a78e52069c8428729034e1f2439f836b131a14744b187fd012a405a41ac09520151f262b387cd16721374215845108961f244a988190a3a182433284990676121452741a7932208a439481a70ade1f344c6851b16721374304860b0d0a1a5c3198655106a27ec085897c906b1ca40d3856f0f9a254a3e4c7c914fd069e4c881a71672137428d898d0c12182c34286970c66195408582291672254c4fd897c902f146c59c82290856182430586850cca1a5c31986550216205a417c1db0931205e243849903ba20d44fd88588f93114419d8a50834f069c26e8729105e147423386090cca1f2450888670ae6077c215844b0932121457d47c9a042069c2b984450e52069c26e882f0a3a08a41de847b08ce182433287c90b02186c29585d10d2e1f3480e844b0f96121c2048a0304fe0a4c1a3835b04b2022c118810518460c4c505881710c11f26233884313de15cc24381df0f9120be4318aff141a077c2b9851b08e610ac225860915ee199424484988ae711ec11489c9053615ca40cc1dd03c220620d3c729018203446e781a70ade1f3459c882f14c6030426e860b0c662b3c4be84dd0c1618cc5374a6389ba182c3198a62905f373c26e882e834f03446e780c109ba069c59c860b0c662af454e8a6294df0d1c72883a5078e29ba567ca831c162b7254ec97d09ba0d1c7ee4a63953a298c728834915212af626e8dcf167220be305863315562b6457f8347105d069e0688dcf09ba1ca40d38abd08ce1824295860b0cca17443198e0712fa121c26e80d11b9e119c30586330a5617443048665088a030459582ed125a0ef456787fc902f077c40b4e0781a211141de847b018228444338add03be0fbc59582ed102e121422d8afb1c8a112c80c4b91890e0ef4567c1df07de205a55ec3bd01a211146e780c109ba2b644318aff141a0d1c1f781df08e61824295860b0cca174431983a9074a0bb4817881788e611ec24c842b063e101402681490355069e0688dcf09ba210c55589ef155e069c2ad81df090e30dc40b4a0390b228040ef844b0a16079c2478e00902f0ef423d849906320a542248a308feb1b544c74755890e1a22394c10b011d1bc611d900e8dab0cf44ad462d8a36147458845ad811604022bdc33d12490f0e1ba895e850303441db82291f36022c749866d09a61ca41d8410b81a20edc31683ae811f042c0478f99150e0a0447688cf20fe2dbc46d4281811e0a0446b810b119223dc7cc8347120e418473142818216023c7cc8281067a21fa140c8d1150e41fc5b788dc829723d44628a8720fe051e30586850c66393432a89fa818b0254703408f8216052c4c284dd07860d1c04780c5131e256c1e98e62818b3e3457e408f87860d1c26e90291722182c30f867b06b2023c04c89a1018a13741a39022818b0d1c26e8b912052160474e860b0c66037c1058a810eae1d5443281470502398c06081131eea03140f481f70af616b21e1d02909ba2e443058633155a2adc53482ef20b1052e085814b154e0f0c4b08381130614747f8867789d225ba2ffc81717ee280a1e1cdcf153a13745b78abc85170e2481a414b82160a2c36a8f7307020d1c28f84dd057a08a4553860b0b0219ec30f86331d3a19dc13f8359011e02640a585ff018240747ba81e90a020f0c0fb45ff87020d1c7288ea70a0239248448ace8aeb0fac203414b84fe0e0411483f10fea052c060901d1c920f0c280414b8de21bcc1c08b2b04de0a3c2ff8575029639227bac2290cd93dce59c84dd0a3e30c64b88b6f89d22dba5fbcc3109160fa45fb482f9f860e9236ac82f12c625344b482ef09ba147c343c60b0c66) (q (ReplayFast.packedGroup 6 0x19943d38732849717dc125437f89a20dfc2b384df1cca1cac3e4889d01a2404a3e4c36b09ba11942b287c90c16187c41788138dbe25ba3e4c92709ba182c295863f0bf60494126881303be1f22268c4d11119227e73085ce90b3173c319814689a322b4068856709be023c1bf8e6508ca1474395836b10b2136c0608fdf046207fc2e2842b09a221ec28e889f18221f7a44fc5cf0c66051c3e94859913e049442c48ad86fe22761148f7503e60ef4096867090b3234c46788cd09b23f9a41cc4d3173520ce595863107f120c60aa8eda905707dc2158eba904b0a1c33d468785de0a247b28ea10c3a030432d902d1d110dfe842837e89a323a482e87e086ff13441bf86870a3a1594551472b89e24042343c37f09a2023c2b382290a4e205c26f84810a920edc395437f89a2159c04782290a4e0dfa0a2c289028915964128b9a86ff136c40b84df090215241db837f140a216c5bd856486ff136c28e833d06fd1346047822909a225a44a6851f102e0bbc41584dd0d0d20ae46988cd09b220461a4901e8c53136481844d18a3e205c26d86290e7e0dac40884d1105619ec30582890c3e0154565482b905623ea268c8170e7e20441b5834709b61344060866d03d239b433d8289203e237a415c2890cf5205e41b847490230dac1a384db0a3e2044305861f06b2049404a88c11809204628f89df202a2272314c56709e210ac7bb81ff0a260dac19e84db0a3e18a440884db0a3e04947f388169023278c408903111391f2641f8125077e0f5a268c2ef1c16134475086330c720a2426d87c907ae051c1df884e902f136c2b28830901f13647f544d18c56195426847db974e0fea3e4c125125d1cae54f884113da13642b24729812a3152338c101163e040a1aec09506b90e361c683771459042e1c383731479023e085808e82b7114439f41478a3a410a047c14702b61f342b3808e8bef161c2fb415b828e056c553872920fe1cac46884db210a1f8c2b388a303be19c2395d0850e560cf445f47bf867a230a395c4db20fe2a9c19e889d0aca1f6a338c6090be609141188f2c8c5320e42b289e48ae713d42af4445890608c439943ef83c2203a0a5c0ab07ad051e0ad814b11ea051c1f7814b02b60cf4463414b8296056c442437f906615944f0414b828e0fbc1bf815b0452234447c84db02950dfe0a3837f07df0a54222847b011e11441f7437f86fe056c46c815b09b60d1c46588e51cc51596092850ba03614aa1bfc15b15b6136c1a383c11cc621fa0a3c147011d0ce60ee8498828f056c0a3856f0f9a1594462833b116d051e0a3844b08561e5c0ad83390f9a14241bf88f5114623443f1846711e6136c1c2c1df18950dfe31481e7070a123c48487ed117a22b4482837f03be1214707438583ce123c1c287e9117622a4480837f03be122470743858f2e0d0426d87d9113611b461b87c88673051c225842b02b608a419c88f511a223e426d881686732a9c8388339113a22fc46384db0709051e3cb815b0ce2051c222850b11f223d445188d10fc6239c23384db0ae61a14304852b018218ac33285d116560bb45c8450b82b6142c314c3411161142e0a3872b04fe1e5c0ad9071068e142c1bf83570c2e18ac3148c2d018215ca314cf870cf5142e26d815b0fb222f445d857308da0f040608f12828f051c0ad887e828f056c11483070f2e2a1c28588f911ea234447384db028d142e1838a870f2e18a419cc8d5060e2a1c19c850b117518a647788cf116a136c1bf860b0c52236a338c15b045215bc3e68a870aca23e445b88c511a2239c141867111ea3d9430e86170cb6393431589fa8acb21fc2b28339117a3e4445d4565867222d2285c2ef09b61efc19c88bc82b7042c0ad41a7801e2c620adc15b067a069a0adc72902b620ac0d390850ade1f344ac856f0f9a08a442c850b0182253455384dd0f2e1a14726895d090e15945368a7310e30f1479045658452407426e86851c9a0f042b284e30aa521663cb84dd0ade1f3455385810c3613cc287895106d62534417c3472095142e3cb8aa712a2137430586330c121a5c285895c90571ca40ad81a70ade1f342288829867a3dc2412c0d104ab08a45cc415b8e52056c2b387cd034e09542bd481386f2077c420457b83fe1712017c02f020913461778e51095e0fe41cac48320110956215845108962a9c12a84dd0af60e1628e86090cca0cf41c2834110490e160ef8499068212145124255867a0d04513415b8216056c0d38729070a09541f584f3072a13444c383eb09e6134426e8797154e182c319895d05de391c4bd45ff850630d2268c79709a2140e19e895089a31374553860b0c6608a426887bf01820bbc2b2894c84ab0e143cb81a70a0617fc4098aa7133e1374342865504aa25722ffc4dd0f2e2a9c34286550c121a5c1148829130213ac24583e90aaa1174118817f043e03042ff48298f7e0f04177903f12ad204e19e8a788a171efc1e08c2d05de40fc5324503870a056c0d3847b088a142c2b980c108ce1e5c395827f0a06204c1a08a4a90271e5c22285730182119c395827f0a060a4c4b090330f2e137434286550c1618cc114881317ee2602281c4dd0c12182c33286970c6620a4281867b06fe252a281cab513ee212c2818a3a90530f04616903f12cd1cae222847b07dd17fe26e860b0c66) (ReplayFast.packedGroup 6 0x13dc6e784d90786263227bc023131d11764b1838b84b20e2c27b845d0b5a25dc26c889f0ff116b61c082290de2034406084e9167a16b423b846910b516b677a898288bb0e0411486f101a2030411d856b09b241fc83c85ad0fbe238446d847707ce0d1c5c385830cde07a410d856302fe120c22e45ad87022cf444244f784b208a437880d10182008c04788ad12f240a426c860b0c66173c4c2438b84b208a437880d109b2211c45182290de2034427b8023107a2a6212cc2590503008c14085ad071519ce81b85808b5b263428e846909b230c21e1c46916dd0e2e26c802315fa219447b844120610a065558aad1086234454888471195096604788ad11520f0c26c838b070209641408c3902aa0ec63e48fc685030f0c454838b04b20e0426c8023011e41fc5f7867284b30e0426c822901a20edc2d682811fa22d7447d808b0bf6134c08081050762046c02d82fd04b2091a2d6c381106e22321c5c3c309b2008c1148565205216b42c08e9d0c820e2c1b68ad110aa055431acb9306aa07f21c5c02304521364814860b0c3e26141a38359011640a44bc881120460efc06083bd071630122d6d02909b21fac47188ed0706241c0a383bf0c6a187c3198c05183a23245f5811b01820ef42d648a9811e22b41e188ef070222a43f884d9087a40c449948a9915220de83c851d106d23be0118934908f11dc23488468787008c4b583c31145232e0aa83e7087a13a472d48a389ee136442c8375119a2a5c41f889f887a40c242cc4d91f8d0f0e011896b09b2220447d81e9078610f47e38f450a3a0554423483d8182034444f8aa4906f13645a0482ba0823942408c9a1100a25e442c89848f8b0a241438a2085c720ac39f402385c6008c04789888eab136476d42e380460b8c4c646358a3a20421e5c0c90c6a0f2a2e5c4690a3a136446a8c4c888b193432285fb0cca0914222849885c7008c3fe802305c625c2268c7c503ed0b8e011856505c611a4842899112fa13b41e384d102aa231a268c0230aca0b8c842899112fa053c23488dd11960f1c46344758c323172171c0230aca0b8c23a8991090e25f426c8c4d05de254a23ac02305c615941de892d0ffa077c4be8991090e221c0aa837f145e25c21bfc3e708d21a5c32285cb0b062e4c0d589e107f10b8e01187fd00460b8c215857a85c711a428e84d9206213444514023804615bc1bf84df011e08a441e85651332222426e875515be2b2c23a82e28eab023c011883d0aca0dfc4cc888911de1e5c26f856f106e13747f18754906f11947328836907b008c04789e513d227ac2b784df120220f423ac4651cca11d241ec9010a36136411485810c36260c17180c5152d0b8e28d86090d2e0f0417182310d0a18ac2b7883d038a099c08d896906da3012480c4d90a3611a4304869704522724480896e93d703441148b9b09a60874118802309be15bc1db8f1908ca27a428d84d90c121a5c2ab89770452034426c851b09be15bc1db8f1908ca1a1432a8e8902fe22fa4f4c9e506fe023c2b28797115a13642c089870c3603144b649e586fe023c4f2856511ca232c28d84d9115a182434b8553090e22324f2c37f1121278e060810093bf110477b48fb8452034433648c7890e11042a98eed1d151fb60a887ec85c7155c4bb40238aca023c01182e3102e0dfc4bf88c712aa277c26e8f9111f5277e1148fbf1329231e5448b0b159a23fc1a483bf09ba398a43ac28714d520461778bac85c7023c011881706fe15943cb82e31022231a252c3c104363a2411880c10d0212941d248118452204443a89c9100521d640884d90452077c4e486090d0a1a5c3158959111a055472c817f12ee20f62e790650aad204626c89df107a21d4408885693bf25744d184d90d0a18ac1778e47204e2a6a463c08f06fe159401188170f2e261c26c88c692030f144f248c78c121a5c19e89e5078a29b2171c817045213643cb89df118e24044e482e293bf27a44ff8a091022286a011c08f115a008a4e4c4d90c121a1434b862b0caa0f041f384870ab22e2c2a94909870602542c08e7b0c363f2a479c1e10882126246ac2ed03be136429585d1035601343038649172609fc18d489d815a361a011c023011e15941bf8797113a030446a8909011e3f8c1bf879713922b2c47988de939313b42e786330d3a182c2a984dd090e23ea484c08f1fc60dfc3cb8adf157e23a424384ed09ba1a2246acacd15c2173c319860b09ba23fa011c89d01820dfc2b287971392277c1bf879713c6008c46a89090ff1235601184d9109a235442d49e389b20dfc3cb89e30782182434286970c56173c61683a5094a154c2438a9693c70dfc26c83bd0f2e182434b89e313cb25bc2768553090e260a4f1c4d90f2e181c1ea864903be0f144728ac102aa121c0d58b93189a2786026827f05da0c6a4efc4d9118e2404342862b0b9e30b44f549018b1624024e4c89d01820dfc2b284d90f2e1a1431589870b9e25ea484c4ed0b9e18cc34e8553090e200a480c9f91d2e2812479c4dd1fc61d54477c4ed12e52356276875480470f0401148cb89da220a0d4c1550351231e1e08aa0918b121c7cf88c187ce117245fc3e71177121c22e48ad88ce41ea417c51d1cf90966118825886ff42141bf47c98a3e147442d47a782aa17de6eb8e8a89a3077c60886090462))) (q (q (ReplayFast.packedGroup 6 0x20441bf87c9090e0fcc276883087e721541f989fc86ff16b401183bb0452281c42e8ac303be13b424388ed02aa0dfc2aa8231043605fc5e488c087e7172c61a83f307152046080822901a20874744823102fe1c7c1768b2f0cb61a6c5f083a589da25e20a3c02307762a6442489f509da23ec55283c7029e0e92080cad515760d1443b8a1d0c5a16b426c80230776077c47d8aed028e182430f86330be60d64045810101820ea446a815512150a0627988108353008c1dd88ad050206a40938631105a25a4419c825128d20b601182810352049c1dd8631105919c6011812704520eec338482d915a20b441982290cda03043f2c347107a121c3f2893c906708a433680c10a3e121c3f2883f145a10fc1c5482d8a3e22b44168347107a291480a88bc905b28ec21f905b11b106a614088ad035208a426c8023105a210c419882514bd20ce26c88250a3e023c520482d8a3e2a5c0478ab8835322b414081a9068e20f41f3851f00460eec114866d0182210c416848710661f944e9882711aa0e2c1f9867a905b0d1c41e88371059210e2b683bb1f4d20de1a3883d0ada3e9c41b483d850e10fc7664837868e147c26c89dd028e18cc1d488d502aa22f2408c56d07261906227850e8353147c114864109c613cc4088487106220fc0d48a9490630f1c3f2855301821a5c44f8e889023212c0d48ab48c83147c011856d077608a433680c10c82121c3f2883f071610ac21f850f072628b23f2c4ed078e0d2460585528c83147c26c884b13ee2a6c0a383490c660ea40a788d48c6315b41c983e2850323ec4c188fb0f2e1fec2e7898684b30e4c39540db8502036c11f87c90a3e205c114824912d61a1c4ad4249956e411c54541459586051453b423f8452008c1dd852709023f5a06dc8fb004615a41148249047e13c412c87c901b6049c11d820504c9036e278880509b223ec27890290b5a1a1431582590046055431880c107520bb406d84d90c0e192461a8b93156d18c647d84f1205216b427a80230ad208a410e82310c81036e13f80da8503092447d898511f6008c4c187fb09b240c4215873f072610fc49f42498c62147c11f84f109ea241c3f581a912050406114821d0492040211fc0230ad208a411f82808f930d1c82a46418c82046c77d464189b21a3450c81a9142918c647d80230ad208a41dd88ed11d61f9446d907f119e13c41a286310fc215a426c88a103be30d4273828702360f8c1c988b48c6308ec140d0010abd096627884f520522ba442e8ae5035310b4242838a81b715a41dd831b01e23bea047c3c70351008e14080db011e09640118af320062aa2252c6311ca10a0606d808f04b22bc428e885f08da008c57988f120ee2b1212cc08f01b6265404780db094a0a0412c864108da1ffa320c4d71c962662140d0031fa9036e06d82808c6b13645ae85dd03ee055440140db81b6129431a838112d118d625280db04b2200c3e489a288bb05547fd8b9281b7190431a84a508d2036c0f4845d1022210c451481188d21bc628e84d91061190612c84a508d2147426c88471102392c37846359072036a2cbc51d1fa50f0683983f6874b121c0ef837f0aa506a61a4860b1fca18cc1188a8d0749036e1e081a901b6218c0aa8477094a09645638afe89cb05542c08e9d0c8218d206dc1a90782096425284e508d2036a272c4690a3a136455788670b023a743208596878306a447a81a90fc60f0441b84e5102120de0d4825911f10f060d4802311ed0da67868368835308a425281a9109a20f41ba88bf106e0f0442984e50a3e136423b88a8917f129441e884d035208a441b83c110861394234851f09b222a60aa86810b02182c1188e9d0c6608740fb80c109660e923e4c4d90f9120f641e884d03521294047851f1152214c45690769153136423b83c29147147c83b87f8913f05fc2c188c090230f9c2348810909b1294423888d107b11a425284d91c9620da3e4c4771c9506a625288370352260c41e846909b2392a0d4c4a5106e08a4068821d1d121f240d4855786ea0e044af41a9846206a442688530aae2ccc34c484d811e22b406dc4e507ce036a0d4c17f03511f26068808f115a05fc3e4484786ea0e0c46647c984620edc3e4484386ea0e0441f41a982aa11dc1db80d10a36136411481a90b0212c43208c3e8f93152c28d84d90c12181c34b865b1f463c74597445d8cee11743e4884d06ea3fc222ec45d107b0dd44b74837894a09644d184d7100e110c81888909023110c81c46f189ae11a430386490a5617744488597100d1296011808f132e008c4c784a500462012252c259094a07a401185ad09b218b44188810894b008c12c86f11342008c2d689a509b218b411486850c5620dc0bf84a5130920de26c86850caa22fa408c023111d1bc64d0822901a23a240bf84d91cde0bb438f466f83ba05f22e7c48708820e2a2d6c47708d221ca12cc259011e173c42f85ad15522bc4236851d09ae2dbc56245cf8b5a096404789650b9e21ac28e84d70cde213a2e7c5ad011e09644b283810b9d19be4568b6e8b9f265428e846d111241dc4b945ad84b2023c01189968b2f136423b81551d8a401c61c44f78b2e0d0a22ec47709b222141e1c15518710e2e23b84d90c121a147f586650caa12640cb88c084b30e2c4b88259071608a437880d108ba) (ReplayFast.packedGroup 6 0x386420a8e14843b0344114821c8bc31784108c1eb04210d9e1a2836687030e0482f4729994a105465e464787ca11bc34b86990d36191432385871f7114a61dc8fa689ff15ac454421788d2085a274c47f1f390ec62348f02863b159c46240cf876e033a053c039014d0c6e0b58f2885630c742a1831a833f067c1d841a19f623c2a0cfc529033e068415843b18c1216042f98e9d20ea093204ec3b107be260c4bb809d134213a44b484ff11190f7e2b483b307bd02761d8856909e223441b58393128e25a44bb8345013a24cc1ef8efb1fea0ecc1dc88b50f1624744c189590c2e188404980c30c5616ec595830b01d5039e36f81eb0e5102762b483b107be23444bb8969068a0e4c4a3836b07620ecc1dd83b9116a260c3c5895906021884049811d050616ec07380ed11aa0e7c6968da700663a5404e48d5861636a2468c3b107b9232e2f98f0e918b13c42ae81d71e59230674a84e4917f13d4246855e917b025c785429f80660a7a45ac3b906ae0a0c4ac43b18ad20ec434ac55d0867075c7bd442f9d6a3a7c78543b189e2268434a893309ea266c27184b70762046c2b48523086613f433a867f0baa17ec5bc8803085e15241178b750f1624744468b5f1e1510be232847d08fe26544ac842f051225a234ac23d12ee13c44d0837d024e1e2c27a899b09c612dc1d885690ac63c2433a88b503a21a5245acf19123a22340f580911d811a5627889a109ae131c23285450436310448e43b18ad20eec4b4878b01260ec47bd8f2d12ee138c27a89a106e231744cd84331e990ec611e896909b60ee44ac83b32026046c49983b104621a521d8c3b3202625a41dc89590ad23dec796897709c613d44d08371133610cc1d848a9844a40aa451c46708e22a2a44fcd5f197e02b46c6486383ca070a038cbd306310006038800090bb0c0c00f485b820e040c0418b76834b06040d248599ae232447928c74909b3bfc09b483183d620c2423c5511b7d20fe0bf8b14907b37c46818db29073384c71085511c4520de41b8df31a16066c6dc4837906e065c0ce8d06906f33fc0cc8db4906708cc3f74831846608421f9c1371dfe007a067c0cf07e520b60138ae6904b004c5944817971e040a408c27500311fa63f28d2f18f202c469247e58f4e322c05b8d728f4f02ac0568c928c6b18d43f5479785f6007a3aac4dd1f311c7e70b86f19c5a154471844d189a224d2364c233121d1a1e23c81aa8b6305347d545658aca326c2d88dac8cf707ac6154671829a17b2321c9f5046626d231ac8970302241a2b2c6350ac918f66f18dc502d632fa2f7c2331d5617bc109463582ea05a46524631998637fc0b78de68baf017c76145cb89ba2d522d6c2331225083e119820e871b0e0c1c645659baa16c465744e580660282268c233123d021e1dd8fd6810b021404384d4896b07fc288445d812a18f21c5c38b1baa05cc657441783d6245a1f9c35107590f0e7a48664876311c45a7438b82e205ec65242e383c2312a0a2cb9b0e3e0d3c17f40db87620e1c1b98a42811f023c06d810187120df44af408f915a0e2c080856513420f9c31684d90452261417181e9134a023c4bc41018202036c20b83f282030e2c45680db0202051420b83c2828b0404011856d06d6105c0a281e9098e143c21587a7070e21f20a2c101082e08a447d851d09b213940a28387117a023c4594145916a0dbc46d4101882e04044b4893b06f6051220bc84300450fce1f987f68717036c1b5838b00450fce1c38373104d0f0e1c38373148105160a28a9a87632a641bd8a38874b37ec24a8e30871715a41bfc3bb07b5085e1f383f881b7036c1c5821703d222b431a837f0fd1085e10b80da86ff136423b837e871723ec45680db09b20ec410b84d906ff0f0c44642178a3a2162080c51b0a3a2ae206dc0db020207a4269821685c713644c287c91cbe09261d289a4842f2e6c447896b2052085c04a81f8842f16b426c85d68353010c64e4101804615b436481a9042e008c11483bb0a4e3f5c23284c7071625a441c87970202260a10bc02304520eec2938fd708ca131c2698b9b210a0e2c4b4821710660922080c34702010926502885b148e05540ef8287087e11141fd4217a0fe23841a281008353008c11483bb0a4e3f5c23281f303d206a409386710c62030410b80d11fbe0924171815107ce1342171c885068e20f43f288bc8493220437887f68353008c11483bb0a4e3f5c23284c703d206a441c824907160b8c1bf81550a3a07a43aa438b8ada0e4c6034249910a210c12487fa86ff19ec14387f285c7209443e4249927e0a1c04a845c8353008c11483bb0a4e3f5c23284c703d220e40d487f712c222042b682490856143c1c9843f127509260aa83e70a3a13644b68e8b12be190c2768349096906a60d487f6847f121420b41a987ce08fc0d48880847f0e4c4408927127605540ef843f088a3a2a0d4c15505c5051621f84870715040661a8287128d036e06d8101102e08fc3168229035223ec0a287c90c5a13641bf868704910dfe547808f14e106a631684d904522a6455d81a9011e2a920d4cab715762a64276822901a20874744823102fe2312080c0db0352040401183698ae21b220a3c4ed06d2154a080c62d0b5a1364114810115a22c4404788fb15d10406080862d0b5a008c1dd8229028e)) (q (ReplayFast.packedGroup 6 0x3ab2123c5e1048d02ce0598c6a913311bc54a479191321e4404b89b689fb3c2c08e84fc8c1b183470149ed93da024c04888d6958f34c4636817b1a5117de0f581510bed2b162769024943b0b1450e48bb88ce22ea0d2c46d03492b0e1d983da811f0fc4047400182220002525c16f18490cbe1dc832e93eb0c9452545298ada14a248ec04512391c9e28f8726814f0afc05348638456218a2fbc4690bed231e23488c68b9f146c2e7481789b63fca3d3c533102d061e01d818686fb02bc3d340db86fa036a17bc15d02be04ec17b483393ea0b0c41949f593ea0b3416b8cc693eb27d471b4a6d877211ec14a831886af0f941ab842d174e29b255fcabf00452b060f08a26957f11fc73244e783c2139a55ec3f108a512e625c8f54957312541264ab385d61d7c1744aaf889e3b7a556c4890c8e3c82555c57107760f8a0f7c3b903dd278e04589e294bf136c52f4aa988fe2dd2550c4730b010fde2708f3883f70fdc74c81fa9523121c2448b0c945b2c3c2428b108fbb014c72a81aa8ccf0774333438d89b2136c519437d87220df41c48a2c82170e340858a3106f62a42151c0330545013602687dd19d907ee0f581fa8cd73d443354a9d82a23d4436b4a9b9afe02c465244a585de12941fc4a9789b62e224d3c4d7134d2a560a88a8d89ba181c29586490bba27c41fb490989ba2422545c095108916fe24385be86af0db41ab4a898a364052543c295081529fe0198fd90545013602687dd1aea06746c1401d80e6007479e8bda8d2301340cc883c84f709ec159432d8d22158217ac32d05e929e6018802d020929de0c085d694eb020c06b45ad8b5a24a2197c4b709820cba333c44108e612243338f8094df13747354a6d85123da20d0c11d01220682531c46f078117fe23885fe94bf024c5c44a4f949e1e8c04888ce949f024c04a8774871f3dac5278389071e2a42527cf6b15923dac1c18a98913f227c5278d230176321a527c0b5015e31d2522c571045a2e724fac83305a233320d1c1a309f207da2ebc4672105116e23e840886af0d141448356865311fc011431388fe175a0b2c327023217f20b1c09f10b1008618990808007000c52281648007336c5318cdb00060ca40e58ce88007336c0018a5f19b2293c630803702c6008466d432f88fe3a12010c1c913e9000e0e28a6d19ce072c67481c719ae1054670840d14de2f4c6718c6119b2000c75f8cde8007116c197802105a2290c0018a7387e21152537ca6d19ce0b7c6728c0f18c129b6630817314c7071c66b4a5f838a336a0dec325057e06f23e7c2730f9d059652f8cd682c701240b1816494bf05bc63049f593ea3372527c07918c1292e15f8b1a948b071c66d81d51489061e1978186948f01247724a45892a33a24fac11519a9246e2f182108f9f0b747b64191832217d43e74833857e0b1c6644807926208cc48d47f18fe220cc40344d189a2269205ec0b5017602f468e47dd8fba066c0cb8cee8fbb33ac0cc8d768ed327d43cc809711551d9e3ee8769012a1d9a3eec09101261f72521c30f0612338a150c4e1054128f61cc8c26947300d41524a2f89be2efa50ac371147d27ee26f8209166105b60b68dc91bce05ac661416d93f605cc0b68c9a93f736b40bc8ca48c630e2c31846798cf227ec63e816f1a9127ee50a817118e120264048a3913f628bc4048a3913f6326251cc80902ee05e40b68ca2945f05c464a4a27824a3d841eb4a21845a027a50ec2c71ebd24061518017120127a611989e88b2f11ac2cb4a1b812e39ea50cc3bb03dd28560b9817b1a8128360cd81991a6d282626c8c4c940711fc73449ff88e630424fec0ad1ab10b2e21582cb1c7127ee0b9817b02f236aa4fbc9f713f6318c0cb8c6693f706640cd8c9893ef319464b819d19590c7e5e9831e83eb005c00a81f48a5b11ec2014443838207140e143c188860f020f7c5230a59034e11380d3031e3c6a069c01901a6413a046c1ef011a07e24f9c4e113e523f65a282c7189d10960e3842491e323f40a787ea8fc723c40a787e2939b00d44e682a290bf05440a6885e87f705441fd49f3836605724f8c4b103ed27be27084df08b10fee23783fb0c9a177453a8e80905f11a441749ed8f5202543bc49eb86122d1a4f4c5211cd508860c78220878305441e049e58a3e16024f0c47d080927761688e04847f10d411f4809901232ac64f4809901205bc0b58dba901336c40ba8dd883db07b40fc47d5864a0ca470441038a861514081458b802e003c1148f1a85ef150c2a381be800709bc17b8003051d155640481510fa9102e23d840a855f147423385550cb60fe4157849d0b15155634d8607093615524c6c447131927260a6814f11f9266e4cd8889029a1ffa4cdc151029e1f4a4c6c441086e2c1246cc98d017a23624c6cc9d01663202499ce79164124b6765818a923b01240238cf2920f09dc15d469f9f2e078434f490387660eb227ece9f1d690f0627e84a3078113f67a184fc920300d40b045a98b52188247ac48917da23d432288fb8462199477448f59f2e3bb4335415382a617b2477c697172d03ee20a84111c5103e607d80f891d711fc0f3457f84de00a42bf467d8cfa059a470c2bb002e059a2f0c5e10be523660588d7a91ab3c2c468cc5317d523161188560916b02b46b548a99d4e19fc2fd8f308f17) (ReplayFast.packedGroup 6 0x28c25a0cb91168127764ee82d7059a32c24eec9dd196528ce6b68a3319a11a1e0298686971f3cac0b58da285ab2e6c16a8b8e9487290c60a8d6682d331bc0b48c7097372e3c16682d7199522d645a8d92971f2e3c16782d119a12e660e981c704c52c7e2b78b1e972f33241878c68972b378c05a8d7e97272e4c20884131c552e4e6ef840f1bd12e4616b82cd194d28fe51f8954971f38ec16c8cc884cf071c0e98266971736bc7978c9d02de36e244ecb8b02de22725c5cd45015a36025a0cca905a237aa480c401120128760cc8b4085930b240b78deb058237b2165c2cb1439166e2cd82bf0b392e165c28f3e91cb239472084951c192e261b28e2a970f112c76f4b859c363d725bdc3c509d52dbe0198e7505450fd626d86070c920a1c1fa84af18692d7648382e494af119c304445788f6115c20541018202295c446828b12d1295e223846714ad2c462008b94902b077440a4b05965e071413d4ae582de37d2556cb9510220c4a52bc51d20ad1f5e0a8814f0fad1dc604980950ee128ee0768a3a94a30ef452b44eb89d6294252cc3b716b91e9e29887a68a5b03b452c43ed87da14b2555c0471609297e0e281c0833f13740cf4a558a3a3112529c56d0969191e2208646814f01cc05344a588d61292528c44115591a460ec8690803b0c2c00e457f809615fa526c5211d2108fe277823e948f381424a8e3c94830e3c7174a3f850e2532519c0ad1b2927c629b853b037512362468f1680cb06cc03245578aae27c2511c487160d22e67f188b8943f089c00a800d031a3c6a403c807133d27c61c48962868f0d1c73349db920e0b9a4ecc4f51fe90b2e16582c5059e331a4ebc4e108f607ba4eac09f0005202e290851d1015270e11783f68a5b0a4c296470f839a270a2cac3eb0b2a09cc38749d3877615c474d49d188fa3a124e1c1c70375093e12789c29357241c158406980d20baa477c097152d23661d9854891732b9456b48b79dc6291a459c07f109922be0dd8a85037d1f7623c87dc8beb17b42fa861491370f1462e861911dd1a4e28d869291272dbc50f482f87720f8a3cfc12715551b2649186c9129512e61ba84b8834307840d0479391b21e4c6ce80b51add1e4e46c8c8e89cf07241324395892a33121c6c3e515390c261c6830b061234321c6ce1d061e34421b8c0dd020909ee117837083eb07d413d4355868a297a076c8931e8e03b20a2c5830c9d03b6519838d146e03b44ec846f028a275c52880ed028a27641aa856709be224c51b8abf13a20a247c9889a828b03b44ec8355112605144ec846f071a28dc5e084e6828b137c2b383bb14ae27444ed8395028a2752273c793012631744e940ed905e03b41c6879f08de22cc4578123146e139a459c46f135522be2378a3715a222da3cfc82f01da0e3451b8a4d0f3e22bc52a8580915f186c5f58a3e904f048c798479d9ef21b7a076c82f06aa159c26f8893071a250c45783b9155228dc237860b0c3e16e43ce8a37023a024c0768c5d1166067c413479d946e1e7480a8770915f250c1c68a3708de182c30f893905122dec4f88a40905f0d5426f88930ace22e455f8a2308de0e3451b88af08820cf44174a2389be224c2b38abf149a0cf451148b986aa224c26f83bb0ace22e452b8229071a148c0438465127228dc305861f051227c449e48b99126148c114808708ca22e225cc3bf097128a6514833d14a5295e554808e94a3182c30f87931136025c5f589d29127224c52b893a811302241d7482f8f8a20bc52848b9946e28fc80a88b8961f11fc7434245848a05fc0ec8eee94ab119c52a4acf88fe3f8252bc87d01ce24f2519ca33116228562378a3715a126ae51b8ad10ee119363268f4a912728dc4d5846f15a2224a44cca3711310d56587835512910dc623f805f03810d561c68a15146e0d547e3837111650d5623786070c920d545c289a686ab11bc56783551f8d285652a8b0f146e119c52b8a1520ad1936588864c9413120c5044a15942a295a5bdc441105d2dbe19e8a30872b110414482ef072a0ec2457cad1115d2d7e23785ca946f1474446851d146e12b441a8a4096bb08a45d84b5588f639ca5a7c0ef02512d061b283e091eb10b447a423f87d208fa146c26d05192cf61a28a96967338946f184151c612cce2358e7693ef05a459342619a82098463949f186e63cd244ec89d1aa520de7b38c82809b27dc41b80b50099191632285d513e21b5a597c22f00be11fc0e14b29845e11f404345738ad215ca590c3651ac12c7e2798512805f00cc0174b1b89b2312250ece3f143a333a473c2950a59205e40b81f9095a12cc7e044078a1e130c20343b187622f3410b47e390be1f8a472c493092e383a46ec8e511ba239a58cc07300f63422588c5d103492c3e2208f6e961b065c67e4b05808a012c67b42af890e0aba579c22704352bb61af8d8a95d337e41b18d8495cf09d414a82fe950b00b40af4a658a3614844e749fd93fa32e2512c4dd012e3d5a1f0c9f507c2016247cca2514ca0a1c54248dd91f20f1c46e4ae5a0762bd2186c30d06120fe2571ce8f09f52b7e11d8a91844a086a3f6c14f0fd903ee71a80fb1bcd28365068002945b2a445164add82a23d04218906e95b711bc5684ad988e21a12123c0c1048d2b462208a94959f135c7a74acb889a3c7a2f0c5f3118a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1626f8567157d0bd62708518852707740a784410c9909c62b784510d1d06c62478e34820b04140bf8fda835f14340858b8a830b13cc1cd413589e6143a099c7710f3602444584113840a30c2088c40b08fa008427081110456152418a88628223138423e802113c23c7c26184cf0cfa07fc0b6407f86de3ac203ec233073d01061dc83a0804b1214189402180420fb429283051166007a010c53108fa01fc010840103620c82010c07f039a091c76586e3099a132426084cb060e06544088295052624b42c78599007600842bb802503a2168c03e8113008100860e68599007614941838021035e06b409b832300f6125403e8f6d0b3a168c13882f5022604d203fc4c909d214cc292824708fa04440e08bf9079a008403f41118a6211f42008321048e177c23e85310802065418c8185094214947468ee105da24b40048137000e01ec2cc807d064a04cc0eb80a9041a04442d04185848e0612250c1d500f906162ef8184862704044d04247862612841f68247019e0c12250cb111609091e0ab8b04833f04740cf84a084231374290847115b21a34295810f02360842122c24701163c2c2e985d5021e17cc1228b14848f0ef402f822f17e2041408d8246829711cc0a5481789b6205a108c5dd042118ee08f863a88f311e426e858091a7137428e8a55096239ea3b5c4ed090e1daa436ce3317123642408c4e1081214bc26a46958eee0f044f6467388020a722cdca310f1910a6464814d107509de2b484b70d29067626c88d2831706745cd4189966a1faa0c3c15d178a042608489c910d904260a888f081bb03740088525002a005c0c3810900fd061e06e83f30a4a004400a801702133a34408859a81bb03740ea81c703110376293801501ba075c0e880a900123ae40c5820d121d03762cc82f90a4a132426085230a4e005403e8a5d08520aa413b8007003e01fc12081cf01ba094c09b80090212061a26bc4d70ce63a0a5b1cb6316e130de11684e10a4615ac28c4aeb89e62baa19cc47306712b367548f0a957b144c279845494bf13cc61b445d824a117231dc3830c75178604a83831f9a17820d2c1db034922e62338a54914b1374620481b83ba0692338c9ff17ea395a27cc4b10dad06960a681a509f219c20d4c1e103ba206a0acc37b0351055e0ac815700311f5e4438881028e220a34ecccd06c2322215fc2bf0b22180c771826d037a0a3c2068abc8c7f1f5c452814d103517d629d853714be079a05ec0bd11722b322acc1e10be90e7e26e852108ce121c1578c410d0a1a5c0878559073e20c22ffc34506de17fa0a5c14d1499051e1b683c5068a2b140a386970d3a186431f814b18b931362d58ebf0631312e2b88a3a8743119c1d083f8987f052452641f583ea0aca51dc4e1187d28c604b896a8fd313747ab437d88360ae218dc8611cf102f645c8a30817302ec18d80b51a4102ce3f480bd01660df405c8c7e816702f40598c6c902b078440a4a2b8a4e148c120801f05da02a436480068a5b03b42968a3b145531260968106946719e45198c49015e02ec64281711905312644e8ca902e232ca519ca33015e02ec6464c45839a071c0dc4c3f88f6394a61ec1d303aa1cca199c3350666389a61cc9bf1c4919ee26e867a986f112c2884c3586d61e7c1c74c31825609925ddc525076a2b3a477c46711dd18ee5dd863b1c0530b626f85230ace280a13cc907056e09e41d54a6d86de23ba4edc81f14da0a544ed4c0788e610dc2448c06984b11cc603cc3706712ac626d84dd116114661de85188f8f1f1c55888fe961712245854ab1812e2ac2469c4db09ba234a59ac849012e1db23ecc151029e1f62407c151101d28365f5863b180d1a061e284ed0a363fbc59a86808fcf05443f3419d800628340ce8d4a9847146c7f742698a6e151413443a185da0e8260fc4ed078e1a221fac46f07e923e647b838311ad21d651d8874850b0fc447c8289050915d626c85749723063c2c54a63901e223202dc3bd00b63e924f1cdf51b7e05d465c45758b0241ac5c8408381061392234c4c11f5910f600b8fae84233c2c4f18210878310f4531857508d20f022baca6308d214742ba4a6394c622324d1c09d1345307604b8a92982b0a241ad4a358a361602142c28514691e7604a879c94770fc451d48f588de23d2527c0df149d28ee144828514753046116820504c5303e1168ba69367148428e89b2981734fc6ab817518f9269e17083da89f7025c77e8fcf09f515d683c89a6889b11342ba46c98b5a1b241558806980f0ddc75b4c0583ba36e25f7c1e117dd2fde4e289b506da26ea57cc43715f10196016806494f711c453d48bf8ad608f445f4bef83ba20824e3c441138d2fb6424876d06aa2152252c3e9018612925edc85500a629c25e9cd9f1afa02c464f43f5887e0fd21c2c47307092f362338c1e97933a9476c4bbf8392158a5bfc54516fe1022393c2ef0e4d2ec64248a6900a61ea24e5c5210a3a272a5cdca0d1a6929061cc8a4088330f9420c4b5d96ba0c623e0cb9b176204943e04bb197361e625d6c37306a92e9e2928ee68b5b16b44bd46898a361a225cec487157524464b6892704662442514ce4314512e6e08f811d141d236629288d8972313647f44ae1a0a22a5a518cc3d15c1085e10b906d07f1288e2428a2293fb27f46c447c58f8a) (q (ReplayFast.packedGroup 6 0x25142448f971e42126419f8337023207840648b83127622f411a423d8856250c26e829104ee112c4a28489064e1fcc11e892303c2251c23386690b110c9e3be8a3708e60534512893a847b250c23d822b00420c8c4a0823d127509de148877d085625245da86750baa186413b814908ae09fc778893a84ef1df413b81fc8523091c3f9814d077a11ec14889230ab2243c080851912910a4612387f3029a11cc51b829109ae2522148c56f052109de04b893a836306c411fc101129106c64a58a37047e09dc0d882910efa024419382ff0fe50c9e5dd8021045624fc51d893b0c76250217fc4dd154205347db4291848e1f343f9890f1036251a0d8c277129607fc52f8945091210dc0d84277946e15b44a08277121224ea13bc467128d08fe4a5893d127211c4544893a847b051c49e421787d22cca101c49b14b506c62e281b083070a4476b405188de29ea027c2ef08d6030c217891b1e1604342ec85d30bb6196c315810f0b7239441d38b4b01d612bc1a5834d0306014402783f9066a18da0bec4e11e7505861688d6881b3225420b80d8828b2a742548ada822b20d4256901481e732bc2868cb481e3010c0a881e102fa19142e040d9937220d44b140898f3a258a009c48d00260f7a039cbdb0f65004e009807301de240c262811480e7027c009406b80e6128201dc7eb012a2122009c08901e63f7c2b485631ef61314080899d07660eac48382ed0906036400980ed133a2f3404e8979047e051410b40138ad20ecc2b18f7b098a0eac00989030202075417684831fbe0f441ce82bd025203c410180df1632007401d8d131c4e104c1928313132e12841d8403b803a00ec58c854b07a205846788d89064e011408c806a82c3007401d8b1907a205846878df9064e128404e8997092e0ec20b0c11706620d943a583ca81e7075c04480d900260ecc5fd84c50756240c0e7812901e203cc77781b9087a0bfa079c0132012042206cc1c90ad203ca044c56901b20222079c1cb0ac503660e58bbe811315a41d98089075613141964089802602245fd84c512060364078c0f1025103660449009076615a41ed85630026073c1cd82030202241c29280f313860362079c013011240241018b190ad20ecc1ed8563039e040448383d107360af406c80df15ce2fbc6fb8d090faa128206cc9ed084a2b9c6a68d4f1a4635846ae8a1d1ab5022600985690766149404489c30251022608a84c512060c740ea81d703a2120c176856901120bfc7e48015002203cc06c8fec81e7004c080899d0236080c2b2810113962e840a4831307d20fe432c865f0cb63a742fd80f3115617b44d440f396f22f5c42440d99d7a2dfa044c01313ae03cc09440138ad20ecc7a3827707be049c11e88bf01123f7c7bd856305da072c0e884c51206036406a8013001a005403082ff07b60e6c0b0829516a905861b588ad02c21a540c5880b17da0f044358b4310d109de1b48351076609dc587435187663d1c25e835107560bfc00a80d486a30d4406a44bd845615a41d98903075e0d3c25e82fe8b1f1a2c1298fde8aef15ac788453383c227a228cc52704523f5c0114135889604d2280c3b9155113de04b88168507317479b82831279139e5528387149113661b78e24899b211c6e344c995ca32e207dcb9301f511d63f6886f029a23fa222c33d129910ce19e895c884b27b44ea42cf859e31da20cc09301222202205c88311220f1c44243a189c227421becd3d1a8e05ac63d427b812e1ef2082c3bd045e017c082827a86470ee47eb42a3998a05bc700428d8e523312134c44104d109d628d8ada84d311bc0f08adb088a12a436b424d88de054456884ad183106be0a787de821304241e081e7035206bc1048caf016a36120d7c1a9021209a4280867f0bf606bc31f824d03ce082465780b11b0906be0d4815d03ce06ba134c4470213079c5f7815d021206be1008db6834b2a345314199941e2bf443289c5034a23da0c9c10117dd04562198bfa814b20242b2844f035d020604080a519a605d46e840a582f605dc65040819c2232dc0bc8dbc80db151429b84e704d100f60f587a48067072c21240279c9e23e200ec01d15363684013832b1a85009e2668ca4803b00746bf80391a0201cc54d8da1194a02b46a181c91bb6009c0948b4f01be00f2013c0271bba00746bf8ca5015a350c0e4803300da2914052406d803a2a6c6d08d7f194a02b46a181c91bb600e468080730256037c077803d9b3602046f28327163a07146e9401d994a2e546bf803d01be009c6ee8ca5015a350c318801d1baa1f3c205401d85c232946808ddf00da0a8c22a8275081a00746f0403d804e37746528dd5092e379c01e82e11afe02b46a18b6f00db10042b2403d972a3292013c3a11a02009c0e48ddb0992329401b8073008a00f406f882d0b1a17f408a8d7e807b2a6c6d081c91bb613246528037061e01cc022803d0c2605946f2403d83260f440954027994a34046ea803d0c0632946ea8d01004e00f6187859100da12540cc83231bd1009e6ea8ca5061e009c7718a4b02f6133401e8ddf172a0b7c24a837d1bd100f61368325007a0a344fa828f09de11d43278495083113360568d7e8997169c05f44c9864e3792250c30f09ee20b2205c4951bd10e861688ca4873f10044e6432383a2374a18cc4d917bd) (ReplayFast.packedGroup 6 0x3dfc0108a0281df16ac158400180fe35ec06f8c9d01623674129825f01ee03bc6e68b8b1b7233fc6cc81cd000236d209ec127016503760db80f8814705744cd8d3a810308b42b7859f05e901a6051808100d225dc1f383f1153901a6034856f09e6143c22589728103028c04f808100d215bc279850f089e24f402188cd070e31e2040c0a301021dca034c0691105020604988cc80d3028c034897512e61e041f28091153901a60fd856f08a2143c261813f02b6123c03f89e10146027c034813d04be02bc04081cd009a0374428434b84be02ca09fc07f1efa028c0fd809f08a204f412f8a32827b028c04f80b2813711441a5850e80d307ec051856f00d2026c0e681671efa071c0078063079e0182034c4510a1e130c47380691ffa278204dc0a30876026c0ae8f7f087a177c016815f027a04fc7fe807f0146137c5dd83531466141c20c857909a910ee051807f013e02be059825f015d0f360b481cd02ce0cdc1e6800f00c5106620c877f012a1dba0fdc0a303f60fc644180910f0107ee49e80430146027c63c838712bd02be0578b8a8147028c2b783f103f6028c227897487e3143c2798974835f02e40d788de8173054405c41fb8f3e115a051c40d03f624f41f880a308a90fc63288ebf05a9028e1f881fb127a137c123847d0146274c2ac43f183f624f4441804308761fe41f8814d03fa17642e1866e881705fc56f432f8a36301a0fdc32f08a210ac44181fb07e302544af41fb910615bc26f897307ca11bc0a881fb0f3e0fb44898abf06df0cf44a7432f881a1cfc247897b086e12246cb8cd3016a390213cc43d14720baa06ec8570916214a051c07f01ba167c1298b1280ff028c254856f1ce21a2c4418891065e2224228887d04f23c8434c862700fe220213cc0a311061a2c254887d0682221c1558b1f08160ecc13c80430d390cbe051832f110e1a2c44884a90ade13ac561840a865f028c3458891095212242b788830a26138c323887085bb3dfc5bb40a3865e12a424480a3091a15bc738842b0a262c7c345836f08a20b742b1845b07e23c8434b869b0baa161c785833912321ffc11284d71732123c24c801d02de0a321f8c3c5078e26244bf83b3134d0dbe1b7879f013e227a1b7c51907e215bc58f80a31d7e0cbc2548e7108ae1a2c1b780c888af156449e436f8556136422b432f8ade39c4345897b08d20fc422880c906de12a42b7868b12f639c422883f101920aac58f832e88d31a2c4cc845b895212341c640a389521a2c051897b08b626641f286d70c96187c36f896c88b715bc34580a312f612a458f8e7107e2114406482ab065e0dbe1b7896c865f0ae471240a389ba12a4246856f0a26130c58f8e710d1612841f8845101920cbc22d82ab068211a42a2822d0812028c75e82b71ab90cbe2b78e71094211442548489091a10ac289868b07e20324197833b129d0cbe261847b081205241e187f9065e15661a0897087870f0c19c44a18952122428d84dd0ade39c421585750ab208ac25045598ade12a42b18575091213742468e710856144c2c081fd0bb2161c19c85590ffd16062b784a90ac61374289899b0ab3135c2ac457589ba12a4246846f0ab208ac4cd866a8ac725cc33381510ff208ac47a4559895212242b78e710856144c271857489af1224237847112aa0cbc4b281471311128661287fe88d312a4244856f1ce210ac28984e30aea11942398aa708d20ee43fe445b8ade144c24684a9068212842ac82ab09121374738842b09c6130c115845b0292158c26b857508ce25a22bac51b0d26182447d45638c3a188432985dd1e0e2fca2acc51b131225941b78b3d0bfe11cc4aa832f0ffd128615e84a089af0dbc75944a9963e135c4c583410ade39c458f84a908a22512254c4a9091a15bc738842b163e1a2c4cf899302a2146c23785748a3315bc55e8e7089af2c7c26b847108e6255c58f856f0a260cbc40044d78f3e12a42b78e71163e1a2c26b845112ce267c4ba851b068a1e24536894489af2c7c345899f0a3612a4246856f1ce210ac26b81510ae9135e58f8992898b077434344bd85121f6c60a44a9963e222a250cb1f0ade29cc738448d891a025425084190efd115e4b18b7b08ae2592250c4a9094215bc28984c11ce2137c116879f097a258c22b8965088a23d4501899a897b025424644a9891a2c7c04a8966891b106424644a18d16224404a896c891b2c7c345876f1122222c3cf84890fad115e22883411275105e1b6856f09be110c22b8c591406105a22bc7ff111211cc08a4443867a255220bc09f0eee35aa05cc14d109d02be0b480b9082e02bc41b42619b0e02b4659416984c234cc0b4441781723c9a1f7c1dd07dd104e22885c486bb0a1c1ae43ed92c61e744b843df8bda03621ecc3ed08790f2e279864087630e4c2b6845103fe39c21d3c51d14ad0e7626e8a6f149a14ac0ec81490bd220fc0dd435188ce3e121a6c3bb13850d2e26188e6867f14dc22143379efa311219ac52720090c9e276889a85230f64196427788e62dca11ec035120108d604b80c3118a246a0d8c24101bb149406e885c8193252c4a181b1047a24e411f80c9067a2502064c0c90efa13741dd856d08962514244842b146e30943f989c306d228aa064c47108561bbc37684dd146e3e2430485811292199434b8e9d0896))) (q (q (ReplayFast.packedGroup 6 0x11c02286a1017a1b0a07bcecb0dc503be26f821511b2011c0228095171a0a0c35686210b762dc2075c3b9159d039602380450d521cb405ecbc916e1002637a800106d602f40ca86a5045a0024062c215010d002602486e31e0a002205ec0b30b6a3a7430d80bd012e3be205eced90db502ce0238045012603aa057cb710dc9028e595874281031bec04086f901461bd2052c3970001028e367804b008e2cac317861b0189026e2f186fc81031c042b784df0dea085460786fb0d4a011c022811f0126039403fc5b50c362fac37b4069842a2e9a032cd4f1b0a02b465740518046049c27f4019803240cc110404d93da34aa016cbcd1146091c5d0402b96d62db42a4400180a215bc279850f0056107c03f81d5000200b402683cb026a0a740858833128602cc12f8893148e0a2449c406182722a12015c051005a01342b783cb021604d427984df005605742cf822b00c206dc0328f15115e0c6c6078ffc80c315bc028813507960004016804d053a042c05e8b9718f2253404a887e80570004057807e800301342b780510796042c09a802d1442027c2cf82dd000203dc07f802b17ce06d41338b8a800301a42b78051026a0b741e5804d0216027c016829d039a0184419894300021f640f281b880d301fc2b78051026a0b741e5802d009a0a7408580a504be2e3c5cb8cc9147e24e2028c04d005a01a42b780a300a21144077812b12c602544a080811fb20a7c04d412b81460144228802d105103be443834110f901460778881111203bc034802d009a028c215805110fe0d5c44540ef80d2028c215812b026604f423780ee827b01a4026802d014610ac222805082672594034804d005a028c215805101ce04cc19e89ac826701a4026807f005a028c2158051082e0f142838ff5133104ae034802d009a028c2158051088601a401680a30856259c2378151068a025425e895681df3fdc806864a80a3221c4b180510dbe187432480ef15de29f40a882891ec503be7fb8988817b01fc059825f1139028e2b7807f00d200b402680a3017a03bc13c82e905d609cc0f180ae81df042c14e82d51286110471d87c50a5a2dec14240bd838e075403082e902162392051cab30ade143c261802d017a3df4051847d08063a5427281be817b01fc016856f080e3a546f784e502ce02ba051cf7d104a2ddc0df409b826a0adc419406191c213cc20f850e809b1e7c20c804d00c215bc09a84f30a1e10ac04f809b1286226443e409b810201a2030c04d05720182040c04306f631e2030c07f013e01340168061164a20cc09980b304be09747fe83cd00cd018604f804d005a01846f7816700fe00b405980af04be19cc5194061809a018403f809f00d23df441980b304be24ec1b982f680c301fc04f804d106602bc09981cd038e0cdc0c587f2809b0f740268bab07660eec298828100fe137c0308167173e23840a1886105d2141c26a406180fe097c04f8168809b01fc5d583bb013e0a040168f7d07ba097c02684190cf10136228843d14720aec172402d814615bc03f806901020ee4059825d005a04d4294847b1476313405e402d814601fc0168069010202cc12f80ef013602bc0e6813d02560a040b387d3001e0184026412b9336056443e40a3813e0204077809b045a049c2f887931896266a040c069005a221c1bb812b0102028c077802d0fa603bc0ae806906ee056c077807f04be3b1c5c581cd0099028e03f80ef005a02cc051825f04c207743e9412b813e04ac059415b93361e4a077c02d177603bc0fd83bd013e01a444383770166163c46e88b5062900b601680ef87722eaa04dc3b900d215bc0ae81350a5211ec626809b017b167c2be83630b39026e03f83b90ade312c12e83e2805b15bc01680bd01de026c0ae40ef8ade02f4016815b056203bc034899b06a608f2077c47b08a22f0a05ec02d02b60ac408580bd01de057c11ec4191a75057e0a687671aa605d463c40ef8562057a05ec07f06963af42b7815d026a0adc7be8a33047a03ba016c2b10ade02f4016850f09e63df40dfca3302bf0d2c03f402d852e0ac405e815b00fe15bc016813508023df41a5810b05ee0c545a0816f13b903be085883305ed00b6158815b017a11fc0fd829700fe10f482285311776137c283831b02be00b4077810b04560c541a581bf039a0b2417b4315883231e217bc133113a31e214bc1fb017a14c45dd807f09be0a5c2838451089e0c6c0af8bff005a26ac1724297856207ec05e807f0ade143c26188e705d60c5414b834b05ed02f623f8bbb02b60ac4115856f017a2f0c228810b0e1e01fc1a58b8a817b01fc05e8fdf201209440ea8169883205a205ec419079e054405e8c7b06fa05d40e38d54879f01a469d835386e60ddc4b141fb80d22b3c2d1859f06c215f20adc2b100fe15bc26f822d077a2afc0ad81fb17e22eec02f825f06e23dfc59741fb80fe056c2b780690562137c55f81fb06a6057404a896306ee1f9412f8c050fed0d4e0a68151151507ee0ae81fb1a76347c1b08d3c856301fc04f84df0ade04fc034808b157e056c1a981fb05620ddc1f643538ade137c501805f165e097c3d342b1813e0ef40ad84df0ade2afc04580690b3e0ac456781fa8563137c2b7813f0002027a0fdc14d02a2217c2aa88d51089056e0408271021504fe04f8b77104a) (ReplayFast.packedGroup 6 0x267202ec97912e20e044af405b8a422b6a026c963067a2982025c08b02090126103809f025e1f04026404789b614aa022c6c706163e3a004c545062e040c0418106800b040400280090dd5001602580490d7200140238045023a024407185b90bf23cc2024c049029a1b3a024c6cf09ba077c0228049034612b407f4005800a1a92025c047009601742d9862b00d2016c37c405d800a0174352406996560ea41a4873a80bb02cc37a405b80ba01a4373806900b6001400480130d461b4c4438b3f024616e42fc8b651fbd01a602e807f00121c9403b80690eb22cfc2da87450c36025c5f5874c80d301a402e8715044e016c00280f7013501fe00986fb00ee002437586f5167e025c03f407780120014353805d0d6e004c357805b0ace13c42f086aa80d3001429080690d46137437e85e90a56001423386b280d301a402380450102004c443807712c5020602e8047008a1d1404085e70b722dc4373408180ba04aa034c05d00d2016c0238049167e16cc08786fd042608c47ef86e680d300140048047008a01a4353407796c61bf2034c6d30dfa179c2dc8b710e31017602e8069009601245d1865f0bd201dc004810a80ef012c0248ba30cbe17a40238bb70dd101a6004805d000a011c02280490d661c443908bb70bce16e42e6888c80bb016c00280f7044e0174034807701021d4c04dc3b3042a3f5a040c22700b6001407b804b0092119c5d184870cbe160c2dd866501021abc2b683b307ee23cc3584081808e011408e80e880ef146c0408467067a01dc3544081867a1cd203bc04b00922cfc2db85bb0cb602f2034c05d044e0024390871700120014235805b01ee012c022804917460cf432e871d0c2215b41d9831107ee0cec35f83da80bb146c004804b0092017439084671746196c15386d280bb016c1da800501ee089c23f8fd700ba133c1a780770ea61d241e284ed00d101de025804917461954233851b055e3d64342823109b6034c274873c80d3012c02480810b7e2e8a02ec05b076a001407b822708fe3f5c1d5806900ee0174040c6b30ea6048c59f85b30b7239342fc8ab90aa501de024849b09461bfc24388b880d30ed400280f7044e016c23f8fd7009601a42a782af0d661d4c0918eaf167d01a61da83ab00b6001407b822708fe3f5c02e8753078a1d2202ec2fd076a012c024846717463e8432a823101a611fc02e851b06420a6c0ce868480b71d8402d80090e46001435a804b0092147423380690c161a142dc8655167e2e8c3ab80130ec901a626e86e480b71d3c3a180050d6a011c02280af008e012c2d9862b01450016380800901020014011831d000a01dc374800500d2012435d8047013613b42f7805a81371c6c00286bb04660392034c31d000a01a404d80c50d8a0f1436140c5800a0c74034809b018a03641e2870a818b001418e80690136011c02482130bca196c1ea85e90a36031406640e5808e012410985e507aa011413b40cd808a012413b8720818b012c024846d017b117c24e852a8137011c02280490e4a1b3404d871480d30c740028133017a0f1403440bd8d9a1c5402380490b621b9a04dc0e5042501de02280490e4a1b3438a80eb0dcd01a6023804500921c743ac89170d8a03945db405b8b621b4a002c31d013601dc022804b0092341400281cf1a2d00160258077008a026c05e8d1b000a016c0348d18817b026c03b8045009601240e88d0480ef016c002809b017a01dc48e40bd80b600140e881cf00ee402402d80050136011c0228cf919f633d4034c55102661d641df875080b7026c02380450092016c0c68cf280b701a402d821903923bba02dcb91019a026c034822f09be2afc1948aad00b60cfa043c963012a221a034c0050602026c022804b0092341455582191fbe026c022804b1556012468282191a2e011402580491a0a074468d8d190aa202f2002c09b00d208541db822f01a2296406783ad16ee134c0e181c9000901a60348c2d048e06740438069048e031402380490eb61c445af888c818b012c0248b68810f012c024875d1eb21d8a034c22f09be021c2b38068810f026c0238045009203140a1808719e6073c67a833d01dd021e06280870287011c02487310eb2245c4b184710a362edc26d89c0827b08bc0e08b77189104ce38d874d04661c2a095c6fd0dcd042e38186fd0da502f605e875881371bec02f809a81df1ce41198706818b011c02487170e0611c42e586d2817b0cf439c409b867a1bca043c33d008e012c02487170e721cd45d18ba50cbe1cbc2f480d1176e1c1a040c081010e08bc06240878096011429286e3010e02f45ac40878dc6149402f8ed1010e073c180801e810f01245be874717f902062b68045009202043718f0516a23b4477d40818012210c04086d30c1e1ae404382290da2042c36c4081818a08a4040809501361c141c380ee810308a404040ef81de1b4c35c86d10217148426d80ff808a012413b84731ca903be0258045009202545c6809b0e1a1af438180130e2a09dc2e4865517461c42075c6fd01cb17941ea82768103011c02486c10b621c22004c0810e020024116804b018a149437181ad017b01d475c400981021c04004800106d61bd407b80bd0c1e1a8c35c8fe101260ecc5c686dc817b03dc004800107260dac2b880bd045603ac07780e4817b)) (q (ReplayFast.packedGroup 6 0x2c20cdc1a3033606dc0cd81b9033a068c270815d035a10740b841ad89c205740d641b98346066c20f8421092a317a0cec1a3033606740dbcb45083a12545a4419d8346066c0ce8c4f083a1254628419d8346066c0db841d11fa0324173819d02e106de0ca81a3081a13840db81b9188e06f43028ef300b205d45ad8061178d06e624a81a2836f06740d6c49502ea2f1a0d1c02b02fa30020cdc02b092e2cb416c80c90856124c60d842105ce00ac0cd819d806a0a820cdc179177906360b58bce831705bc5dc4187973a2ada0b8c175178904a6015817302e22cb2058c8af02b900ce60b816f17d100ae019802b13dd01ae08084d0805702c4035812904be00aa035c0b10066061c06f84df041227ec09681cb186601ac5ab89f3145e05ac05ac1c7003901ae26f820900d602d4613406b87a20af416f82e1066601ac61040b5816a2e020c3c4df04be061a058c4df040a02c20c3c127186a28f2019c033031605f626f820481632ebc0588b30806705f425d84b703ca00cc0c3418b888e30ba0bec4e1097612dc26f817d00662632058c0b1170100ae29f84e10a8214d426f853d013e00aa0c3c4b7097e150429a84df039207140e5821b0abe13445168c4282fb138426f818682cb1214585415f94462c0a015c695005505565bb83708127024c506413387760552076c3c51581035e09280a31e65032606b8a3701922b6c43e40d7847e03b4278815f01ae3d6c804844b03aa165206bc94510fa035c4a381330191035e0b2823f146e2ac406b89230fe611cc4ff86090462199439984830189035e0b2823f01da1cac2b384f10a4610dc43e8923127617844a08b2901ae1df20b2c93d10fa24ec0738f47121d0556293815482bf21f40af89230a8a14dc2978543142a250c1fb815f047e0fbc0b284dd08ca28dc73582311fbd059650a80c882bf251c0af854302ca03b40be887d10361fca0b4c4410bed05960af80c9088217dc43e415f847e057c4a59085121d057e2a580c908ca28dc43e8fbb0c920a9a0adc4cd1b95044e0a687e881af025401280df023a027c1488d31013b143442c405183ce36da01ec887162a0362012c0d7004a014401e84f1020213d44ce84c712f204042a586df01ce187432d89a3123e102c2eb405189e20106080888e807b040401e802509e213d43aa8101132e04044ce8051085a004c08090290a96268c4c28935090a0e140898b1b063220144ad827f0caa010201ec02509e200f40ad809d111e119c01289d709e215a42918805069a089c2cd8c3b123d056e012809d09e2009427a899d0eaa004c8148013130a044c4ad403d89e2223c012801309e240a427a899d0eaa130c2a589a3130a1214089895b13ae00f449a8385085610d44738948807b13c427a899d07d230dc112878d007a247a089c485042e195456c40d789e2031e080896a804b0404012400d801a15da031c00d09fd01461f283e916110096278888f09e2263c01284f10da9009627880250a3a2682012c4f109ea26743aa80511742182440280250cca0312028c0c700c60144278824712f226843c6834511dd031e278896a80c7018c278899680c713c427a824d13390146278838e801b3fd40898127063a040400988a304760894263846314ea035c006801500c60c0c4f6842502b6014406382a51486256a063c52307420814063415b820240a45d8807306e62b82089c31d047608942b58ff502b608ec2b58225063a044a0adc051182105660ac806481cb0394165408b907a022c5868d0882b305bc1ca405184be0142064c0c910f905561148fd681df05540774143889613cc52941338862203a095ce7b09662a5a085c4730fdd013e2438aa280430ee401083a0800b00140274107800a0592082c0051dc9002e002800a820707740f0882281ff3df438740f78a3617fa079c14d098903be23b8a8c81cb14345c240e381c625fc07480e481d733342868cce81cb261c278872b14a6112c05982bd01c903a64c3800101660af445f80e5857226044b7844900860aac667850d1979038e44280b312c205441c3835c81a7039c48a40b3930e02cc066c1011309031621b8338817b040447640b3910a24fc2b384f10166090c13480c5017a2a7a062c2690486159c27885e1018a096456b40c58ace13c412180bd88a212d2059c96f12c213c4073892b1fea2452057c0f31965028e04a8fcc813711cc091850a811720f4348819b1b6d020e04a8326810334541f08e2a80ff08ac2b78b9903ca18c202ec3df110d014602e8051002615ac27884b70a4601fc2a4847b00ed01fe00984f1076a01de08087f480bb0144009856b09ea13c425b84c700ba0874607846508a601dc1e089930872290203bc99d132e223c56e891e80bb014400984f100ba263c4cb888f12f2054403b405d802613d41e0898912e6264c444878706ea10e427d896480a315ac131805104ca049c08d84f1098e04044c2888f0f1a024421781c51522247a028c05109e204044c2898f077e25e2028c4f10ad601444c782650236098c0f284e300ba223c402814d00ef223c4b5809511a207f2028c56b04ca046c27184f100ba01441c084b912c101462b582650236098c0f284e309e2017403b8439110e1ff40a6888709c6258c2ab84fb15c61e1402880d880ef13c427a899d131612e44c040698202) (ReplayFast.packedGroup 6 0x1260808048849304041244073820201ca01dc10100750b4e08087c0833304040cc418982020622167c1010b350b3608084288597040431a42c982022be215fc101138d0ade0808bf68563040451442a782022e72152c10114c90a8608089ec853f04043b4429b8202190a14bc1010f910a46080862c851704045d04289820241a2143c1010d950a160808a98850704044bc4281820226ea13fc101159109e608088e284e704044d442698202283a133c10114d1098e080895a84c3040441d425b8202232212cc10114e1094608089e6849f0404540424382021cda11fc1010f4108f6080876c8477040445542378202225a110c10111ad087608089348437040442442198202219210bc10110410856080898e8427040454742098202273a103c10115a907ee0808b0083eb04044d241ef82022aea0f2c101135d078e080880c83b7040448f41d1820226d20e7c1010e25070e080890a8383040440241bf82021e620dec1010f1d06ee08087d08373040442a41b782021faa0d8c1010ef106b608087b2834704043c641a182021ea20cec1010e81066e08088a2831b025461d408f8202023c3e6899680c70814031402d820200b20c5c1011342121c4d2417d820221cc243887682cb040454489a4819f033c010415f82ca057a0b8c1e1126d05860e6816703a6162a0aacc1d0f5d051e0ee81e1103902761148a790f95002600080c90a8614bc0938009013903d622480c880eb01d4297822d03ca06ec0e680f5026d01d617c822d028e007c29283010a621494293805f00ea05520a3c251109904d64da8c3b11ad03961c98000813b039415e82b30ada3bec341809d083204d209fc4f10ada0cb209dc4dd05c504d609a82d9059d04d60b08c7c809717b478581490095004e0098020814b1474052401b803604fa06ec01b01b904a600d81f4823b006c50c41198036093a07cc01b13a503de00d8a5081e3006c0f740eb80362c3a074c01b157d038e00d893281a7006c50140cd803603e2042c01b010902fe00d8b74817b006c12d40bb80363c6205bc01b0a9102ce1da8020815321d406440098036274c0938008809b38a40b98cbc804302a402683690041013e5c280c8809b03340008397057a02cc0668021016e02a41388001072625bc027897d028e0132027c5a5019a00041b5804f0c4a186402686df0f7d013e1e2804f09122602027c48309da03347e282a906ce013a05bc0cd017602da054c0a9125502de442801b019a02dc2b7897f004225f44b7896101ce24545288502816f25fc05488a1015227e415e80b314020f1427680a9057a02cc0a888c7140902a60548884816310d406440a992c202a40a6809503fa176c30f8812815302a44be80b112c211744b740a98ff602dc05480cd01770e4c066856d06fe0082054c01b019a15b401080b10a96090c4bf80bb1406294411b8241015102ee064833b12a102de00d80b10a96090c0668021016e0eec2b687fb069a091c23e83b116ea06c205bc7fb0042091c281897c816303340718987019a159c27889610bc225f2049c233073902460a681db09ba19c201ac33b019100ce14380c88043008401a828b12c1008601080350cee1dd4467811d071222a2010c021006602cc01a851b06a2281201ac985110a00840498033019200d41d8897e806b00cc13a80b28067024405e8035149e024415e80210066281c2738aa5023a02c2052c467025500ce1c88032806b02443ba87bb072200d47e887a28123024405287b9016e0af43d5837b05720aac7128435008603aa052c02101221e5405b80a5012615b409a87b7087e03c2048c09f014a024405b80930ada00840218c79070e249c08e81a11e6226c42f9833b0baa29840fe8059029a210205bc043014a00d404f8c750892143463e40b18146169c83340a591b600844508775023a010c46780a50b523b62052c8cf149e0e1c05f40938f060084442892b12fa137441385f3074e260a03cc36b0255016600d8500806f05443224035812202543d1402180420332019c7831ffe2582010c001006603241b580e90a3625bc010896107ea25fa010c961003600d40748033019203dc000836b004215bc4a883b908f63c6406940218a361dd446788db07ea2eb407b88e908e6230c01087e0806b0294019c001057a0e4c059841912c225bc01a80330f6900d6000836b068a0d6430b8e4d0a362b142488b3c8067024c4be403183ce2fbc1008d0880570b34064401b803600cc0588171034600ac0be8b308057138420684df006e01e40bd816f17d200745e5845905ba08245b080bb016e2f8c5d482e105be094c5ec8bdd17aa2f9419281bd023222da00dc0b10056138426f818b02ba04ec78a819505a6006c01a8031031a2cb45e78b5318122d9c0948059061e0b4460b82bf0192303405d82df182506360c5813b05a600c401a801b09c205740ca8f15006602c426f818d02f605bc5a68bd916c22fa402c830f08b20afc5ee80bb092a106c16f8c5a831b062c78a813b05a600d400d84e102ba065401980b109be2c9c58b8b370252125402c830f168a2d2415f841b1675062e058817182e206340c58b22831b05d44fb417180562cb40c68bbc806702c401584e109be114c4c68033168902c601584e109be066c229898d039a2d1460b8171005613842a0853d0272)))) (q (q (ReplayFast.packedGroup 6 0x19c024821f005b00b40c682808093014c13f8067012a0e0c0248f47013e04bc16983991a5d0126033838300a60a040338095000a18340c6828b01d60122033c28500a7031c0298095014a0c4a031c005077215a405d89d908f60c6a029c00506d60e3c06d83730ad220bc08d8053000a0ee4237829505a9014e009851f0ad2137400280531876074402c82ff0435014e009851f0ad2001429182050542249c069852b2036086a002c263067a0c4c0298041042a0c840128369040a004c0068063034206740024063802600342b5823506d2068a02dc041062605a416a405380a6016c189806305aa019c107801280cf00340b4825a80c715a4006819b0a460d34031825b032e30ea031c5230ad20d3400683130336018c034804108fa30fc565803480c7004c177800d0a42066c2428b470cb61b8430381b1093e129202dc00d00a6066c4438a4d0292018c215805b05aa11f478f82c880b7221c02d800c80c7221c0cd800d149a1484134805306262b6c0a4824f0a420b5423e803502762b2c1134053801a082c0298199001a066c0338063007700ec61d406380ce004c2b48313001a060426e852103361b8445285cb0cf614ac1ea865b0be608c42ee80631cba1184121825105e209dc5bc815301c1019e11d80130626096c177800d04160b2c0db85690a421d547c789ff0462018a029c313001a014c443881b0431018e24184850122157a029c00d0626066c00980530302018c12d83690362030c3934063801a0604102801304163c2c56685d90462196c53b80690ae6120c72e806c80a70814009800d036e0984143800506d208f2006c07703b6003413140318a3a0c4a006c063001a066c01880c5043e08a418980130082147426e8479029a182c74e81f71cae18cc25981e9105500c60338053006100360ec800d032501de0cd831300ee07940ab823709ba147400982ef15b219545a380690ad208dc2918adb05aa00d423e8acb069a05240de8a2503a1055e19e80d882570adc095407783360c4c03b851d019e004c10a804109ba182c30f82cf018e2fac141407782ae01da113c48500d1055e189815708fa0b54131820f85de282410741578626066c1318041044e083c2418156841f15a4012855c81d702cc07540ad993635e40568d3884030c143f141fb915e04e44f840c981920b1c66141f1818e07c40f9c467062507c61488227019e136c34286550c121a5c02081a3012e047673d811d0625062e0c582fe832f099c04b823e83170c440f7411d896207a425382e303e9014e02981a281f305340e0409d85ae32f2049c5fb06f1024627a806880bb06f404b81d0807b0ef40cd83bb0602147c3aa86850c5600f402e830f005d01761dd83010a3e1d5429585dd0bf61a14087854300420ef42a3853904b607941288a4d02920174109802501220e7411882b10abe120c7a0813b05aa10dc565806881230ef412d8543004207941668a4c80bb29340f585470a86083c30a8093032e098201ec09107760c041de803d049e0efc12c403d88e214e4012856104621d541dd83010a3e150c0108547007a01741df826901b20e74443405d8602147c2a180210a8e09e4140839d125100f628f852b0bba1a14087809d077e09a401e805d0432065c735409d84f224a40dc81df14dd02461dd81fb060101b6130825b10360792011c0210626060c3aa80230182034413182970b2d008e0108543019e027401180f903ce064c11481830626147423282010cda36dc0f981f106160b347758bd7089a37dc32d89eb00d1008e067806d0045008608e81f500420244189802d0a3e136c3428e4d0ed60a0a013c1c3110e09e40138c2281f3087c07c8183019e120207cc52701f2062a0c1c537019e023a062c0cf0381024608e81ef019e086c010809100d2122406286631c9a3c841e382848123024407a80cf04360474010851f0eaa061c61240918a4e087c07c8927019e086c23980210a3e08a408481831dae0a64819809104410086068830104aa008210fc0cf004504760678229023a008a0c5c109019f0c4c02080cf05aa147456d40cf819e00b400c8247062608a40c5804108fa0b940abc2ef09ba14744f2860b0d0a3a74319865507f2397425784b102fe39440fb80c102922ecc10f40cf845211f408e824700ed00be19e896280330c040688229064a033c01084cf04fa11f400c8157005e1022193c32505da00b4230432581a20c0418142e58426099c172825886430094020801306d215c411f82671e8e08d40f2431b80d20b54102838d00810c662e781ee80a707040298262862b04d40fc43118386025c0dd430f868e0c4a102c369083101b61168127077615c41028a451d9201b2185c221029a086a036c06d016d0af6064859c85130b540a88040830b0e6c0c2851083f70a240fd83bf040d0a3e15e828e858b0af41a142ad857a0ab2064c2c501910b0e16180c885830b0406442c7858e0322168c2d101910b6616c80c88087010c06443058682032216bc2d701910aae15580c880430eb40104303875e0082068c0d100410c061db802085fb0ecc01042f78a4a0082175c46f11e50b9e09f830485cb136c60f42e391762fd45f0429588f60a5440f8b5c85bb10fc064413583d6076a078c47f01e104060808134830f04040c342d58202265a018c1010061) (q (ReplayFast.packedGroup 6 0x1360028001072e0814026809f00b6143401cc0430071016e002804d013e00041cb820500af010c63a404d800a00041b4839680130014000856f009a08b40298057072e049c004850d000e0bd40ae80f513362f4a004c005045a0be4004832280af013402987d3000a01341388889000a03942b7804d01d22234149887880a700142b7807501a50136446888311021dbc002851d00020dac2338354803f00140038001023202f419a8fe117ce097400f8396807303d463e401f813e007c20c803901b2047c56340398832027c33c8039009a302c0bd817718dd01367be815d104a04e47758ed6807319e40e68d5718e635446a58179041a34dc693882501a9007e20c877f0ede1dec3c288d50f01001e002804d09823b7417b857d000e161405585791fb20bec78082f2800f168c08b803904a6097c00f813705da01ec003833106ca041477182ad04d61e5a026c04d000a130476e82a9000e0bb400f8ed307e5012e0648ebf0095013615e854c809732f406482d91c51012627c89de808f025405184ca807b00142158437007a1714023897506ee012448280ed114d012621b8049124e020c50b404986ee07840928f31144e17cc1e280a31569011e002842b01ea11042e285bd00820dac4448441008e24a406b8a92808f110402389270106284a023c1251e6217cc0518964807b00142158887086e110407a8963012a00f42de836b008201160528af08083001427985110a6e16f41f58f5b05b6109c0ea8422807b258c04a897506a6029457b403b803a2ce4791836115d900c62218988805b08c441c855110da0202014c5511bf9009e6438cbd051a008e1b18974804303247144013803a0324026400b8292119c3f440058082002c0f984dd004200a4009802d004601740f18031004e3a7400289e501d500c601480230042017418a402380163d1c0f88031005a004c26e81f304322f04011402d818e0c4c28e802103e6044c04b81a28027002c009822b005a0a4400580130456081426e81f30c12181c29586970cb6177408e83148027004c0f9803b03de0594103403b8a36002c10281f301f21fa2016c0f1000900a601081f3054230ea011c021043606245f581b88043002c0118005186e0b5418981690016008c0028c370042148c2b580d303c60c4c16a82bf0c51008e01680290046033c04a81d0805b002c014802306d207cc5268289048e02544b1833d04cd00a6005802306d2033c013c1f318760404152812a8047002c0f98027043e008c0628291040a03d40a681fd078617740238186804f076c0f9814b007500365bc814d09ba14ac2ee85ed0059002e00681f306261474005822103622eb413c400b80260c4c024800b001a14740df823b053e136c0f9852b0bba0bfc45e821703e209ca005c1f3001a011402480270082136c189851d0a5617a42ee803d0052121c0054029917a0822005c4db0a3a14ac2ee809703fa181c32d85bb009608cc0e78a1b09ee02340f688d3096200a41fc826f0afe002c2d785c70262129c5b880cb0d11012e26d8693094e286a01ec313037606f411f8233106201f415780c101660bb418140278626147400681f1004e121c0be818b0385009e0f881930092136c0f98313001a0e9c34b8665008a126421580f50096009c0dd81ad047e2b1440f89db0591009e02484db062607c41d386650d2e07cc0258193093203d421585f3008a009c109824304b22b147878f31024200f2025c1f10211009e00683130a3a07cc4ed8a87029228940134049808a0c4c28e800d03de249c0d08267054e01240f8821b06320b543aa8385013610ac07a89db12c501161898045124e14740f782a7009207c410d81df001a06843aa830b0fb9012649381f303a20a6c0f082030a6501161898049008a07cc00681bd0a3a2eb41404045809607d426d83130a3a07c41d38697008a2f8427689ff03710116025831303e607d424384db146a186c74e804103e20c1c28e800d03e601140608053068a01cc5e881ac80a714740f98bd70cb602541ad81f909620c32022c00d03e207cc0e082310a3a136c0ef804502fe088c0d181e91435012e024831303e6003428e8273037e07c410b80470ba203cc11d404983e600340fa84db146a3a7402481bf117a08ea024c1f30a6500f627685530792041c30982c4805b043430383d50fd206ac04c806f00ae08e42f5858c8043060c010400d805a082c0108183001a01040f980c703ea082c0108183001a0924189851d0452031426e8487007a077c1318283008a0e8c349817f01a2418a01ec313090e14740108183045209444948bd707461a4c32d80d10f620c9a016c041026a076c016806b007a01240c881c08093137410b8c2b062500f610e802d00d6076c020803d048a098a01ec22f007a0842016c041000a076c29084dd03e61a14295810f0bba00b4024804b042d01260ed814b008100b602084dd03e6076c290860707aa0c4c01681c103020534722402d800a091c02d4027910e1d540f981b10246009a009c02d0092019c03180130ad2014c012828100d20a12033c02d05420124009851f0ad2014c002806700b206b449481b90516067a033c02d054201240098053004a019c14080130ad201a611a81ac80cf074449384fd034100b60248053050a00142b4852301a6023c016404980a6) (ReplayFast.packedGroup 6 0x3b4048803701ea106c07282d7072903d6070803681e30d7c0644037806e0244039807d81e230e401540379c5a03d407980ed12ea00dc0338ab2806f02ac6148103110e01f45778afb006e1bc44654103878a241456d8b06820303cc1d240f58156123c71881011c4a2ce42448e3101ea38bc05580ef015638c47be815f1b8a054444840ef80ce0aac077410181ea38bc47080f985720aec033843d0c7903d60798e31081e104471288e1003903ce055848e813b00ac0788661013a3892015c0f300560b5c65d40f39c3e0b4465f40f185860b1c65f40ef890a2b4a076c0eb197e0b441638e1f1d7e3892075c02b05ae0b0c65d8ebf1979039616b8cae81c30b5c1618cbc807b11ec22a4001800200f206fc00102e103760008818800b04fc00240db8002051a06ac0010d9103460998004819f00140008142819b104c00240af815e0012065c001027903260008814818f0b9c00240c5800217d2061c00103510306000812c817f30b400240bd95d6001205dca5f000902e600085ac816b000440340b380021fc2055c68b0009029e00088ea814b4024002409b9fbe001204cc5c50009025e28b8004812316f4002408f87260012046ce71000902162b38004810715b400240818a0a001203fc4f3000901f60008a0a80f7000449240798002249a03bc001048101d6000812e80e7113c002406f800224c2036c00110f501ae000892e80d300040f3406788a20012031c5110009017628a800480b7144c0024053800224da028c001142d01362848004809300044864039887a0aea019cc3d000900c600081fe805f0004494402d85fa0f6a00fc317019900362728a7f000a14141fe80848017005c819818f15e50026000810300a1000e001800912c6221c00580351505002e00580011422091c43381df060e007c06f84dd0a5627fc2fd800c803f11cc2388867048e2a0a004c963110e2bd401982dd07f5000e44387c30006025c004400b8a3a2bfa004caff08ce029401588168007000c4408001124e258c26e88270be60e9c4b4400780020014440857b08a2113c4b2824d12cd000e0018005027e25b2001c881000a000426e8927027e257c13a89650286259c34f891100060cbc3fb4003800a15b423e8059017e25a44a683a305f90006002802d0072258c00080030a1a001c00480490ade08b417a8444801301240168039001200bc4a6841908f6007c059851f05fe1fdc018800b12d101260248009009a05442208053001210640a24053800a11bc01680390ade03a44d981a4809b00b44b24049805a2534017c02d005e00e600280e5040a0004001850d06d2027c01c403f8c3a1924024401f800a0004001850d003d00b6004802d012a001425684ab0012315c000402d80120254016847308ce200c002846f08e2119c2328001000614340038fe1000a0024000836b12b202cc70186210bba07f40a489950063001400180010a1a15bc088402d800a000403c8008800700b420c803f005a027c0188d5d1642000a01fc02d013e348a018c005000200b404f805705be31d46b1817b02e602d46a7400392be002404a80050062016c4ba802d013e000c22884371ac5000e002800900b60394016809f000201340ca822b00fe0b7c1708c751aba356c01f89f507c209b430280030c02014c69c81511daa0cf41474053800a00b404f856f1732177c00e816f1a9d0136016809f0012057405c8d38806300145c38aaf005a018c0188305040a002413d89628063018c0298031005a002413a87910a420132029c005170e2abc018802d00121374000836b0ade0894029815100c608143e3805d00ce025c3de8ea30d01019e182896280c7018c0024053800a014c031caaf005a027c02b4053800a3b7c2158b87155e00b4004800106d608140298963012e1ef43d6846f00661f6c79a405d82aa0022029c005155e0c12026c005170e00c4016800915b61f1a018c31d000900b6002831d000a01340938001072e0014016856f009a049c0748031086600c40268127132100c6016804d024e00c4029847112c6002408a897080a7001402681270ade03a44a94031800a00b40268aaf0ade049c074800106d600c4002802d0ade013409380e9078a0dba018c11b07ae18e47268f21067a255a016c005005a08b42b781d71d9d00b6004802d00ce0174215804d024e00c4034852100c6258c077833d1096014c5354069801226dc41a89bc80cf07ac4904063801202540a24031800a00b402e822d0ade019c4cc402d800a0174034800100c615bc1168b9900d60654036801d05c20b7c0188f7f16ee00b40e48158805b001417c804d0ade03740ca89fd005a363a018c04d001200c40a88dc11b8635e405680a7065633f2018c04d024e00c2035c06b009901b6002856f045a2e6402e804d00d2014c035c15d0aca095c4cd815a80c701740268069024e010c031805302ba080464d4069800a08b42b7806788a20be417a804300c70014026812702360024000836b008e299a02ec005000e08b4004807f00ba257c031846517ce0ef45534063831a244a02ec00500fe0134093811b00121374000836b00ba258c2ad8c2312d90176002807f0012039c002804d024e08b400484dd00020dac2b780d91242042c340404d800a15bc116865704c90026004887f000a0134072833d110d))) (q (q (ReplayFast.packedGroup 5 0x23c02b400b8832001617c800d000a002c00a80d10006023c04183ff053a016407b80a701860192002c00d01a2000c0478083009e16ac19282b3057200440678185083e10f42b280a7036a0c244aa894f0086000c0478005197633041e380a8801b000c047800d001e00541cf801b019e0a74582899b0159006e00280770006023c75f801b197a035465c401b8006023c02140158006023c04181850095003e001808f0106013c00781850571003e001808f009e0be40408128801b000c17c808f1fb2002c159804e8017000c0d3808f0106230453f800d003602ec0b3816c8007002c001807f012201cc02d80690071000e0768003001e025c0338027002a008a013c00b02ba01a40d780c91b6d005604183c70059003e00a800f00ce0ba2007c015001e008e005815d00d2008c061899b1b6d008e0058069000613ac06d8db7029e1f9a007c00b02ba00dc03483d30fc6370c0788db68017003c015800b0046075c0e4801d1ea600a415d8105004e25d40b78ae8804701440158023002b0aec00a80110142227a014c6310aca019c21e4023801600740158003004600ec38f802700060a8c0b780288077002c015800f0076007400181c515e6131c02d8083006e009c02e816b00ce056c0d982f90006071450f8af309a6131c02d85370a72020c06280e31aca032c20c403b803a02ac01180b9007602d2011cd890f1638540118e1680a303cc015c09100e6003e03e802b137e0382005c051039a071c005807f017a016c03089f08017071c0b381d31efa23840ea800f001602740468100813b37e46e181751979023600180ab011a278c24480b4811b02ac70c81071b2101460e6833700fe02f402d85370a7600260e381fa800700240558003012e25ec4c8836d12d9000e00180670156040c4cf8891049a2662004c037001210ac04b4009800602ac7178103133e00240018103038e072c07c8b388007000c04b80510139000e055800280a302ac03f805b0106000e18280028013002403f809100e6016c01cc08301e90026055800900a200e40f080e51bf500e601c842b01560024482805100ce2c1c0f0846f18062a5201cc0ab0012025c57d803712ea0db455a4009815600e4046805d0a6e130c0048403080a1d7c7be848f01f5002601c808d0a7614dc00480ff0c6100e601c80ab01be123c082403981d6019c06f80390ac903ae06f80eb1ea5037e0e981d50156059c00b80df1c02042422a82b501de37e2084c0ab1bea37ec0b38141002e0734033800915e60aec57480b8820f0d8c05c40df8156037a082c01d05460a3420a8592801302ac0ae84750011040e039809081eb) (ReplayFast.packedGroup 4 0xc14039802f00f201040094007801a0014007800700220054017807900060dac037806d09de039c36f80490c2e05847268623003a0d9c20a8ac500a6031c19e807a802b001400780070022000c1b58ac08023000c1b5888712c625c44c5801101461a5c7904007800a003c0068007002a25c4443896300060dac1e380870112039c0a6815101b21ff400c8044802b25c4008c003010e221c4b1836b011205444c880cd0089001e0088003001e0dac003802f00f201b402980cd00271b7c04a803f00d5001e0078003000e004c1b58125002a005a003c00712d9005e44880cd0136029444482310906078412582ea802b049402a879d008e18840ba8092802725ec4af8883004a02142f0401180060dac1e2802f12be035c441400f800a0044007800d000a000c00a80e902c201340b6801307b20ad200ac00d077a0be40018077002a07340e38f7d02ce3bbc4f18017056a02d4059804f0162022c18b8021009a007c05b80fd10b100561de82f900060054069805f08fe013418f8012802b007403b800306d601a4264838b0c6215940598455007a100403881dd015e37e41608df6801f00341de8099001e00cc05f803d00d215942008071009d004601a830512a5003e22a8098801b001403a8162801700141cb8002800b001404f800b0006)) (q (ReplayFast.packedGroup 1 0x5b406081b310b5002629d8537039a0022001c06902ba1f8c06e8db68003000c0028397000a001c039800f024a00040608da4801f001c001836b00da) (ReplayFast.packedGroup 0 0x188005001a001c03f8001001601cc02080630a7614e400180090c62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24884 : (runProg 6 (evenMask 217) (s24884,get4 s24884 0) p24884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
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
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h27 h28 h30 h40 h46 h56 h64 h68 h76 h84 h87 h90 h91 h104 h106 h107 h111 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u23 := (R u87 Z1129 87)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24884 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5217 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5625,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2602,(R Z6494 u28 28),Z2602,Z2602⟩,⟨Z3633,(R Z7696 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1717,Z5736,Z1717,Z1717⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6750 u68 68) u75 75),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3866⟩,⟨⟨Z701,(R (R Z5408 u90 90) u117 117),Z701,Z701⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5852,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6961 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4363 u27 27) u91 91)⟩,⟨⟨Z1032,(R (R Z5483 u27 27) u91 91),Z1032,Z1032⟩,⟨Z2254,(R (R Z6194 u28 28) u75 75),Z2254,Z2254⟩,⟨Z3325,(R Z7223 u75 75),Z3325,Z3325⟩,(R (R (R Z4957 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5245,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1498,Z5656,Z1498,Z1498⟩,⟨Z2658,(R Z6538 u28 28),Z2658,Z2658⟩,⟨Z3715,(R (R Z7745 u28 28) u111 111),Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5344 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1761,(R Z5763 u106 106),Z1761,Z1761⟩,⟨(R u57 Z2938 57),(R Z6805 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4055⟩,⟨⟨Z772,(R (R Z5430 u27 27) u91 91),Z772,Z772⟩,⟨(R Z1976 u104 104),(R Z5972 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7040 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4455 u117 117)⟩,⟨⟨Z1095,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1095,Z1095⟩,⟨Z2313,Z6272,Z2313,Z2313⟩,⟨Z3388,(R Z7413 u28 28),Z3388,Z3388⟩,Z5010⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5269 u106 106),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z5676 u107 107) u117 117),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6596,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3763,Z7851,Z3763,Z3763⟩⟩,⟨⟨Z599,(R (R Z5364 u90 90) u107 107),Z599,Z599⟩,⟨Z1822,(R (R Z5792 u107 107) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2954 121),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4215 u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z5447 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6016 u68 68),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 Z3206 126),Z7096,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4581 u106 106)⟩,⟨⟨Z1127,(R Z5562 u117 117),Z1127,Z1127⟩,⟨Z2404,(R Z6364 u28 28),Z2404,Z2404⟩,⟨Z3509,(R Z7523 u28 28),Z3509,Z3509⟩,Z5040⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5293,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1650,(R Z5709 u106 106),Z1650,Z1650⟩,⟨Z2743,(R Z6713 u68 68),Z2743,Z2743⟩,Z3823⟩,⟨⟨Z654,(R (R (R Z5386 u90 90) u107 107) u117 117),Z654,Z654⟩,⟨Z1858,Z5827,Z1858,Z1858⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6894,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4291 u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5465 u27 27) u91 91) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨(R Z3260 u111 111),(R (R Z7134 u28 28) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩,(R Z4715 u117 117)⟩,⟨⟨(R u56 (R u20 Z1200 20) 56),Z5600,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2505 u104 104) u111 111),Z6428,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3591,(R Z7591 u28 28),Z3591,Z3591⟩,(R Z5200 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5229,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5631,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2611,Z6502,Z2611,Z2611⟩,⟨Z3651,Z7717,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5321 u27 27) u90 90) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1729,Z5742,Z1729,Z1729⟩,⟨(R u56 Z2830 56),(R (R Z6757 u68 68) u75 75),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3875⟩,⟨⟨(R u7 Z707 7),(R (R Z5414 u90 90) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u40 Z1925 40),(R Z5858 u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3114,(R Z6982 u28 28),Z3114,Z3114⟩,(R Z4383 u106 106)⟩,⟨⟨(R Z1047 u23 23),(R (R Z5488 u27 27) u91 91),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u12 Z2258 12),(R Z6220 u75 75),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3337,(R (R Z7248 u28 28) u75 75),Z3337,Z3337⟩,(R (R Z4961 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5250,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u126 Z1536 126),Z5661,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2665,(R Z6555 u28 28),Z2665,Z2665⟩,⟨Z3722,(R Z7752 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5348 u90 90) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1765,(R Z5768 u106 106),Z1765,Z1765⟩,⟨(R u57 Z2942 57),(R Z6814 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4079⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z5434 u27 27) u91 91) u107 107),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5980 u68 68),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 Z3181 62),Z7071,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4491⟩,⟨⟨(R Z1101 u30 30),Z5519,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2320 u46 46),Z6298,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3439,(R Z7476 u111 111),Z3439,Z3439⟩,(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5275 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5685,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6628,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3780⟩,⟨⟨Z623,(R Z5371 u90 90),Z623,Z623⟩,⟨Z1827,(R Z5800 u107 107),Z1827,Z1827⟩,⟨(R u121 Z2958 121),(R Z6859 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4239 u117 117)⟩,⟨⟨Z864,(R (R Z5452 u27 27) u91 91),Z864,Z864⟩,⟨(R u57 Z2095 57),(R Z6026 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3210 126),Z7105,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5580,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2418,Z6400,Z2418,Z2418⟩,⟨Z3527,(R Z7529 u28 28),Z3527,Z3527⟩,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5298,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1658,(R Z5715 u106 106),Z1658,Z1658⟩,⟨(R u62 Z2777 62),(R Z6727 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3829⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5391 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5833 u117 117),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u57 Z3021 57),Z6900,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4315 u27 27) u91 91)⟩,⟨⟨(R u20 Z971 20),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2212,Z6128,Z2212,Z2212⟩,⟨(R u126 Z3293 126),Z7150,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4927 u106 106)⟩,⟨⟨Z1235,Z5607,Z1235,Z1235⟩,⟨(R u57 Z2518 57),Z6442,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R Z7596 u28 28),Z3596,Z3596⟩,(R (R Z5204 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5236,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1470 u30 30),Z5637,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2620,Z6512,Z2620,Z2620⟩,⟨Z3677,Z7732,Z3677,Z3677⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5326 u27 27) u90 90) u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1741,(R (R Z5754 u106 106) u107 107),Z1741,Z1741⟩,⟨(R u56 (R u40 Z2881 40) 56),(R (R Z6783 u28 28) u68 68),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,Z3879⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1949 u46 46),(R Z5871 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3119,(R Z6995 u28 28),Z3119,Z3119⟩,(R Z4407 u117 117)⟩,⟨⟨(R u87 Z1060 87),(R (R Z5493 u27 27) u91 91),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u12 Z2262 12),Z6240,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3375,(R (R Z7256 u28 28) u75 75),Z3375,Z3375⟩,Z4978⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5259 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1553,(R Z5665 u106 106),Z1553,Z1553⟩,⟨(R u20 Z2670 20),(R Z6564 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3738,(R Z7765 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5353 u90 90) u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1790,(R Z5778 u106 106),Z1790,Z1790⟩,⟨(R u57 Z2946 57),(R Z6831 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4099⟩,⟨⟨(R u1 Z817 1),(R (R Z5438 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),(R (R Z5990 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3198 126),Z7080,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4527⟩,⟨⟨Z1108,(R Z5543 u106 106),Z1108,Z1108⟩,⟨Z2346,(R Z6312 u28 28),Z2346,Z2346⟩,⟨Z3447,Z7499,Z3447,Z3447⟩,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨Z265,(R Z5280 u107 107),Z265,Z265⟩,⟨Z1637,(R Z5689 u117 117),Z1637,Z1637⟩,⟨Z2706,Z6650,Z2706,Z2706⟩,Z3787⟩,⟨⟨Z635,(R (R Z5375 u90 90) u106 106),Z635,Z635⟩,⟨(R u40 Z1831 40),(R (R Z5812 u107 107) u117 117),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2962 121),(R Z6879 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u20 Z879 20),(R (R Z5456 u27 27) u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u121 Z2128 121),Z6056,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,Z7119,Z3231,Z3231⟩,Z4647⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5587,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2454,Z6408,Z2454,Z2454⟩,⟨Z3534,Z7566,Z3534,Z3534⟩,Z5056⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5303 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1672 1),(R Z5723 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6735 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3854⟩,⟨⟨Z680,(R Z5397 u90 90),Z680,Z680⟩,⟨Z1885,(R Z5839 u117 117),Z1885,Z1885⟩,⟨(R u121 Z3045 121),(R (R Z6907 u28 28) u75 75),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4325 u27 27) u91 91)⟩,⟨⟨(R u20 Z977 20),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2245,Z6148,Z2245,Z2245⟩,⟨(R u126 Z3306 126),(R (R Z7192 u28 28) u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4940 u90 90)⟩,⟨⟨(R u121 Z1279 121),(R Z5612 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2560,(R Z6456 u28 28),Z2560,Z2560⟩,⟨Z3614,(R Z7633 u28 28),Z3614,Z3614⟩,(R (R Z5209 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5240,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1487,(R Z5648 u117 117),Z1487,Z1487⟩,⟨Z2635,Z6528,Z2635,Z2635⟩,⟨Z3708,(R Z7740 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z460,(R Z5339 u90 90),Z460,Z460⟩,⟨Z1754,(R (R Z5759 u106 106) u107 107),Z1754,Z1754⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6795 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3883⟩,⟨⟨(R u7 Z725 7),(R (R Z5425 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1971 u104 104),(R Z5956 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3124,(R Z7024 u111 111),Z3124,Z3124⟩,(R Z4431 u106 106)⟩,⟨⟨Z1079,(R (R Z5498 u27 27) u91 91),Z1079,Z1079⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6256 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3382,Z7316,Z3382,Z3382⟩,Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5264 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1579 u23 23) u27 27),(R Z5670 u106 106),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨(R u20 Z2675 20),Z6576,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3758,Z7801,Z3758,Z3758⟩⟩,⟨⟨(R u12 Z559 12),(R Z5357 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z5785 u106 106) u117 117),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2950 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5443 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z2041 40),(R Z6000 u68 68),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3202 126),(R Z7085 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4551⟩,⟨⟨Z1123,(R Z5552 u107 107),Z1123,Z1123⟩,⟨(R u126 Z2388 126),Z6350,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,Z7518,Z3456,Z3456⟩,Z5031⟩⟩,⟨⟨⟨Z270,Z5285,Z270,Z270⟩,⟨Z1642,Z5697,Z1642,Z1642⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6692 u111 111),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3805⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5381 u90 90) u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u40 Z1837 40),(R Z5819 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6889,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z909,(R (R (R Z5460 u27 27) u91 91) u117 117),Z909,Z909⟩,⟨(R Z2159 u46 46),Z6080,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7128 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4671⟩,⟨⟨Z1182,Z5592,Z1182,Z1182⟩,⟨Z2499,Z6418,Z2499,Z2499⟩,⟨Z3568,Z7586,Z3568,Z3568⟩,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z5313 u27 27) u90 90) u91 91),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u65 Z1700 65),Z5731,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2792 62),(R Z6744 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3861⟩,⟨⟨Z692,(R Z5402 u90 90),Z692,Z692⟩,⟨Z1895,Z5845,Z1895,Z1895⟩,⟨Z3071,(R Z6929 u111 111),Z3071,Z3071⟩,(R (R Z4339 u27 27) u91 91)⟩,⟨⟨(R u20 Z986 20),(R (R (R Z5479 u27 27) u91 91) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2250,(R Z6176 u75 75),Z2250,Z2250⟩,⟨Z3319,(R (R Z7205 u28 28) u75 75),Z3319,Z3319⟩,(R Z4950 u90 90)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5617 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2585,Z6472,Z2585,Z2585⟩,⟨Z3618,(R Z7690 u28 28),Z3618,Z3618⟩,(R (R (R Z5213 u27 27) u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5627,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2607,(R Z6495 u28 28),Z2607,Z2607⟩,⟨Z3635,Z7705,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1723,Z5737,Z1723,Z1723⟩,⟨Z2825,(R (R Z6751 u68 68) u75 75),Z2825,Z2825⟩,Z3868⟩,⟨⟨Z702,(R Z5410 u90 90),Z702,Z702⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5853 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3102,(R Z6972 u28 28),Z3102,Z3102⟩,Z4371⟩,⟨⟨Z1041,(R (R (R Z5484 u27 27) u91 91) u117 117),Z1041,Z1041⟩,⟨(R u12 Z2255 12),(R (R Z6196 u28 28) u75 75),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3326,(R Z7227 u75 75),Z3326,Z3326⟩,(R (R Z4958 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5246,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1499,Z5657,Z1499,Z1499⟩,⟨Z2660,(R Z6540 u28 28),Z2660,Z2660⟩,⟨Z3716,(R Z7747 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5345 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1762 u106 106),(R (R Z5764 u106 106) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z2939 57),(R Z6807 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4059 u90 90)⟩,⟨⟨Z774,(R (R Z5431 u27 27) u91 91),Z774,Z774⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5974 u68 68),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7043 u28 28) u75 75),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4463⟩,⟨⟨(R Z1097 u30 30),(R (R (R Z5505 u27 27) u91 91) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2316 u46 46),(R Z6284 u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3390,Z7419,Z3390,Z3390⟩,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5270 u106 106),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1606,(R Z5678 u107 107),Z1606,Z1606⟩,⟨(R u20 Z2681 20),Z6598,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3775⟩,⟨⟨Z609,(R Z5365 u90 90),Z609,Z609⟩,⟨(R u40 Z1823 40),(R Z5794 u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2955 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z5448 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z2052 40),(R (R Z6020 u68 68) u111 111),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3207 126),(R Z7097 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4583 u106 106)⟩,⟨⟨Z1128,Z5565,Z1128,Z1128⟩,⟨Z2405,Z6368,Z2405,Z2405⟩,⟨Z3512,(R Z7524 u28 28),Z3512,Z3512⟩,Z5041⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5294 u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1654,(R Z5710 u106 106),Z1654,Z1654⟩,⟨Z2744,(R Z6717 u68 68),Z2744,Z2744⟩,Z3826⟩,⟨⟨(R Z673 u30 30),(R (R Z5388 u90 90) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1865 u104 104),(R Z5828 u117 117),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z3018,Z6895,Z3018,Z3018⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5466 u27 27) u91 91) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨(R Z3261 u111 111),(R Z7135 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩,(R Z4719 u117 117)⟩,⟨⟨(R u56 (R u20 Z1201 20) 56),Z5602,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2506 u104 104),Z6434,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3593,(R Z7593 u28 28),Z3593,Z3593⟩,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5231 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1447,Z5633,Z1447,Z1447⟩,⟨Z2612,Z6504,Z2612,Z2612⟩,⟨Z3663,(R Z7727 u111 111),Z3663,Z3663⟩⟩,⟨⟨Z440,(R (R (R Z5322 u27 27) u90 90) u91 91),Z440,Z440⟩,⟨Z1730,(R Z5748 u117 117),Z1730,Z1730⟩,⟨Z2836,(R (R Z6760 u68 68) u75 75),Z2836,Z2836⟩,Z3876⟩,⟨⟨(R u7 Z710 7),(R Z5417 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 Z1928 40),(R Z5859 u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3115,Z6988,Z3115,Z3115⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z1049 u23 23),(R (R Z5489 u27 27) u91 91),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2259,(R (R Z6224 u75 75) u111 111),Z2259,Z2259⟩,⟨Z3341,(R (R Z7250 u28 28) u75 75),Z3341,Z3341⟩,(R (R (R Z4962 u27 27) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5254 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u126 Z1541 126),Z5662,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2666,(R Z6556 u28 28),Z2666,Z2666⟩,⟨Z3733,(R Z7753 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u12 Z547 12),(R Z5350 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1773,(R (R Z5770 u106 106) u117 117),Z1773,Z1773⟩,⟨(R u57 Z2943 57),(R Z6816 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4083 u106 106)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z5435 u27 27) u91 91),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1990 7),(R Z5984 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7072 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4499 u117 117)⟩,⟨⟨(R Z1102 u30 30),Z5526,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2342 u111 111),Z6304,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3443,Z7490,Z3443,Z3443⟩,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5276 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5686,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2694,Z6632,Z2694,Z2694⟩,Z3782⟩,⟨⟨Z625,(R Z5372 u90 90),Z625,Z625⟩,⟨Z1828,(R (R Z5803 u107 107) u117 117),Z1828,Z1828⟩,⟨(R u121 Z2959 121),(R Z6861 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4245⟩,⟨⟨Z869,(R (R Z5453 u27 27) u91 91),Z869,Z869⟩,⟨(R u57 Z2100 57),(R Z6028 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,Z7107,Z3211,Z3211⟩,(R Z4615 u107 107)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5582 u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2423,Z6402,Z2423,Z2423⟩,⟨Z3528,(R Z7530 u28 28),Z3528,Z3528⟩,Z5050⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z5299 u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1659,(R Z5716 u106 106),Z1659,Z1659⟩,⟨(R u62 Z2780 62),(R (R Z6731 u68 68) u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3830⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5393 u90 90) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5834 u117 117),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u57 Z3029 57),(R Z6903 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4319 u27 27) u91 91)⟩,⟨⟨(R u20 Z973 20),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2242,(R Z6130 u28 28),Z2242,Z2242⟩,⟨(R u126 Z3294 126),(R Z7167 u111 111),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4933 u117 117)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5608 u106 106) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2535 121),Z6444,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3606,Z7608,Z3606,Z3606⟩,(R Z5206 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5237 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1471 u30 30),Z5642,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2623,Z6518,Z2623,Z2623⟩,⟨Z3689,(R Z7733 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u12 Z453 12),(R Z5328 u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1744,(R (R Z5755 u106 106) u107 107),Z1744,Z1744⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6789 u68 68),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,Z3880⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1957,Z5918,Z1957,Z1957⟩,⟨Z3120,(R (R Z6998 u28 28) u111 111),Z3120,Z3120⟩,Z4413⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5494 u27 27) u91 91),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2285,Z6244,Z2285,Z2285⟩,⟨Z3376,(R (R Z7287 u75 75) u111 111),Z3376,Z3376⟩,Z4979⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5260,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1557,(R Z5666 u106 106),Z1557,Z1557⟩,⟨(R u56 Z2671 56),(R Z6566 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3739,(R (R Z7767 u28 28) u111 111),Z3739,Z3739⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5354 u90 90) u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5779 u106 106) u117 117),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2947 57),(R Z6835 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R (R Z5992 u28 28) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3199 126),Z7082,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4531⟩,⟨⟨Z1114,(R (R Z5547 u106 106) u117 117),Z1114,Z1114⟩,⟨(R u126 Z2377 126),Z6336,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,(R Z7502 u28 28),Z3451,Z3451⟩,(R Z5027 u107 107)⟩⟩,⟨⟨⟨Z267,(R (R Z5281 u107 107) u117 117),Z267,Z267⟩,⟨Z1638,Z5691,Z1638,Z1638⟩,⟨(R (R Z2714 u84 84) u120 120),Z6652,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3789⟩,⟨⟨Z644,(R (R Z5376 u90 90) u106 106),Z644,Z644⟩,⟨Z1833,(R (R Z5813 u107 107) u117 117),Z1833,Z1833⟩,⟨(R u121 Z2963 121),(R Z6883 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4263 u90 90)⟩,⟨⟨Z881,(R (R Z5457 u27 27) u91 91),Z881,Z881⟩,⟨(R (R Z2131 u106 106) u107 107),Z6058,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3232 u64 64),Z7124,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4659 u117 117)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5589 u107 107),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u40 Z2459 40),(R Z6412 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3563,(R Z7568 u28 28),Z3563,Z3563⟩,(R (R (R Z5193 u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5308 u117 117),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u65 Z1689 65),Z5727,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6737 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3858⟩,⟨⟨Z681,(R Z5398 u90 90),Z681,Z681⟩,⟨Z1888,Z5841,Z1888,Z1888⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4327 u27 27) u91 91)⟩,⟨⟨(R u20 Z980 20),(R (R (R Z5475 u27 27) u91 91) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u12 Z2246 12),(R Z6160 u111 111),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3315 u120 120),(R Z7198 u75 75),(R Z3315 u120 120),(R Z3315 u120 120)⟩,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u121 Z1280 121),(R (R Z5613 u106 106) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2576,Z6460,Z2576,Z2576⟩,⟨Z3615,Z7639,Z3615,Z3615⟩,(R (R Z5210 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5241,Z35,Z35⟩,⟨Z1495,(R Z5649 u117 117),Z1495,Z1495⟩,⟨Z2645,Z6530,Z2645,Z2645⟩,⟨Z3710,(R Z7741 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5340 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1757,(R (R Z5760 u106 106) u107 107),Z1757,Z1757⟩,⟨(R u57 Z2933 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3884⟩,⟨⟨Z758,(R (R Z5426 u27 27) u91 91),Z758,Z758⟩,⟨(R Z1972 u104 104),(R Z5960 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7026,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4435 u107 107)⟩,⟨⟨Z1082,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1082,Z1082⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6260,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3384,(R Z7322 u28 28),Z3384,Z3384⟩,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5266,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1583,(R Z5671 u106 106),Z1583,Z1583⟩,⟨(R u20 Z2676 20),Z6580,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3759,Z7813,Z3759,Z3759⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5359 u90 90) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5788 u106 106),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2951 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4195 u27 27) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z6002 u68 68),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3203 126),Z7091,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4555 u106 106) u107 107)⟩,⟨⟨Z1124,(R Z5557 u107 107),Z1124,Z1124⟩,⟨(R u126 Z2390 126),Z6352,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,Z7520,Z3458,Z3458⟩,Z5034⟩⟩,⟨⟨⟨Z291,(R Z5288 u117 117),Z291,Z291⟩,⟨Z1643,(R Z5698 u117 117),Z1643,Z1643⟩,⟨Z2735,Z6698,Z2735,Z2735⟩,Z3806⟩,⟨⟨(R Z650 u69 69),(R (R Z5382 u90 90) u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1846,Z5821,Z1846,Z1846⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6890,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5462 u27 27) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2161 u46 46),Z6098,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3244,(R Z7129 u28 28),Z3244,Z3244⟩,(R Z4679 u117 117)⟩,⟨⟨(R u20 Z1193 20),(R Z5594 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2501 u104 104) u111 111),Z6420,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3569,(R Z7588 u28 28),Z3569,Z3569⟩,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z5314 u27 27) u90 90) u91 91),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u65 Z1701 65),Z5732,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2815 126),(R (R Z6745 u68 68) u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3862⟩,⟨⟨Z693,(R (R Z5404 u90 90) u117 117),Z693,Z693⟩,⟨Z1897,Z5846,Z1897,Z1897⟩,⟨(R Z3092 u64 64),Z6931,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4343 u27 27) u91 91)⟩,⟨⟨(R u20 Z989 20),(R (R (R Z5480 u27 27) u91 91) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u12 Z2251 12),(R Z6184 u75 75),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3321,(R Z7211 u75 75),Z3321,Z3321⟩,(R (R Z4952 u27 27) u91 91)⟩,⟨⟨(R Z1312 u28 28),(R (R Z5621 u107 107) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2586,Z6480,Z2586,Z2586⟩,⟨Z3619,(R Z7693 u28 28),Z3619,Z3619⟩,(R (R Z5214 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5220 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5628 u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2608,(R Z6496 u28 28),Z2608,Z2608⟩,⟨Z3644,Z7708,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5319 u27 27) u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1724,Z5738,Z1724,Z1724⟩,⟨(R u56 Z2826 56),(R (R Z6753 u68 68) u75 75),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3873⟩,⟨⟨Z703,(R Z5411 u90 90),Z703,Z703⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5855,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3105,Z6976,Z3105,Z3105⟩,Z4375⟩,⟨⟨(R Z1044 u23 23),(R (R Z5486 u27 27) u91 91),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2256,(R Z6200 u75 75),Z2256,Z2256⟩,⟨Z3328,(R (R Z7238 u28 28) u75 75),Z3328,Z3328⟩,(R (R Z4959 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5247,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u126 Z1530 126),Z5658,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2661,(R Z6544 u28 28),Z2661,Z2661⟩,⟨Z3718,(R Z7750 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5346 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1763 u106 106),(R Z5766 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2940 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4063 u27 27) u91 91)⟩,⟨⟨(R u12 Z777 12),(R (R Z5432 u27 27) u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5976 u68 68),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7049 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4467⟩,⟨⟨(R Z1098 u30 30),(R (R Z5508 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2318 u46 46),Z6292,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3425,(R Z7451 u28 28),Z3425,Z3425⟩,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5271 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5679 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2683 56),Z6600,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3776⟩,⟨⟨Z620,(R Z5366 u90 90),Z620,Z620⟩,⟨(R u40 Z1824 40),(R Z5796 u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u121 Z2956 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4227⟩,⟨⟨(R u65 Z856 65),(R (R Z5449 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),(R Z6022 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3208 126),Z7103,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4587 u106 106)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5570,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2407,Z6394,Z2407,Z2407⟩,⟨Z3519,(R Z7527 u28 28),Z3519,Z3519⟩,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5296,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1655,(R Z5712 u106 106),Z1655,Z1655⟩,⟨Z2772,(R Z6719 u68 68),Z2772,Z2772⟩,Z3827⟩,⟨⟨(R Z674 u46 46),(R (R Z5389 u90 90) u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5830,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u57 Z3019 57),Z6897,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4307 u90 90)⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R (R (R Z5467 u27 27) u91 91) u106 106),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z2207,Z6124,Z2207,Z2207⟩,⟨(R Z3263 u111 111),(R Z7136 u28 28),(R Z3263 u111 111),(R Z3263 u111 111)⟩,Z4731⟩,⟨⟨(R u87 Z1210 87),(R Z5604 u117 117),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u57 Z2509 57),(R Z6438 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,(R (R Z7594 u28 28) u111 111),Z3594,Z3594⟩,(R Z5202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5233,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1461,(R Z5634 u117 117),Z1461,Z1461⟩,⟨Z2613,Z6506,Z2613,Z2613⟩,⟨Z3665,Z7728,Z3665,Z3665⟩⟩,⟨⟨Z446,(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),Z446,Z446⟩,⟨Z1734,(R Z5749 u117 117),Z1734,Z1734⟩,⟨(R u87 Z2869 87),(R (R Z6762 u68 68) u75 75),(R u87 Z2869 87),(R u87 Z2869 87)⟩,Z3877⟩,⟨⟨(R u7 Z713 7),(R (R Z5418 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u40 Z1936 40),(R Z5864 u117 117),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z3117,(R Z6993 u28 28),Z3117,Z3117⟩,Z4391⟩,⟨⟨(R u87 Z1051 87),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u12 Z2260 12),(R Z6232 u75 75),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3372,(R (R Z7253 u28 28) u75 75),Z3372,Z3372⟩,(R (R Z4964 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5257,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1542 126),(R (R Z5663 u106 106) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u56 Z2667 56),(R (R Z6560 u28 28) u111 111),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3735,(R (R Z7763 u28 28) u111 111),Z3735,Z3735⟩⟩,⟨⟨(R u12 Z548 12),(R Z5351 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1787,(R Z5772 u106 106),Z1787,Z1787⟩,⟨(R u57 Z2944 57),(R Z6818 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4091⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z5436 u27 27) u91 91),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u7 Z1992 7),(R Z5986 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3195 126),Z7076,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4519 u107 107)⟩,⟨⟨Z1103,Z5536,Z1103,Z1103⟩,⟨(R Z2344 u111 111),Z6308,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3445,(R Z7491 u28 28),Z3445,Z3445⟩,(R Z5022 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z5277 u107 107),Z247,Z247⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5687,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2695,(R Z6644 u111 111),Z2695,Z2695⟩,Z3783⟩,⟨⟨Z631,(R (R (R Z5373 u90 90) u106 106) u107 107),Z631,Z631⟩,⟨(R u40 Z1829 40),(R Z5806 u107 107),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u121 Z2960 121),(R Z6865 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4251⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u57 Z2102 57),Z6050,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3229,(R Z7108 u28 28),Z3229,Z3229⟩,(R Z4619 u107 107)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5583 u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2425,Z6404,Z2425,Z2425⟩,⟨Z3530,Z7535,Z3530,Z3530⟩,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5301,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1663 1),(R Z5717 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2781 62),(R Z6733 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3833⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5395 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u57 Z3030 57),(R Z6905 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4321 u27 27) u91 91)⟩,⟨⟨(R u20 Z974 20),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2243,(R Z6132 u28 28),Z2243,Z2243⟩,⟨(R u126 Z3302 126),Z7168,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4935⟩,⟨⟨(R u57 Z1244 57),(R Z5609 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2541 121),Z6448,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z7614,Z3610,Z3610⟩,(R Z5207 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5238 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1472 u30 30),Z5645,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2632,(R Z6524 u111 111),Z2632,Z2632⟩,⟨Z3696,(R Z7734 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u12 Z456 12),(R Z5333 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1750,(R (R Z5756 u106 106) u107 107),Z1750,Z1750⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6793 u68 68),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,Z3881⟩,⟨⟨(R u7 Z722 7),(R (R Z5423 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1968,(R Z5942 u111 111),Z1968,Z1968⟩,⟨Z3121,(R Z7000 u28 28),Z3121,Z3121⟩,Z4419⟩,⟨⟨Z1076,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1076,Z1076⟩,⟨(R (R Z2289 u106 106) u107 107),Z6248,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3378,(R Z7288 u75 75),Z3378,Z3378⟩,Z4983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5261,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1574 u23 23) u27 27),(R Z5667 u106 106),(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨(R u56 Z2672 56),(R Z6568 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3754,(R Z7768 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u12 Z555 12),(R Z5355 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5782 u106 106),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2948 57),(R Z6837 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4115⟩,⟨⟨(R u1 Z828 1),(R (R Z5441 u27 27) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1997 7),(R Z5996 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),Z7083,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4539 u117 117)⟩,⟨⟨Z1118,(R Z5549 u106 106),Z1118,Z1118⟩,⟨(R u126 Z2382 126),(R Z6340 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3454,Z7508,Z3454,Z3454⟩,Z5029⟩⟩,⟨⟨⟨Z268,(R Z5283 u107 107),Z268,Z268⟩,⟨Z1639,(R Z5694 u117 117),Z1639,Z1639⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6664 u111 111),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3801⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u40 Z1835 40),(R Z5816 u107 107),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u121 Z2964 121),(R Z6884 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4267 u90 90)⟩,⟨⟨Z882,(R (R Z5458 u27 27) u91 91),Z882,Z882⟩,⟨Z2151,Z6060,Z2151,Z2151⟩,⟨(R Z3233 u64 64),(R Z7125 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4665⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5590,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u40 Z2463 40),Z6414,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3564,(R Z7578 u28 28),Z3564,Z3564⟩,(R Z5194 u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5309 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1692 65),(R Z5728 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2789 62),(R (R Z6738 u28 28) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3859⟩,⟨⟨Z683,(R (R Z5399 u90 90) u117 117),Z683,Z683⟩,⟨Z1893,Z5842,Z1893,Z1893⟩,⟨(R u121 Z3055 121),Z6923,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4331 u27 27) u91 91) u106 106)⟩,⟨⟨(R u20 Z982 20),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2248,Z6168,Z2248,Z2248⟩,⟨Z3317,(R Z7203 u75 75),Z3317,Z3317⟩,(R Z4944 u90 90)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R Z5615 u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2581,Z6464,Z2581,Z2581⟩,⟨Z3616,(R Z7688 u28 28),Z3616,Z3616⟩,(R (R Z5211 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5242,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1496,Z5652,Z1496,Z1496⟩,⟨Z2646,Z6532,Z2646,Z2646⟩,⟨Z3712,(R Z7742 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5341 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1759 u106 106),(R Z5761 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u57 Z2935 57),(R Z6802 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3885⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1973 u104 104),(R (R Z5964 u68 68) u75 75),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7038 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4443⟩,⟨⟨Z1088,(R (R Z5501 u27 27) u91 91),Z1088,Z1088⟩,⟨Z2295,Z6264,Z2295,Z2295⟩,⟨Z3385,Z7407,Z3385,Z3385⟩,(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5267,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 Z1588 87),(R Z5673 u107 107),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u56 Z2677 56),Z6588,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3760,Z7814,Z3760,Z3760⟩⟩,⟨⟨(R u12 Z564 12),(R Z5362 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1818,(R Z5789 u107 107),Z1818,Z1818⟩,⟨(R u121 Z2952 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4199⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5445 u27 27) u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z6004 u68 68),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 Z3204 126),(R Z7092 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4567 u106 106)⟩,⟨⟨Z1125,(R Z5558 u107 107),Z1125,Z1125⟩,⟨(R u126 Z2394 126),Z6358,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7521,Z3501,Z3501⟩,Z5036⟩⟩,⟨⟨⟨Z292,Z5290,Z292,Z292⟩,⟨Z1644,Z5701,Z1644,Z1644⟩,⟨Z2740,(R Z6708 u111 111),Z2740,Z2740⟩,Z3808⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5383 u90 90) u107 107),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1847,Z5822,Z1847,Z1847⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6892,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4283 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5463 u27 27) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2162 u46 46),Z6108,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3258 u111 111),(R Z7130 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩,Z4691⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),Z5597,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6422,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3570,(R Z7589 u28 28),Z3570,Z3570⟩,(R (R Z5198 u90 90) u106 106)⟩⟩,⟨⟨⟨Z387,(R (R (R Z5315 u27 27) u90 90) u91 91),Z387,Z387⟩,⟨(R u65 Z1703 65),Z5733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),(R Z6746 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩,⟨⟨Z695,(R Z5406 u90 90),Z695,Z695⟩,⟨Z1902,(R Z5848 u117 117),Z1902,Z1902⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6949 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4351 u27 27) u91 91)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5481 u27 27) u91 91),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u12 Z2252 12),(R Z6188 u75 75),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3322,(R Z7213 u75 75),Z3322,Z3322⟩,(R (R Z4954 u27 27) u91 91)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z5623 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2589,(R Z6484 u111 111),Z2589,Z2589⟩,⟨Z3620,(R (R Z7694 u28 28) u111 111),Z3620,Z3620⟩,(R (R Z5215 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5221 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5630,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2610,Z6500,Z2610,Z2610⟩,⟨Z3645,Z7714,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5320 u27 27) u90 90) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1726,(R Z5739 u117 117),Z1726,Z1726⟩,⟨(R u56 Z2827 56),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3874⟩,⟨⟨Z704,(R (R Z5413 u90 90) u117 117),Z704,Z704⟩,⟨Z1924,Z5856,Z1924,Z1924⟩,⟨Z3106,Z6978,Z3106,Z3106⟩,Z4379⟩,⟨⟨(R Z1046 u23 23),(R (R Z5487 u27 27) u91 91),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u12 Z2257 12),(R Z6212 u75 75),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3335,(R Z7244 u75 75),Z3335,Z3335⟩,(R (R Z4960 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5249 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1535 126),(R Z5659 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2663,(R Z6554 u28 28),Z2663,Z2663⟩,⟨Z3719,(R (R Z7751 u28 28) u111 111),Z3719,Z3719⟩⟩,⟨⟨(R u12 Z500 12),(R Z5347 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1764 u106 106),(R Z5767 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2941 57),(R Z6810 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4071⟩,⟨⟨Z800,(R (R (R Z5433 u27 27) u91 91) u106 106),Z800,Z800⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5978 u68 68),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7057,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4475 u106 106)⟩,⟨⟨(R Z1100 u30 30),(R Z5517 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2319 u46 46),Z6296,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3433,Z7462,Z3433,Z3433⟩,(R (R Z5017 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5273 u106 106) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5683 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6626,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3778⟩,⟨⟨Z621,(R (R Z5369 u90 90) u117 117),Z621,Z621⟩,⟨(R u40 Z1825 40),(R (R Z5798 u107 107) u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2957 121),(R Z6856 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4231⟩,⟨⟨Z859,(R (R (R Z5450 u27 27) u91 91) u117 117),Z859,Z859⟩,⟨(R u57 Z2089 57),(R Z6024 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),(R Z7104 u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4595 u107 107)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5575,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2413,Z6398,Z2413,Z2413⟩,⟨Z3524,(R (R Z7528 u28 28) u111 111),Z3524,Z3524⟩,Z5046⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5297,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1656,(R (R Z5713 u106 106) u117 117),Z1656,Z1656⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6720 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3828⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5390 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5831,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u57 Z3020 57),Z6899,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4311 u90 90)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z5468 u27 27) u91 91) u106 106),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2210,Z6126,Z2210,Z2210⟩,⟨(R u126 Z3291 126),Z7146,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4921 u90 90)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5606,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2512 57),(R Z6440 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,(R Z7595 u28 28),Z3595,Z3595⟩,(R Z5203 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5235,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1469 u30 30),Z5636,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2619,Z6508,Z2619,Z2619⟩,⟨Z3675,Z7729,Z3675,Z3675⟩⟩,⟨⟨Z450,(R (R (R Z5325 u27 27) u90 90) u91 91),Z450,Z450⟩,⟨Z1735,Z5752,Z1735,Z1735⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),(R Z6779 u68 68),(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,Z3878⟩,⟨⟨(R u7 Z716 7),(R (R Z5419 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 Z1937 40),Z5868,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3118,(R Z6994 u28 28),Z3118,Z3118⟩,Z4399⟩,⟨⟨Z1054,(R (R Z5492 u27 27) u91 91),Z1054,Z1054⟩,⟨(R u12 Z2261 12),Z6236,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3373,(R (R (R Z7254 u28 28) u75 75) u111 111),Z3373,Z3373⟩,Z4977⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5258 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1546 126),(R Z5664 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2668,(R Z6562 u28 28),Z2668,Z2668⟩,⟨Z3737,(R Z7764 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u12 Z550 12),(R Z5352 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1788,(R Z5773 u106 106),Z1788,Z1788⟩,⟨(R u57 Z2945 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4095⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5437 u27 27) u91 91),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u7 Z1993 7),(R Z5988 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),Z7078,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4523⟩,⟨⟨Z1105,Z5540,Z1105,Z1105⟩,⟨(R Z2345 u111 111),(R Z6310 u28 28),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3446,Z7497,Z3446,Z3446⟩,(R Z5023 u107 107)⟩⟩,⟨⟨⟨Z262,(R Z5279 u107 107),Z262,Z262⟩,⟨Z1633,Z5688,Z1633,Z1633⟩,⟨Z2700,Z6646,Z2700,Z2700⟩,Z3786⟩,⟨⟨Z632,(R (R Z5374 u90 90) u106 106),Z632,Z632⟩,⟨(R u40 Z1830 40),(R (R Z5807 u107 107) u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u121 Z2961 121),(R Z6867 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4255 u27 27) u90 90) u91 91)⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5455 u27 27) u91 91) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u121 Z2126 121),Z6052,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3230,(R Z7118 u28 28),Z3230,Z3230⟩,Z4643⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5586,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2427,Z6406,Z2427,Z2427⟩,⟨Z3531,(R Z7561 u111 111),Z3531,Z3531⟩,(R Z5053 u117 117)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5302,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1666 1),(R Z5718 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6734 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3835⟩,⟨⟨Z679,(R Z5396 u90 90),Z679,Z679⟩,⟨Z1879,Z5838,Z1879,Z1879⟩,⟨(R u57 Z3032 57),(R Z6906 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4323 u27 27) u91 91)⟩,⟨⟨(R u20 Z976 20),(R (R (R Z5473 u27 27) u91 91) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2244,Z6136,Z2244,Z2244⟩,⟨(R u126 Z3303 126),(R Z7188 u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R (R Z4937 u27 27) u90 90) u91 91)⟩,⟨⟨(R u57 Z1245 57),(R Z5610 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2542 121),Z6452,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7627 u111 111),Z3613,Z3613⟩,(R (R Z5208 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5239,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1485,Z5646,Z1485,Z1485⟩,⟨Z2634,Z6526,Z2634,Z2634⟩,⟨Z3707,(R Z7737 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z459,(R Z5338 u90 90),Z459,Z459⟩,⟨Z1751,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1751,Z1751⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6794 u68 68),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,Z3882⟩,⟨⟨(R u7 Z723 7),(R (R Z5424 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1969,(R Z5954 u68 68),Z1969,Z1969⟩,⟨Z3123,Z7003,Z3123,Z3123⟩,Z4427⟩,⟨⟨Z1077,(R (R Z5497 u27 27) u91 91),Z1077,Z1077⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6252,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3380,(R Z7292 u75 75),Z3380,Z3380⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5262,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1577 u23 23),(R (R Z5668 u106 106) u117 117),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6572,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3756,Z7799,Z3756,Z3756⟩⟩,⟨⟨(R u12 Z557 12),(R Z5356 u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5784 u106 106) u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2949 121),(R Z6838 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4119⟩,⟨⟨(R u1 Z830 1),(R (R Z5442 u27 27) u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5998 u68 68),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u126 Z3201 126),Z7084,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4545⟩,⟨⟨Z1121,(R Z5550 u106 106),Z1121,Z1121⟩,⟨(R u126 Z2384 126),Z6348,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3455,(R Z7512 u28 28),Z3455,Z3455⟩,Z5030⟩⟩,⟨⟨⟨Z269,(R Z5284 u107 107),Z269,Z269⟩,⟨Z1640,Z5696,Z1640,Z1640⟩,⟨(R (R Z2717 u84 84) u120 120),Z6672,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3803⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5380 u90 90) u106 106),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u40 Z1836 40),Z5817,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6888,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4271 u90 90)⟩,⟨⟨Z897,(R (R Z5459 u27 27) u91 91),Z897,Z897⟩,⟨(R Z2157 u46 46),(R Z6062 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3234 u64 64),Z7126,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4667⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5591,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6416,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,Z7584,Z3566,Z3566⟩,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5312,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2790 62),(R Z6740 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3860⟩,⟨⟨Z689,(R Z5401 u90 90),Z689,Z689⟩,⟨Z1894,(R Z5843 u117 117),Z1894,Z1894⟩,⟨(R (R Z3069 u91 91) u107 107),Z6926,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R (R (R Z4335 u27 27) u91 91) u107 107)⟩,⟨⟨(R u20 Z983 20),(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u12 Z2249 12),(R Z6172 u75 75),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3318,(R Z7204 u75 75),Z3318,Z3318⟩,(R Z4946 u90 90)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z5616 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2582,Z6468,Z2582,Z2582⟩,⟨Z3617,(R Z7689 u28 28),Z3617,Z3617⟩,(R (R (R Z5212 u27 27) u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5243 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1497,(R Z5653 u106 106),Z1497,Z1497⟩,⟨Z2649,(R Z6536 u28 28),Z2649,Z2649⟩,⟨Z3713,(R Z7744 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5342 u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1760 u106 106),(R Z5762 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 Z2936 57),(R Z6804 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3886⟩,⟨⟨(R u12 Z771 12),(R (R Z5429 u27 27) u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1974 u104 104),(R Z5968 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7039 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4447⟩,⟨⟨Z1092,(R (R Z5502 u27 27) u91 91),Z1092,Z1092⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,⟨Z3386,Z7409,Z3386,Z3386⟩,Z4996⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z5268 u106 106) u107 107),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u87 Z1594 87),(R Z5674 u107 107),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u56 Z2678 56),(R Z6592 u111 111),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3762,Z7828,Z3762,Z3762⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5363 u90 90) u106 106),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u40 Z1819 40),(R Z5790 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2953 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4211⟩,⟨⟨(R u65 Z847 65),(R (R Z5446 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z6008 u68 68),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u126 Z3205 126),Z7093,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4575 u106 106) u117 117)⟩,⟨⟨Z1126,Z5559,Z1126,Z1126⟩,⟨Z2402,(R Z6362 u28 28),Z2402,Z2402⟩,⟨Z3505,(R Z7522 u28 28),Z3505,Z3505⟩,(R Z5038 u117 117)⟩⟩,⟨⟨⟨Z293,Z5292,Z293,Z293⟩,⟨Z1649,(R Z5704 u117 117),Z1649,Z1649⟩,⟨Z2741,Z6710,Z2741,Z2741⟩,Z3809⟩,⟨⟨Z652,(R (R Z5384 u90 90) u107 107),Z652,Z652⟩,⟨Z1852,(R Z5824 u117 117),Z1852,Z1852⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6893,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4287 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2194,Z6112,Z2194,Z2194⟩,⟨Z3259,(R Z7133 u28 28),Z3259,Z3259⟩,Z4707⟩,⟨⟨(R u56 Z1197 56),(R Z5599 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2504 u104 104) u111 111),Z6424,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3589,(R Z7590 u28 28),Z3589,Z3589⟩,(R (R Z5199 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R (R Z5316 u27 27) u90 90) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1712,(R Z5734 u117 117),Z1712,Z1712⟩,⟨(R u126 Z2818 126),(R (R Z6749 u68 68) u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3864⟩,⟨⟨Z696,(R Z5407 u90 90),Z696,Z696⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5849 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6955,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R (R Z4355 u27 27) u91 91) u117 117)⟩,⟨⟨Z1023,(R (R Z5482 u27 27) u91 91),Z1023,Z1023⟩,⟨Z2253,(R Z6192 u75 75),Z2253,Z2253⟩,⟨Z3323,(R (R Z7217 u28 28) u75 75),Z3323,Z3323⟩,(R (R (R Z4956 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5624 u107 107),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2598,Z6492,Z2598,Z2598⟩,⟨Z3632,(R Z7695 u28 28),Z3632,Z3632⟩,(R (R Z5216 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24884 ok24884)
