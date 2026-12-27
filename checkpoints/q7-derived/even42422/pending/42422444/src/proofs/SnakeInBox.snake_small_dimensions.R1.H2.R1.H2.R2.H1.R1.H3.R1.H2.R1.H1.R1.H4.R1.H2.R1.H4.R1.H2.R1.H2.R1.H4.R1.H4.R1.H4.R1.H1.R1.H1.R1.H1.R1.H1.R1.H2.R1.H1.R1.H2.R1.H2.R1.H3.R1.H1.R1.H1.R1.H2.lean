import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s18051 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1026943867054456904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015911276699) (lf 936842191987621924) (lf 105015911276699) (lf 105015911276699)) (lf 136355080093924) (lf 864785690750517292)) (node (node (lf 12013723795) (lf 1117019159479009382) (lf 12013723795) (lf 12013723795)) (node (lf 43435608825923) (lf 1044949475913433156) (lf 43435608825923) (lf 43435608825923)) (lf 1941725) (lf 9150620983040286703660)) (node (node (lf 6375612447) (lf 828753600028393480) (lf 6375612447) (lf 6375612447)) (lf 48933972254741) (lf 918828887084204043) (lf 105557948629046)) (node (node (lf 58827831894059) (lf 7231817312605183361044) (lf 58827831894059) (lf 58827831894059)) (lf 6913040483) (lf 7527046286976412385308) (lf 9150611983537613340730))) (node (node (node (lf 13221568645) (lf 1117004865827684428) (lf 13221568645) (lf 13221568645)) (node (lf 35738356244527) (lf 828759099599880230) (lf 35738356244527) (lf 35738356244527)) (lf 901224) (lf 1008900880973873196)) (node (node (lf 12416376969) (lf 1103478676735262756) (lf 12416376969) (lf 12416376969)) (lf 57729259986953) (lf 3211529) (lf 981890277923356724)) (node (node (lf 15101075617) (lf 8560172030501967134728) (lf 15101075617) (lf 15101075617)) (lf 66526426865737) (lf 102259413696523) (lf 136347495497782)) (node (node (lf 26391299309580) (lf 8560036929110215540756) (lf 26391299309580) (lf 26391299309580)) (lf 57181383442468) (lf 918820090991263772) (lf 981890277923520576))) (node (node (node (lf 1155085) (lf 1035947767908483156) (lf 1155085) (lf 1155085)) (node (lf 869299194305052832) (lf 936857585284857894) (lf 869299194305052832) (lf 869299194305052832)) (lf 2023635) (lf 94563771940908)) (node (node (lf 50031738724379) (lf 5682227753418909384712) (lf 50031738724379) (lf 50031738724379)) (lf 14631395522) (lf 3244315) (lf 1008918473160097844)) (node (node (lf 3557138469) (lf 828747003226963980) (lf 3557138469) (lf 3557138469)) (lf 15101305051) (lf 136347495497735) (lf 7114244150)) (node (node (lf 7449468971) (lf 7305631313796454940698) (lf 7449468971) (lf 7449468971)) (lf 61029808136231) (lf 8486367050803601473564) (lf 8486511185782886891584))) (node (node (node (lf 1450125) (lf 1117018059967332438) (lf 1450125) (lf 1450125)) (node (lf 46734412128323) (lf 8560172052492199690288) (lf 46734412128323) (lf 46734412128323)) (lf 16712130791) (lf 94565114216492)) (node (node (lf 18143888187405) (lf 5903651732698609958920) (lf 18143888187405) (lf 18143888187405)) (lf 8707854107422429315212) (lf 774704900767711243) (lf 1026940568519524404)) (node (node (lf 15436406946) (lf 8560027917512914272268) (lf 15436406946) (lf 15436406946)) (lf 6510329944) (lf 1117012562409111559) (lf 918836583665827898)) (node (node (lf 3557179428) (lf 8560027928508030550048) (lf 3557179428) (lf 3557179428)) (lf 57731273498697) (lf 1116978477548601372) (lf 123151745450056)))) (node (node (node (node (lf 1335443) (lf 1035953265466703944) (lf 1335443) (lf 1335443)) (node (lf 855787295844221082) (lf 7305703376888051138596) (lf 855787295844221082) (lf 855787295844221082)) (lf 61030076604459) (lf 94563771777068)) (node (node (lf 1220629) (lf 1103489669972656136) (lf 1220629) (lf 1220629)) (node (lf 56630687899719) (lf 972891882009591878) (lf 56630687899719) (lf 56630687899719)) (lf 16577847519) (lf 112155286749236)) (node (node (lf 53330676293661) (lf 7969741112153366380552) (lf 53330676293661) (lf 53330676293661)) (lf 52232775720983) (lf 1116987273641295883) (lf 1008911876090232886)) (node (node (lf 102266125508770) (lf 8559982885914686996500) (lf 102266125508770) (lf 102266125508770)) (lf 7181459491) (lf 8486276978811053899804) (lf 105558888218688))) (node (node (node (lf 11074183301) (lf 8412724216084984234060) (lf 11074183301) (lf 11074183301)) (node (lf 12953575611) (lf 855785095410728998) (lf 12953575611) (lf 12953575611)) (lf 852016) (lf 864785691287486508)) (node (node (lf 12416360585) (lf 1103509463195516966) (lf 12416360585) (lf 12416360585)) (lf 57730333745161) (lf 3244301) (lf 105560230330420)) (node (node (lf 6644080675) (lf 1044949471886901256) (lf 6644080675) (lf 6644080675)) (lf 1794139) (lf 981886979388424203) (lf 1008918473160097846)) (node (node (lf 130304007577741) (lf 114361558532116) (lf 130304007577741) (lf 130304007577741)) (lf 128108474425541) (lf 1008892084880850972) (lf 105560230494272))) (node (node (node (lf 9887797121270128132100) (lf 123152416637012) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6644392003) (lf 8781623047872106397734) (lf 6644392003) (lf 6644392003)) (lf 1728691) (lf 1035922479140896812)) (node (node (lf 85232590831888008332066826) (lf 8559919828922833928200) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 5167988748) (lf 3244321) (lf 5772050484)) (node (node (lf 55528894341157) (lf 936833394283855884) (lf 55528894341157) (lf 55528894341157)) (lf 15101304989) (lf 112157300195339) (lf 1035947767908483126)) (node (node (lf 401453) (lf 7231862351899992031258) (lf 401453) (lf 401453)) (lf 131407277777063) (lf 85767544700956) (lf 9150611986836148224064))) (node (node (node (lf 1712265) (lf 8486511200076538052698) (lf 1712265) (lf 1712265)) (node (lf 42336097181701) (lf 8781623053369664536624) (lf 42336097181701) (lf 42336097181701)) (lf 8121139304) (lf 1026915279752052780)) (node (node (lf 88521223397517) (lf 7305631303900850290696) (lf 88521223397517) (lf 88521223397517)) (lf 7449862223) (lf 85766739034123) (lf 1035951066443415604)) (node (node (lf 2617548809) (lf 8560036924712169029644) (lf 2617548809) (lf 2617548809)) (lf 123710025212113) (lf 1035953265466703883) (lf 1026922976333332538)) (node (node (lf 531458844581576742) (lf 114361558630432) (lf 531458844581576742) (lf 531458844581576742)) (lf 66527500755017) (lf 85769021210652) (lf 136347495596104)))) (node (node (node (node (lf 872488965) (lf 1117019159478976584) (lf 872488965) (lf 872488965)) (node (lf 12685107373) (lf 114361558663204) (lf 12685107373) (lf 12685107373)) (lf 58830449360938) (lf 1035922479140732972)) (node (node (lf 46732801122309) (lf 1103466580496564236) (lf 46732801122309) (lf 46732801122309)) (node (lf 15436669122) (lf 1071975472529522776) (lf 15436669122) (lf 15436669122)) (lf 16510730430) (lf 125351036895284)) (node (node (lf 1319069) (lf 7231916385199915925512) (lf 1319069) (lf 1319069)) (lf 53332287348821) (lf 126450682724363) (lf 112155286896694)) (node (node (lf 12483649698) (lf 936836693355659284) (lf 12483649698) (lf 12483649698)) (lf 15504007363) (lf 85766739230748) (lf 105560230395968))) (node (node (node (lf 188423) (lf 1117004865827848268) (lf 188423) (lf 188423)) (node (lf 4362584112) (lf 114361558679590) (lf 4362584112) (lf 4362584112)) (lf 811091) (lf 8043645201829859950636)) (node (node (lf 14563942537) (lf 1103490773510832196) (lf 14563942537) (lf 14563942537)) (lf 58829979623499) (lf 3211535) (lf 5771952180)) (node (node (lf 15235063971) (lf 6124985642184786214924) (lf 15235063971) (lf 15235063971)) (lf 50033282596890) (lf 918839882200645643) (lf 119852807913526)) (node (node (lf 8707709976289488486564) (lf 6125057705276382412822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128108474179749) (lf 7527109337371195686940) (lf 1035933474257289280))) (node (node (node (lf 13758603405) (lf 136347495776340) (lf 13758603405) (lf 13758603405)) (node (lf 15235326147) (lf 8560172049193664806954) (lf 15235326147) (lf 15235326147)) (lf 2023543) (lf 8043699245025388494892)) (node (node (lf 102265051635858) (lf 6124985639985762959368) (lf 102265051635858) (lf 102265051635858)) (lf 130305886871693) (lf 3162439) (lf 7114227764)) (node (node (lf 125355869642914) (lf 7231844329804901122060) (lf 125355869642914) (lf 125355869642914)) (lf 53332690034775) (lf 119852807913483) (lf 123152416636982)) (node (node (lf 12886352044) (lf 7453250302382673575962) (lf 12886352044) (lf 12886352044)) (lf 135805726941351) (lf 1026906483658915868) (lf 112155958018120))) (node (node (node (lf 936845490254872712) (lf 9150612001129799385178) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 125907840311491) (lf 114362766786634) (lf 125907840311491) (lf 125907840311491)) (lf 136905775456441) (lf 8486484153190006341676)) (node (node (lf 8117288054694580748428) (lf 6493992579054663139336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 5839167571) (lf 981870486713761803) (lf 125351439925300)) (node (node (lf 7046750217) (lf 7969786150348663422988) (lf 7046750217) (lf 7046750217)) (lf 123709890896033) (lf 126450951569419) (lf 1116994970223018042)) (node (node (lf 1531963) (lf 936857584882204704) (lf 1531963) (lf 1531963)) (lf 860261) (lf 9150566931048665137180) (lf 126450683002952)))) (node (node (node (node (lf 2483200005) (lf 1008918473160163404) (lf 2483200005) (lf 2483200005)) (node (lf 12684992669) (lf 8560172045895129923620) (lf 12684992669) (lf 12684992669)) (lf 130307430383788) (lf 94562832269356)) (node (node (lf 85771907383428) (lf 1103500665894404116) (lf 85771907383428) (lf 85771907383428)) (lf 48933166964805) (lf 3195139) (lf 105557948629044)) (node (node (lf 15100813469) (lf 8560081958509419560968) (lf 15100813469) (lf 15100813469)) (lf 66526963769431) (lf 4832280583) (lf 123151745351734)) (node (node (lf 24741897609229) (lf 6494001592850987663380) (lf 24741897609229) (lf 24741897609229)) (lf 57731139264581) (lf 85769020932124) (lf 8412634137495366893632))) (node (node (node (lf 106507) (lf 7114244180) (lf 106507) (lf 106507)) (node (lf 106115691389105) (lf 7969849215037097885734) (lf 106115691389105) (lf 106115691389105)) (lf 2023669) (lf 864785693569187884)) (node (node (lf 972865490509791368) (lf 1103509465343000646) (lf 972865490509791368) (lf 972865490509791368)) (lf 120410282221763) (lf 3277077) (lf 126450682888244)) (node (node (lf 12013887651) (lf 936830095748923404) (lf 12013887651) (lf 12013887651)) (lf 999920078253867162) (lf 123151745351687) (lf 7114227766)) (node (node (lf 8707709976289488437388) (lf 114361558548502) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9003074083391570215076) (lf 864776895194464284) (lf 8412697187890150195264))) (node (node (node (lf 918828892453707908) (lf 1026943867054456918) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 14161633475) (lf 999900284157935664) (lf 14161633475) (lf 14161633475)) (lf 7986798679) (lf 94563772039212)) (node (node (lf 1286173) (lf 6051207670890045292552) (lf 1286173) (lf 1286173)) (lf 121510062301325) (lf 3285391) (lf 125351037157428)) (node (node (lf 3691307043) (lf 8560009903114404757516) (lf 3691307043) (lf 3691307043)) (lf 12913148743045081579550) (lf 123151745466379) (lf 136347495776310)) (node (node (lf 3959873587) (lf 8560172040397571784730) (lf 3959873587) (lf 3959873587)) (lf 9076843046387410583718) (lf 9150503880653881835548) (lf 112157300195400))) (node (node (node (lf 10403094675) (lf 9150621011627589025888) (lf 10403094675) (lf 10403094675)) (node (lf 1026932878448541828) (lf 936857587298123844) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1121531563521802424) (lf 8486511174787770613804)) (node (node (lf 8117414157133615890572) (lf 936838891573641224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 6107619411) (lf 94561490010123) (lf 102259413696566)) (node (node (lf 7046832137) (lf 8560172032700990390284) (lf 7046832137) (lf 7046832137)) (lf 1013431976714698912) (lf 774704901304713244) (lf 9150566947541339553850)) (node (node (lf 32438948806682) (lf 7305658340891777351716) (lf 32438948806682) (lf 32438948806682)) (lf 991337) (lf 9150593952646429409308) (lf 1026940568519524424))))) (node (node (node (node (node (lf 1204357) (lf 1035951066443415624) (lf 1204357) (lf 1204357)) (node (lf 105015911211163) (lf 7969759141945038684196) (lf 105015911211163) (lf 105015911211163)) (lf 15638249700) (lf 94562832252972)) (node (node (lf 14161207443) (lf 1103472077786349576) (lf 14161207443) (lf 14161207443)) (node (lf 47833655337027) (lf 1071971073677705284) (lf 47833655337027) (lf 47833655337027)) (lf 1941693) (lf 1116987273641803820)) (node (node (lf 2080595991) (lf 7231871349203642138632) (lf 2080595991) (lf 2080595991)) (lf 48384216547396) (lf 94563637493771) (lf 918839882200645686)) (node (node (lf 58827831861283) (lf 7305604288900155785236) (lf 58827831861283) (lf 58827831861283)) (lf 7181475939) (lf 774704903452196892) (lf 9150620990736868098106))) (node (node (node (lf 10000375941) (lf 8412697194487219961932) (lf 10000375941) (lf 10000375941)) (node (lf 35738356244511) (lf 7305703377987562766374) (lf 35738356244511) (lf 35738356244511)) (lf 7382827056) (lf 1116987273641377836)) (node (node (lf 14563860617) (lf 134704134389796) (lf 14563860617) (lf 14563860617)) (lf 57730333745221) (lf 3227913) (lf 1008911876090232884)) (node (node (lf 15101075617) (lf 936857583271591944) (lf 15101075617) (lf 15101075617)) (lf 66526963769417) (lf 918836583665713163) (lf 112155823800374)) (node (node (lf 24741830492172) (lf 7969786154746709934100) (lf 24741830492172) (lf 24741830492172)) (lf 55531914428452) (lf 85767544553500) (lf 1008911876090396736))) (node (node (node (lf 42334217805837) (lf 1117012562409111636) (lf 42334217805837) (lf 42334217805837)) (node (lf 869298094524989600) (lf 7969885243834116915238) (lf 869298094524989600) (lf 869298094524989600)) (lf 2023603) (lf 981879282807144492)) (node (node (lf 50031738740763) (lf 5903588682303826657288) (lf 50031738740763) (lf 50031738740763)) (lf 1679437) (lf 3277083) (lf 1026932871938015284)) (node (node (lf 6778363941) (lf 7231817308207136849932) (lf 6778363941) (lf 6778363941)) (lf 14832853197) (lf 136347495497739) (lf 136347495612470)) (node (node (lf 7449468967) (lf 936836693758312474) (lf 7449468967) (lf 7449468967)) (lf 4353927054535982596134) (lf 864776897476165660) (lf 1008911876761583680))) (node (node (node (lf 1712269) (lf 1117019159478976598) (lf 1712269) (lf 1712269)) (node (lf 55530505150531) (lf 7969885249331675054128) (lf 55530505150531) (lf 55530505150531)) (lf 2023655) (lf 1116987273641623596)) (node (node (lf 17594132414484) (lf 8559982879317617229832) (lf 17594132414484) (lf 17594132414484)) (lf 8707854109071898083468) (lf 85765396856843) (lf 1035947767908483124)) (node (node (lf 1884327) (lf 6494001588452941152268) (lf 1884327) (lf 1884327)) (lf 53332622901280) (lf 1117012562409111563) (lf 102260219117626)) (node (node (lf 3557179412) (lf 828753601639006240) (lf 3557179412) (lf 3557179412)) (lf 8121032807) (lf 981870486714236956) (lf 125351037141064)))) (node (node (node (node (lf 1597587) (lf 125351439925320) (lf 1597587) (lf 1597587)) (node (lf 855787295844155546) (lf 936845490522554404) (lf 855787295844155546) (lf 855787295844155546)) (lf 60480320979018) (lf 981879282806980652)) (node (node (lf 29139004465171) (lf 1103490769484300296) (lf 29139004465171) (lf 29139004465171)) (node (lf 56630687948871) (lf 1044949476047650886) (lf 56630687948871) (lf 56630687948871)) (lf 16577716415) (lf 5637586996)) (node (node (lf 1297071879269629980) (lf 8560036922513145774088) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 48934106488855) (lf 105557411659787) (lf 1026926274868150326)) (node (node (lf 11544125602) (lf 828750302298767380) (lf 11544125602) (lf 11544125602)) (lf 15504023779) (lf 774704904928591900) (lf 981890277923422272))) (node (node (node (lf 13221666949) (lf 9150593979034708475980) (lf 13221666949) (lf 13221666949)) (node (lf 12886466746) (lf 882806693175001126) (lf 12886466746) (lf 12886466746)) (lf 974947) (lf 7527136367765052981292)) (node (node (lf 14563844233) (lf 134704134488112) (lf 14563844233) (lf 14563844233)) (lf 468422744657674308) (lf 3260685) (lf 1116998268757737524)) (node (node (lf 11208532131) (lf 8781623031379431981064) (lf 11208532131) (lf 11208532131)) (lf 51683154083914) (lf 1026922976333217803) (lf 1035940071326974006)) (node (node (lf 103915460010125) (lf 936856484565254164) (lf 103915460010125) (lf 103915460010125)) (lf 128108474425509) (lf 1026906483658768412) (lf 1116998268757901376))) (node (node (node (lf 10537246853) (lf 1117015860944044116) (lf 10537246853) (lf 10537246853)) (node (lf 13356277955) (lf 7453277332776530870314) (lf 13356277955) (lf 13356277955)) (lf 1108019663920054450) (lf 94565114118188)) (node (node (lf 102814874558611) (lf 8781280757807751200776) (lf 102814874558611) (lf 102814874558611)) (lf 42336164282380) (lf 3277089) (lf 119852807913524)) (node (node (lf 55528894275589) (lf 7969687071156861091852) (lf 55528894275589) (lf 55528894275589)) (lf 14832738461) (lf 1117004865827602439) (lf 119853881704502)) (node (node (lf 4362477613) (lf 8560027925209495666714) (lf 4362477613) (lf 4362477613)) (lf 135805324288199) (lf 85767678918684) (lf 9150620994035402981440))) (node (node (node (lf 1450145) (lf 1008926170412744794) (lf 1450145) (lf 1450145)) (node (lf 55531042054213) (lf 114362364133444) (lf 55531042054213) (lf 55531042054213)) (lf 8121139288) (lf 94565114232876)) (node (node (lf 103914386186381) (lf 8560009900915381501960) (lf 103914386186381) (lf 103914386186381)) (lf 15101206733) (lf 918820090991050763) (lf 123152416636980)) (node (node (lf 7046750245) (lf 7453250294686092181516) (lf 7046750245) (lf 7046750245)) (lf 123710025179345) (lf 125351439925259) (lf 102261695512634)) (node (node (lf 531458844581576726) (lf 7305793446681575456800) (lf 531458844581576726) (lf 531458844581576726)) (lf 8121032807) (lf 1116978477548617756) (lf 119852807929928)))) (node (node (node (node (lf 4630585349) (lf 136347495776328) (lf 4630585349) (lf 4630585349)) (node (lf 12685107357) (lf 1044936279626416164) (lf 12685107357) (lf 12685107357)) (lf 15906676941) (lf 94565113954348)) (node (node (lf 10182981046450943836164) (lf 1103472078054785036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 15436669122) (lf 16510599358) (lf 136347495350324)) (node (node (lf 12953329821) (lf 7305703361494888349704) (lf 12953329821) (lf 12953329821)) (lf 48934106603593) (lf 7113965579) (lf 5637734454)) (node (node (lf 1417261) (lf 7969714097152671875092) (lf 1417261) (lf 1417261)) (lf 15504007331) (lf 85767678754844) (lf 1116998268757803072))) (node (node (node (lf 319495) (lf 119852807929940) (lf 319495) (lf 319495)) (node (lf 4362584096) (lf 972878685722574886) (lf 4362584096) (lf 4362584096)) (lf 811059) (lf 8265006130714777223212)) (node (node (lf 14564139169) (lf 134704134651972) (lf 14564139169) (lf 14564139169)) (lf 58829979639883) (lf 3244303) (lf 119852807815220)) (node (node (lf 11476983971) (lf 6493920523659648335884) (lf 11476983971) (lf 11476983971)) (lf 122610245066907) (lf 105558753935371) (lf 123151745450038)) (node (node (lf 8707655931444491223180) (lf 6493992586751244533782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9003074085041039229124) (lf 8412553052910864777244) (lf 105560230510656))) (node (node (node (lf 13758734477) (lf 1035947767908483158) (lf 13758734477) (lf 13758734477)) (node (lf 13624729795) (lf 8560181056392919564330) (lf 13624729795) (lf 13624729795)) (lf 8121147495) (lf 8265060173910305767468)) (node (node (lf 119857237680274) (lf 6493920521460625080328) (lf 119857237680274) (lf 119857237680274)) (lf 121510062301381) (lf 3342667) (lf 136347495596084)) (node (node (lf 1026915284114751620) (lf 7305631306099873546252) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 53332690034767) (lf 126450682986507) (lf 1117015860944044086)) (node (node (lf 1466419) (lf 936842191316533274) (lf 1466419) (lf 1466419)) (lf 131407143297191) (lf 85769021095964) (lf 981896874993221704))) (node (node (node (lf 1543675923) (lf 9150621008329054142554) (lf 1543675923) (lf 1543675923)) (node (lf 125907840311429) (lf 122059750834270) (lf 125907840311429) (lf 125907840311429)) (lf 136904835801273) (lf 981879283881033772)) (node (node (lf 8117414157133615939732) (lf 828752500516749320) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6107603027) (lf 1008892084880637963) (lf 1117018059967332404)) (node (node (lf 3288637449) (lf 8560081960708442816524) (lf 3288637449) (lf 3288637449)) (lf 123709622460577) (lf 1117019159478976519) (lf 1008908577555529786)) (node (node (lf 34088820293674) (lf 8560181050895361425440) (lf 34088820293674) (lf 34088820293674)) (lf 8121032805) (lf 8412724189696705167388) (lf 7114244168)))) (node (node (node (node (lf 4630683653) (lf 1117004865827668044) (lf 4630683653) (lf 4630683653)) (node (lf 864795044787617948) (lf 936857585150640164) (lf 864795044787617948) (lf 864795044787617948)) (lf 1957999) (lf 918828887084285996)) (node (node (lf 10256632915856606773254) (lf 134702523695130) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 57729259987013) (lf 3227907) (lf 918839882200645684)) (node (node (lf 123708011454621) (lf 114361558433800) (lf 123708011454621) (lf 123708011454621)) (lf 66526426882121) (lf 4832280587) (lf 125351037042742)) (node (node (lf 26941055082509) (lf 828753600833699860) (lf 26941055082509) (lf 26941055082509)) (lf 55531981545509) (lf 1116978477548339228) (lf 8486421113790339317824))) (node (node (node (lf 221195) (lf 136347495612500) (lf 221195) (lf 221195)) (node (lf 106115557171377) (lf 7305793449980110340134) (lf 106115557171377) (lf 106115557171377)) (lf 2007251) (lf 9150449846254446313516)) (node (node (lf 972878685320429716) (lf 134705745363048) (lf 972878685320429716) (lf 972878685320429716)) (lf 119860459299010) (lf 3162391) (lf 7114129460)) (node (node (lf 15235113123) (lf 7969660049559096819724) (lf 15235113123) (lf 15235113123)) (lf 999920078253801626) (lf 123151745351691) (lf 136347495596086)) (node (node (lf 3288719399) (lf 936856484699471894) (lf 3288719399) (lf 3288719399)) (lf 9003074085041038983332) (lf 8043645193033766928412) (lf 8486484164185122619456))) (node (node (node (lf 9961593105864873558022) (lf 1035951066443415638) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 15235375299) (lf 1044936280431722544) (lf 15235375299) (lf 15235375299)) (lf 7986798647) (lf 981879282807242796)) (node (node (lf 18143888236565) (lf 6124994647185017716744) (lf 18143888236565) (lf 18143888236565)) (lf 8707854109071898132676) (lf 3252619) (lf 7114244148)) (node (node (lf 6912663591) (lf 7231862344203410636812) (lf 6912663591) (lf 6912663591)) (lf 15101321435) (lf 126450683002891) (lf 8265006138411358617658)) (node (node (lf 12550824099) (lf 936857584479551514) (lf 12550824099) (lf 12550824099)) (lf 9076870067985174806694) (lf 85767679016988) (lf 1117004865827602504))) (node (node (node (lf 12013707411) (lf 1117015860944126048) (lf 12013707411) (lf 12013707411)) (node (lf 125357547602052) (lf 936859786321412164) (lf 125357547602052) (lf 125357547602052)) (lf 2007277) (lf 1008900881645305900)) (node (node (lf 2214846491) (lf 7969732104954111623176) (lf 2214846491) (lf 2214846491)) (lf 14698569923) (lf 837764092583575563) (lf 981886979388424246)) (node (node (lf 57177826181156) (lf 7969885229540465754124) (lf 57177826181156) (lf 57177826181156)) (lf 1013431976446263456) (lf 774704901438930972) (lf 8412724206189379584058)) (node (node (lf 105016045559987) (lf 7969741127546529169444) (lf 105016045559987) (lf 105016045559987)) (lf 860233) (lf 9150611967044938924060) (lf 1035947767908483144))))) (node (node (node (node (node (lf 1335429) (lf 123152416637000) (lf 1335429) (lf 1335429)) (node (lf 102816351084699) (lf 828759099465662500) (lf 102816351084699) (lf 102816351084699)) (lf 16644907238) (lf 918828887084269612)) (node (node (lf 12013756563) (lf 1103473177297993736) (lf 12013756563) (lf 12013756563)) (node (lf 47834058006599) (lf 8781695121958818873412) (lf 47834058006599) (lf 47834058006599)) (lf 1810621) (lf 105557411676212)) (node (node (lf 6375596059) (lf 7305658325498614562824) (lf 6375596059) (lf 6375596059)) (lf 48384216547348) (lf 1026915279751708683) (lf 105558753935414)) (node (node (lf 90067113590792198824411146) (lf 936833394820726804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7181492323) (lf 774704903586414620) (lf 1116994970223198266))) (node (node (node (lf 11074117765) (lf 8486484170782192386124) (lf 11074117765) (lf 11074117765)) (node (lf 35738356211759) (lf 7969786164642314584102) (lf 35738356211759) (lf 35738356211759)) (lf 901168) (lf 837764093523214380)) (node (node (lf 10805747849) (lf 1103500666968145956) (lf 10805747849) (lf 10805747849)) (lf 48933166948361) (lf 3178765) (lf 1026926274868150324)) (node (node (lf 1335331) (lf 8560199052099731406856) (lf 1335331) (lf 1335331)) (lf 16711950553) (lf 102260219002891) (lf 112155958018102)) (node (node (lf 26391299260428) (lf 8560081965106489327636) (lf 26391299260428) (lf 26391299260428)) (lf 57181383196708) (lf 85767678771228) (lf 1026926274868314176))) (node (node (node (lf 9887652997285959254020) (lf 1026943867054456916) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1597507) (lf 972891879862108198) (lf 1597507) (lf 1597507)) (lf 1859795) (lf 1008900880974020652)) (node (node (lf 50031738707987) (lf 6124949611188743929864) (lf 50031738707987) (lf 50031738707987)) (lf 42336231399437) (lf 3178785) (lf 112157300195380)) (node (node (lf 6778429477) (lf 7305604284502109274124) (lf 6778429477) (lf 6778429477)) (lf 14832853149) (lf 1026932871938015243) (lf 1008926169741606966)) (node (node (lf 1450033) (lf 7969714100451206758426) (lf 1450033) (lf 1450033)) (lf 128108608643271) (lf 9150449837458353291292) (lf 9150593972437638709312))) (node (node (node (lf 1319049) (lf 136347495776342) (lf 1319049) (lf 1319049)) (node (lf 46734412161093) (lf 8560181059691454447664) (lf 46734412161093) (lf 46734412161093)) (lf 2039929) (lf 981879282807259180)) (node (node (lf 17594132414476) (lf 8781343808202534502408) (lf 17594132414476) (lf 17594132414476)) (lf 7449731147) (lf 837755296490422283) (lf 1117012562409111604)) (node (node (lf 15436406946) (lf 828753600296828940) (lf 15436406946) (lf 15436406946)) (lf 6510329888) (lf 1035951066443415563) (lf 102260353335354)) (node (node (lf 29140413874196) (lf 7969741125347505913888) (lf 29140413874196) (lf 29140413874196)) (lf 7047274569) (lf 1008892084881113116) (lf 126450682986568)))) (node (node (node (node (lf 1597603) (lf 1117018059967332424) (lf 1597603) (lf 1597603)) (node (lf 846779546229620890) (lf 7969786163542802956324) (lf 846779546229620890) (lf 846779546229620890)) (lf 60480320978986) (lf 1008900880973856812)) (node (node (lf 46732801122323) (lf 134704134160392) (lf 46732801122323) (lf 46732801122323)) (node (lf 98531217785703672605851654) (lf 8781695123058330501190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040845503) (lf 5771804724)) (node (node (lf 1297089471455674396) (lf 8560054936911655288840) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 52232641372183) (lf 119852807651339) (lf 105560230330422)) (node (node (lf 12483657899) (lf 7231844334202947633172) (lf 12483657899) (lf 12483657899)) (lf 15369789635) (lf 9150359765465805717532) (lf 1026926274868215872))) (node (node (node (lf 13221798021) (lf 9150611993433217990732) (lf 13221798021) (lf 13221798021)) (node (lf 1581121) (lf 891813892429758502) (lf 1581121) (lf 1581121)) (lf 974931) (lf 864785692092792876)) (node (node (lf 14564139157) (lf 1103509463866605616) (lf 14564139157) (lf 14564139157)) (lf 1663051) (lf 3326221) (lf 112155286896692)) (node (node (lf 11476967587) (lf 8781695088973470040072) (lf 11476967587) (lf 11476967587)) (lf 51683154083866) (lf 1035930175722176523) (lf 1117004865827602486)) (node (node (lf 130303739076749) (lf 8560172037099036901396) (lf 130303739076749) (lf 130303739076749)) (lf 130307766132933) (lf 1116978477548355612) (lf 981890277923536960))) (node (node (node (lf 11610988677) (lf 1117018059967332436) (lf 11610988677) (lf 11610988677)) (node (lf 13624713411) (lf 7969786166841337839658) (lf 13624713411) (lf 13624713411)) (lf 2040053) (lf 1116987273641525292)) (node (node (lf 120409073885339) (lf 5682263782215928414216) (lf 120409073885339) (lf 120409073885339)) (lf 5167939596) (lf 3244331) (lf 123151745450036)) (node (node (lf 125905692565667) (lf 8559982881516640485388) (lf 125905692565667) (lf 125905692565667)) (lf 1008927827197264028) (lf 1117004865827602443) (lf 1117012562409111606)) (node (node (lf 532529) (lf 828753601236353050) (lf 532529) (lf 532529)) (lf 128108608413863) (lf 981870486714122268) (lf 1116998268758081600))) (node (node (node (lf 1712289) (lf 9150593986731289870426) (lf 1712289) (lf 1712289)) (node (lf 55531042086981) (lf 114362498351174) (lf 55531042086981) (lf 55531042086981)) (lf 8121024600) (lf 1116987273641639980)) (node (node (lf 121506572230797) (lf 8781370829800298774536) (lf 121506572230797) (lf 121506572230797)) (lf 15034097868) (lf 85767544340491) (lf 1117015860944044084)) (node (node (lf 3288653833) (lf 7969759128750899150860) (lf 3288653833) (lf 3288653833)) (lf 123710025113761) (lf 1117018059967332359) (lf 1116994970222919738)) (node (node (lf 16711688377) (lf 936856485370560544) (lf 16711688377) (lf 16711688377)) (lf 8121032805) (lf 8412697168098940895260) (lf 123151745466440)))) (node (node (node (node (lf 1409392645) (lf 112155958083660) (lf 1409392645) (lf 1409392645)) (node (lf 12953559213) (lf 7305793448880598712356) (lf 12953559213) (lf 12953559213)) (lf 15906676909) (lf 1116987273641361452)) (node (node (lf 10537312403) (lf 1103472078591655956) (lf 10537312403) (lf 10537312403)) (lf 1884359) (lf 15973728446) (lf 102259413696564)) (node (node (lf 15100813469) (lf 936845488643506184) (lf 15100813469) (lf 15100813469)) (lf 66526426882133) (lf 136347495333899) (lf 5771952182)) (node (node (lf 26941055131685) (lf 8560009907512451268628) (lf 26941055131685) (lf 26941055131685)) (lf 1035953273856082082) (lf 1026906483658752028) (lf 8043699256020504772672))) (node (node (node (lf 581639) (lf 123151745466452) (lf 581639) (lf 581639)) (node (lf 35738289045536) (lf 999900283486847014) (lf 35738289045536) (lf 35738289045536)) (lf 679987) (lf 8412580083304722071596)) (node (node (lf 14564139145) (lf 1103509465208782916) (lf 14564139145) (lf 14564139145)) (lf 58829979607107) (lf 3260687) (lf 123151745351732)) (node (node (lf 12013854883) (lf 828743704692031500) (lf 12013854883) (lf 12013854883)) (lf 122610245001371) (lf 1026926274868150283) (lf 125351037141046)) (node (node (lf 8707709976289488486540) (lf 6494001593950499291158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9003074085041039229092) (lf 837755299711893532) (lf 1116998268757917760))) (node (node (node (lf 112710479093893) (lf 119853881704534) (lf 112710479093893) (lf 112710479093893)) (node (lf 14161600707) (lf 909828291610361904) (lf 14161600707) (lf 14161600707)) (lf 8121147479) (lf 8412634126500250615852)) (node (node (lf 119859250954395) (lf 7969660047360073564168) (lf 119859250954395) (lf 119859250954395)) (lf 130306155323589) (lf 3211615) (lf 119852807929908)) (node (node (lf 125355399856260) (lf 936836692818788364) (lf 125355399856260) (lf 125355399856260)) (lf 53332690034719) (lf 136347495596039) (lf 1117018059967332406)) (node (node (lf 3691421747) (lf 8560081968405024210970) (lf 3691421747) (lf 3691421747)) (lf 9076870068535266394310) (lf 1116978477548503068) (lf 1008918473160097864))) (node (node (node (lf 1812111379) (lf 1117012562409242714) (lf 1812111379) (lf 1812111379)) (node (lf 125358017388738) (lf 127557308973160) (lf 125358017388738) (lf 125358017388738)) (lf 1121531563521933528) (lf 9150566939844758159404)) (node (node (lf 8117414157133615939724) (lf 7231862342004387381256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 5704933443) (lf 1035913683047514123) (lf 1117019159478976564)) (node (node (lf 7046832165) (lf 114361558466572) (lf 7046832165) (lf 7046832165)) (lf 1013431976714764496) (lf 1117019159478976523) (lf 1116994970223034426)) (node (node (lf 34088820293658) (lf 6494001601647080685604) (lf 34088820293658) (lf 34088820293658)) (lf 7047258185) (lf 8486511165991677591580) (lf 136347495612488)))) (node (node (node (node (lf 10000343173) (lf 1008918473160179788) (lf 10000343173) (lf 10000343173)) (node (lf 1564735) (lf 972891879727890468) (lf 1564735) (lf 1564735)) (lf 7449960551) (lf 94563637575724)) (node (node (lf 10256777031044682629126) (lf 1103500666297057306) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 40136939708425) (lf 3260675) (lf 105558753935412)) (node (node (lf 1581217) (lf 1044936277747367944) (lf 1581217) (lf 1581217)) (lf 53332287332425) (lf 123151745204235) (lf 126450682888246)) (node (node (lf 216197523944275980) (lf 936839991890591764) (lf 216197523944275980) (lf 216197523944275980)) (lf 57731139018789) (lf 864776894657511452) (lf 9150503900445091135552))) (node (node (node (lf 352267) (lf 1008926169741606996) (lf 352267) (lf 352267)) (node (lf 869299194305118384) (lf 936856485773213734) (lf 869299194305118384) (lf 869299194305118384)) (lf 2007219) (lf 918828887084433452)) (node (node (lf 972878685320413320) (lf 134706148016238) (lf 972878685320413320) (lf 972878685320413320)) (lf 13691871426) (lf 3227927) (lf 136347495497780)) (node (node (lf 1351717) (lf 8559955859918876213260) (lf 1351717) (lf 1351717)) (lf 990912328639266970) (lf 125351037042695) (lf 119852807929910)) (node (node (lf 4228259887) (lf 828750302701420570) (lf 4228259887) (lf 4228259887)) (lf 1892455) (lf 8265006121918684200988) (lf 9150566950839874437184))) (node (node (node (lf 1155209) (lf 123152416637014) (lf 1155209) (lf 1155209)) (node (lf 1613893) (lf 7305793455477668479024) (lf 1613893) (lf 1613893)) (lf 7986667575) (lf 1008900880974118956)) (node (node (lf 18143888236557) (lf 6493929528659879837704) (lf 18143888236557) (lf 18143888236557)) (lf 8117504253868195217548) (lf 3187075) (lf 136347495612468)) (node (node (lf 1368226) (lf 936838891842076684) (lf 1368226) (lf 1368226)) (lf 15034212570) (lf 1008926169741606923) (lf 8412580091001303466042)) (node (node (lf 12550824083) (lf 7969885237237047148570) (lf 12550824083) (lf 12550824083)) (lf 1908841) (lf 981870486714220572) (lf 5772050504))) (node (node (node (lf 14161191059) (lf 9150621013826612281444) (lf 14161191059) (lf 14161191059)) (node (lf 1026932878448541828) (lf 8560199085085080240196) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007261) (lf 9150593961442522431532)) (node (node (lf 2214846487) (lf 8560027915313891016712) (lf 2214846487) (lf 2214846487)) (lf 14698569875) (lf 864785690750451719) (lf 1008908577555300406)) (node (node (lf 1400875) (lf 8560262104693537964044) (lf 1400875) (lf 1400875)) (lf 1013430876934635680) (lf 7084324429206577840156) (lf 8486511182484352008250)) (node (node (lf 105016045559963) (lf 8560036937906308562980) (lf 105016045559963) (lf 105016045559963)) (lf 8121032777) (lf 9150620974244193681436) (lf 119853881704520))))) (node (node (node (node (node (lf 1597573) (lf 1117015860944044104) (lf 1597573) (lf 1597573)) (node (lf 855787295844221098) (lf 7231916400593078714404) (lf 855787295844221098) (lf 855787295844221098)) (lf 16644907236) (lf 94563637559340)) (node (node (lf 14161240211) (lf 1103478674856214536) (lf 14161240211) (lf 14161240211)) (node (lf 56630151028807) (lf 8560199086184591867974) (lf 56630151028807) (lf 56630151028807)) (lf 134156258083004) (lf 4832280628)) (node (node (lf 1318945) (lf 936839991085285384) (lf 1318945) (lf 1318945)) (lf 48384216432660) (lf 94565113888779) (lf 981890277923356726)) (node (node (lf 102815948431523) (lf 7969687075554907602964) (lf 102815948431523) (lf 102815948431523)) (lf 7181459523) (lf 8412490002516081475612) (lf 105558754000960))) (node (node (node (lf 13221601413) (lf 9150566957436944203852) (lf 13221601413) (lf 13221601413)) (node (lf 35738356211743) (lf 8560081975002093977638) (lf 35738356211743) (lf 35738356211743)) (lf 7382827056) (lf 9150422824656682041388)) (node (node (lf 14563942549) (lf 1103509463061299236) (lf 14563942549) (lf 14563942549)) (lf 57729259970569) (lf 3195149) (lf 1035933474257109044)) (node (node (lf 2885984291) (lf 972891877848842248) (lf 2885984291) (lf 2885984291)) (lf 16644833497) (lf 102260353220619) (lf 981896874993221686)) (node (node (lf 130303739125901) (lf 909828289731313684) (lf 130303739125901) (lf 130303739125901)) (lf 130307766132963) (lf 981870486713974812) (lf 1035933474257272896))) (node (node (node (lf 9887797112474035109892) (lf 1035951066443415636) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4765294659) (lf 1044949473900167206) (lf 4765294659) (lf 4765294659)) (lf 1859763) (lf 1026915279751938092)) (node (node (lf 85231410240267290920763402) (lf 6493884492663606050824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 5167988804) (lf 3211553) (lf 1117004865827602484)) (node (node (lf 29140078338053) (lf 7453178237092054122508) (lf 29140078338053) (lf 29140078338053)) (lf 15101305037) (lf 1035940071326973963) (lf 1026940568519524406)) (node (node (lf 4362477613) (lf 8560009910810986151962) (lf 4362477613) (lf 4362477613)) (lf 131407277777095) (lf 918820090991411228) (lf 1026926275271098432))) (node (node (node (lf 1450121) (lf 8412724223781565628506) (lf 1450121) (lf 1450121)) (node (lf 55530505183301) (lf 972891880533196848) (lf 55530505183301) (lf 55530505183301)) (lf 66528373178456) (lf 1008900880974135340)) (node (node (lf 15944663597068) (lf 7231844327605877866504) (lf 15944663597068) (lf 15944663597068)) (lf 7449731143) (lf 864776894657298443) (lf 1026943867054456884)) (node (node (lf 3288653861) (lf 7969741114352389636108) (lf 3288653861) (lf 3288653861)) (lf 6510280736) (lf 1117015860944044043) (lf 1008908577555415098)) (node (node (lf 3557064724) (lf 8560081971703559094304) (lf 3557064724) (lf 3557064724)) (lf 860263) (lf 1026906483659030556) (lf 7114227784)))) (node (node (node (node (lf 106663500726404) (lf 126450951569480) (lf 106663500726404) (lf 106663500726404)) (node (lf 12953559227) (lf 8560081973902582349860) (lf 12953559227) (lf 12953559227)) (lf 60480320782378) (lf 1026915279751774252)) (node (node (lf 46732801187861) (lf 1103509461182251016) (lf 46732801187861) (lf 46732801187861)) (node (lf 1630402) (lf 1044953874765250648) (lf 1630402) (lf 1630402)) (lf 16510730462) (lf 119852807667764)) (node (node (lf 1297089473536073756) (lf 828759097586614280) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 1777753) (lf 125351036878859) (lf 1116998268757737526)) (node (node (lf 102266125508770) (lf 7305631310497920057364) (lf 102266125508770) (lf 102266125508770)) (lf 15369789603) (lf 864776894657495068) (lf 1035933474257174592))) (node (node (node (lf 73735) (lf 9150621000632472748108) (lf 73735) (lf 73735)) (node (lf 35738356162593) (lf 909828290939273254) (lf 35738356162593) (lf 35738356162593)) (lf 974899) (lf 864785692227010604)) (node (node (lf 12416458889) (lf 134705745166440) (lf 12416458889) (lf 12416458889)) (lf 58829174317131) (lf 3162383) (lf 5637734452)) (node (node (lf 12013838499) (lf 6051198665889813790732) (lf 12013838499) (lf 12013838499)) (lf 51683154018330) (lf 1116994970222805003) (lf 5772050486)) (node (node (lf 6936768500368374268044) (lf 936859783100186644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 130307766132901) (lf 837755297430192156) (lf 1026926274868330560))) (node (node (node (lf 11611119757) (lf 1117019159478976596) (lf 11611119757) (lf 11611119757)) (node (lf 14161584323) (lf 909828291207708714) (lf 14161584323) (lf 14161584323)) (lf 2007269) (lf 918828887755554860)) (node (node (lf 120409073868947) (lf 5903624711100845686792) (lf 120409073868947) (lf 120409073868947)) (lf 130306155323595) (lf 3350935) (lf 125351037141044)) (node (node (lf 94569074278532) (lf 828750301761896460) (lf 94569074278532) (lf 94569074278532)) (lf 1826911) (lf 5772050443) (lf 1035951066443415606)) (node (node (lf 12953460909) (lf 8560036932408750424090) (lf 12953460909) (lf 12953460909)) (lf 131407143526567) (lf 1008892084880998428) (lf 112155823800392))) (node (node (node (lf 1712305) (lf 1026940568922259546) (lf 1712305) (lf 1712305)) (node (lf 46734412128261) (lf 999907981276201030) (lf 46734412128261) (lf 46734412128261)) (lf 136905775456473) (lf 8265123224305089069100)) (node (node (lf 6936696433977169445004) (lf 6125057697579801018376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1728595) (lf 85767678558219) (lf 1035953265466703924)) (node (node (lf 7046832167) (lf 7231916387398939181068) (lf 7046832167) (lf 7046832167)) (lf 123709890961617) (lf 1117018059967332363) (lf 9150503897146556252218)) (node (node (lf 16644571321) (lf 8560172043696106668064) (lf 16644571321) (lf 16644571321)) (lf 7047258185) (lf 8486484144393913319452) (lf 125351037157448)))) (node (node (node (node (lf 4630618117) (lf 981896874993287244) (lf 4630618117) (lf 4630618117)) (node (lf 12953559197) (lf 936856485638996004) (lf 12953559197) (lf 12953559197)) (lf 15906480301) (lf 864785690750533676)) (node (node (lf 10537312389) (lf 1103478675661520916) (lf 10537312389) (lf 10537312389)) (lf 15436669122) (lf 3162371) (lf 1116994970222805044)) (node (node (lf 12953329821) (lf 7969786148149640167432) (lf 12953329821) (lf 12953329821)) (lf 53332287348809) (lf 105557411676171) (lf 119852807815222)) (node (node (lf 26941055131661) (lf 936838892378947604) (lf 26941055131661) (lf 26941055131661)) (lf 1876069) (lf 1035913683047710748) (lf 8265060184905422045248))) (node (node (node (lf 1188989884648439812) (lf 125351037157460) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362469408) (lf 1044936279760633894) (lf 4362469408) (lf 4362469408)) (lf 64877763379250) (lf 8486367059599694495788)) (node (node (lf 828750302433935496) (lf 134704134668358) (lf 828750302433935496) (lf 828750302433935496)) (lf 99739700883462732043010058) (lf 3227925) (lf 125351037042740)) (node (node (lf 15235080355) (lf 7305577262904345001996) (lf 15235080355) (lf 15235080355)) (lf 999920078253867210) (lf 1035933474257109003) (lf 126450682986550)) (node (node (lf 8707709974640019669132) (lf 828753600967917590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9003056068993060733092) (lf 9150422815860589019164) (lf 8265123235300205346880))) (node (node (node (lf 112711552966797) (lf 1117012562409111638) (lf 112711552966797) (lf 112711552966797)) (node (lf 15235342531) (lf 114361558761520) (lf 15235342531) (lf 15235342531)) (lf 8121147447) (lf 9150503889449974857772)) (node (node (lf 119859250946194) (lf 8559955857719852957704) (lf 119859250946194) (lf 119859250946194)) (lf 114912724033677) (lf 3244383) (lf 123151745466420)) (node (node (lf 125355869642884) (lf 7969714092754625363980) (lf 125355869642884) (lf 125355869642884)) (lf 53332690001999) (lf 136347495596043) (lf 1117019159478976566)) (node (node (lf 3959857203) (lf 936856484967907354) (lf 3959857203) (lf 3959857203)) (lf 9076870068535266394278) (lf 8486421093999130017820) (lf 1026932871938015304))) (node (node (node (lf 1812127763) (lf 9150612004428334268512) (lf 1812127763) (lf 1812127763)) (node (lf 112163408068740) (lf 1044957171689521246) (lf 112163408068740) (lf 112163408068740)) (lf 1121531563521933496) (lf 8412724198492798189612)) (node (node (lf 8117414155484147122316) (lf 7305649318299359805448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5704933395) (lf 1116978477548142603) (lf 136347495776308)) (node (node (lf 7046733833) (lf 936856484028383244) (lf 7046733833) (lf 7046733833)) (lf 1013431976714764448) (lf 136347495776267) (lf 8412697184591615311930)) (node (node (lf 34088820228122) (lf 828753601907441700) (lf 34088820228122) (lf 34088820228122)) (lf 8121032777) (lf 1008892085552283676) (lf 1008926169741606984)))) (node (node (node (node (lf 11074084997) (lf 112157300277324) (lf 11074084997) (lf 11074084997)) (node (lf 35738356244535) (lf 828755801064947750) (lf 35738356244535) (lf 35738356244535)) (lf 1958118) (lf 981879282806997036)) (node (node (lf 1237138) (lf 1103472079396962336) (lf 1237138) (lf 1237138)) (lf 48933166964745) (lf 3178761) (lf 105558888153140)) (node (node (lf 1843361) (lf 936856483759947784) (lf 1843361) (lf 1843361)) (lf 66526963769429) (lf 136347495350283) (lf 7114129462)) (node (node (lf 26391299309604) (lf 7969741118750436147220) (lf 26391299309604) (lf 26391299309604)) (lf 57181383442500) (lf 85766739247132) (lf 105558888316992))) (node (node (node (lf 614411) (lf 1026940568519524436) (lf 614411) (lf 614411)) (node (lf 869299194305118368) (lf 7969876236634862157862) (lf 869299194305118368) (lf 869299194305118368)) (lf 2023651) (lf 94563637723180)) (node (node (lf 1269787) (lf 5460866824533992112136) (lf 1269787) (lf 1269787)) (lf 14631403723) (lf 3277079) (lf 112155823800372)) (node (node (lf 29140078338083) (lf 6272586616372495335436) (lf 29140078338083) (lf 29140078338083)) (lf 999919527894007962) (lf 125351037042699) (lf 123151745466422)) (node (node (lf 7449485359) (lf 7231844337501482516506) (lf 7449485359) (lf 7449485359)) (lf 57731273252903) (lf 8412580074508629049372) (lf 8412724209487914467392))) (node (node (node (lf 1319053) (lf 1117015860944044118) (lf 1319053) (lf 1319053)) (node (lf 42336097181763) (lf 7969876242132420296752) (lf 42336097181763) (lf 42336097181763)) (lf 2040055) (lf 1026915279752036396)) (node (node (lf 15944730714125) (lf 8781325793804024987656) (lf 15944730714125) (lf 15944730714125)) (lf 8707854109071898132620) (lf 3219847) (lf 1008926169741606964)) (node (node (lf 15436406946) (lf 7969732107153134878732) (lf 15436406946) (lf 15436406946)) (lf 1843297) (lf 1035947767908483083) (lf 9150449853951027707962)) (node (node (lf 102266595197074) (lf 7231862355198526914592) (lf 102266595197074) (lf 102266595197074)) (lf 7047274597) (lf 1008892084881096732) (lf 119852807913544))) (node (node (node (lf 10403111059) (lf 1117018059967381604) (lf 10403111059) (lf 10403111059)) (node (lf 125358017388676) (lf 972891881875374148) (lf 125358017388676) (lf 125358017388676)) (lf 2007229) (lf 9150611975841031946284)) (node (node (lf 4228128799) (lf 6494001586253917896712) (lf 4228128799) (lf 4228128799)) (lf 119860928987282) (lf 864785690750451723) (lf 1116994970222805046)) (node (node (lf 58827831877675) (lf 828747003763834900) (lf 58827831877675) (lf 58827831877675)) (lf 1859683) (lf 774704902646890524) (lf 9150593969139103825978)) (node (node (lf 105015911276715) (lf 7231889378995314442276) (lf 105015911276715) (lf 105015911276715)) (lf 136904835916005) (lf 1116978477548781596) (lf 1117012562409111624))))))
set_option maxRecDepth 524288 in
private def p18051 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e7e0b6816914092e761c583d8973706fc25943338666035a5ccc13502b92aae1098aaa972f096c2254abb866a2aea5cac083013d2e4e09182eb06f12e4610c80f5006a01e406b4b8f82322dfa5c6c0c116912e2e09080b89713083c2434b8788c6123a5c2c26b17070e0c1cf4b81885a0c125bfc34906f12df620e838508152dee10c841700ae06d25bcc02700b12dde09e84de878710741c283c296eb2404515829d14592dce230847696e30fc41c1814507412dbe22f847696db117c23c4b6b88b60e1421b4b6988a208742484b6781120c125b2c2b114e12d8e0ad83c296c30e0421b4b5f8836108223cc32508f102ee09080ba93170d2c16f497f86ba125249ac98b12fe037449a4b5d863e11aa5adc1d503c52d660a0857496af0e0c1d04b5588ae2d4e1fc846896a3023c0f14b4f856210425a6c14109bd2d2e09e81e0969305fc0fc4b4780ce090a4a4c0e101b625225a2c31f16870bcc1824b41890a090a4abc0df12ad04ee0bf81f2827304e409d844a967f112c09d820c967b04ac0af4b3b82f228da59cc20301a12cde179832c966b0fb41d24b3387060e8a598c1cb04612cbe1e9815e8957130c2558046965b021406b4ae380622b8a029c1cf042a105c02981b4965701fc04f4b29840608aa593c34b00ae03e2591c3f907e21bca58cc24300de0df244ec3810741226e17883110609224603c80d084ff07b423c425384a60a5a13ac275000e09fa2bac1d503c115c61a180570ad3033407b4565868a157e06683388ab70e3c0074553839a10a22a3c42b073d14de1c7838d001d14b6108848689eb072c0d041f78a8e157c2a981f70aca0d6c27a40e7811e039a27ac03f007a15c427a848f08a2117c2ad85750a230c5423544f58836103a0fbcb23007600e40fb85470abe15a429b85110a5a2c64243844d0aa615d418f80e509ea0334448889b113a017c58ec0ad01e5144601d803d0a2115a601d803d0ad214b4288cb250a2115a659181f7041e121c226844f0aa615d42b4855b063e11541f684668a8f00ec01f8b150aa507de0fb8b2709e907de0fb80e50a6d07de58e81f70a5a08a4249834f0a8e00ec01f832e964f00ec01f83450aa62c542af41f7963a00ec01f803d03ee0874249834f065e151e2af8b210686151a592c1d703f12c8e5908547082615c458f8568964300fc01c82c8963f00fc01e8b16963b156c22f8575063211442354b1b89160822072c03b0072039258cc03b0072084c27a80e58212039258bc38308212c5617983308977000c0a7409b802a00c4589809b09761292589c0e10089297e227815489a30b1400b804889970b1400b84ca806b0d2407c401380260a7401a84d1006d297652f8a63054a297252fc29d053e297a588c07f01a12a861998aa0960b0114582810c81ab034406a8087066d2c3e194835c961b095c12a844a9617093c13b4b0982aa0a36006827a84a300a4128828c847708ec2434b07805a09da582c4a7098d2b96127827a895312dc25443cb83ae07ca0d6c09d079600020d5c1ad0356121a25cc1d903e9055e2578156836712e400041af8366120c0d74ab58696085c079425180120262127c251049e112a26ec2f309b7099418144d9800e2ad2265c03915c9026e07e809a851b00a40a74037805e00da063c03b018d012601c8048819300ec0644035806a0a32022c03900890276018809c856f00fc15b40478072011a24dc4db093512de26d84b6895f1374257449789ba125a24ec4d90995000624e80008937126c0004497892e0002078c0fb01e10ed622783b488eb113423a43b3889e0eca1ddc44f07750ede22783b68773113c1dc4477889a11da23cc44d08f12c0e129828e9603104c24340f1807601d406d80c681df03c424280ee89a70db41ae44cf899e134a04dc07301352bfe03081b695fb003413e44b58256055202dc4b500b52bee17c8aa895f30bc421b4ae595ca012225cc4d90971042e117810a89a3134424f4ae380b62b8c04e4af788ba10da257c4af00b5131612582768933000402d84c509312bd609681b495cb2b9402d44b18962016a579c2f906a20cb20c2c03d03092bc60e3823695df092c1474aed83ae078a575c1d703e9137e0eb81e08947136c25144a789be129a574c11b04852b9e07d80dd00b6011c572c4af09ba1292259c4b300b512f626d84bc95c712f426d84b28977137425d44c389b2130a268c4dd09a1131626f84b082af1314086415182a200140ab4ae180fe035a56fc12b02b904de003800d029d04d609a813708952b2e10b834b15950fa622983e908cd2b76178830495b704bc0074ad9839a08c256bc45f09212b5608d837c95a7082410581db03152b461a58051159f046407a4acd8276062a565c11700a203d2564c217090d2b1e1898ac585e20c0a561c003001609da560c20d157f04b40c54abd8452082255dc253057512fe10a84868797136425f4131878a0f2c225412f825e04c42254ab980fa0bfa55bc34705bd2ad600580989567113422f847895630dc42434aaf86d2121a148c24b05212ab61a58219090d2aae1a5848695530ac41954aa78562103a552c347090d2a8e15883309543021c0694a9f888a11040ae83d8953b115c2354a9b88d610bc0f04a99839610a254bc1d9043e07ca0b2c13302c92a561a88a9385f20caa0bdc15b02f5) (ReplayFast.packedGroup 6 0x4fc0828387000106ce1a78c6e8127130c191873b10861fa442885550cc6155c40d81d505620b1c164826904be078c0f0813f0332104403a81b301250c8e39183230e62314c3ef43238e6e0c8c38987e703aa115c15881e108d204f41ee8c6704ba0edc1c58b7d19251cde54e87130c3a0fa41b08737069e118c6378c550e091c8e3918c530f9d130e40c884b0e661f8441e884908ae0ac42358c9f08d1000606384c30001328654e87290e3213743a24c9f85460b1a64ec0f300be03da636c82b100e21ec1328c6c99370bcc5514c99800a003413b47958f1609943ca4c97880a0eca64ac2710771324e3f28323108d3246632866e98ef0d2c209800700aa09cc63b4c8f839210a2646c1c9033d322e223838f1889322664586bd19121bb2645cc8b17220c8c3574c8b8d6a0c843664c2d8e660c8438c4bf180ba02da5cdcc2d17362fc464541db83b6081a616cc8f185a3232647c83510960c6c3f04c8d900e0c4c42f4c8b90760c5c3f44c89862e1b72643c45f06ba31ba29ac0bf0a6932161c2841d08191a3622b84550d19320e0ed82088a6b0d3c29a4c818426076c0078c7f81963112636cc6d10d9076e0ed81dd001d14d629a8c6e98fb08a411f4c7b8e9a1d0c396875906a22aa263cc2b1152931de16082e098eb018c1704c738c422cc43844c7184522b4a566c207159a112a637c229092531b6633882a98d70d441b04c69822e0902633c2b1058d31960a081e098c70a3c1ec4c61889e104c5554b1388ae2c4a62fc12f029d317610e81070469316e0ea8c5983c608dc0448c57820e03ca62ac1cb07ee10a2629c3231539314620d8422989f041c1b34c4d87ba0eda625c5750eb121be1f683f710151d2e339886f184a1d2a624c31906461fca623c675184a1d32622c18b041910be217846a98870be432c4c29838a30a2620c2f9107530fe54a86c8987b0bc442b4c3b84da09ac3ec4399873210da61cc26d060530de016827a986b0f74283c14916ad063e240818f0a0d30ce0ea845b086d30c60ad82891445156e1dd83b504e6156a617c5750e7130166028844985b0c5419087ec985701040d24c1f8426033460f411180a2044407a4c29820e08da613c45f091d01660128058984b05242ba4c2384da2c5c165819912ad2e5e12c8b9698430c5418f8858983f0ce421d8486983b0c642ed4c1b821208ca40ac319102930660e281b0982f0c4441040cf85fa033c19c4535888614d2601cc0310ed305605f832e8bcb0c542f24c1383de02da608c3830815303e1f683ef1025303610a8be8938327041dd4c0b88aa2c4a604c0bf1649301e1fd8420980b0c6441b4c0386222182298c25b0581104629884109803064400682c097ff0c7c5fec31510b92fee09e825d07712fe61148bdc97ef0fb42364bf5885e11a25f9c38107be0e7a5e1c3ff17852fc618c83230fb92fbe0478b5a97db2f7c18986d697d7001c0aa4be9889a121a5f3c08f11352f961358ac697c70fbc5c24be1863a0c443c44bdf863a0c443584bdd892a124c231841e978b117c2494b9b863a0c7c18887f497230c7418f86bc96270c642354ae787be227255ec3491721233e01c8b9a812701d4049457185422b9a2b5c0151625157e10985708a470d142914549802a2f122a2c34b119d14d61078abc831f0afc15e800d04b2157c0c7453188620cc2291c0cd0675141e2418481019a141619c84490419140601d803d16490f560c5800d057906862898b21034107e61ff83d707aa2bbc56f83b6834300fc01c803d03f2105420985490a02103c5be8411083607dc21984630922068410e81cb0a6204ec29141f98a0e00e401e8545082e14142b581a1039614d401d803f007a103c5be8411083607dc2198463092207e4114852a8a0f2f742838417163e15225eec03d0072068e0a481a28a0f2c7c2834bd7820e071412145238452148a289cbd717ba10542878b1f0a252f760e484f897af144c58f850f082a2f5c27c4bdb88562d4a5ecc22909212f5e01c803d03412f56004800302a92716014809892af09b4599494b9296255c4e24bbf8d6e1f8c04785d08b0f0fec1fc880c8667021c19945838b02161c136858293f327e40b68bbe97a70f240b1457997a615e40a2858697a705040a1859497a3075421b4bcf869603e25e6c33501a52f2e1b7848695c703f45714bc985fe112a4a5c0e101b6252a5e3ca79054e2a2a458c2a711610ff622a83fd08cd2f1607080468127005406f8092896f024c25b84c0895300542544bc387160eca5e0c10906cd2efe0b48a0892270a644894bbd82ce244a5ddc45f08e92ee60b48a10885f10bc0f14ae78536247a48cc38b0769242e48c890a9383101c202838b0771254e01d8ae6928b0a7453544a981c212a2470c8e11382037c4a948e181c2036c4a248cf882e015c17148cd85e60c0a461c14509bd230646088cf117e037446648c19182230c06f88e09183038406d88c0976f05241d244a9808e12a40494bb5839a29825d3c213174d2ece20a84be976310542434baf83da2aca5d6c1cd046d26c618589b08027091c00949f993f205cc5114ba982ce05a448b49fb92122ea44fd4bab924e29140b68a66975305cc512491982ce2462593c219164d2e9e1a280cd01e52e961148ba3841e09024d2c345090d234e4d288d302e226625d0c15b1481)) (q (ReplayFast.packedGroup 6 0x444266839b05ee10be266887b0cfa1bb41f885068737212c40e883482231f54088831f17ed04463ea84cd04260444217839b06222194336814916660c040f3439b899a084c2178c470d7e23341c1839b18951afe62382f3060a022435f85750e52052433646bf8e861e6c63d8351017e0d2c62b8362885f185436e86e517221bdc1a886bf06c62cdc363889b020e02fc1a5842e82231f5426687f70222207e3ac8c250d05044626687d50fee0e0c08881490cda1c943114111899a1f544ab857502221cb23fbc6dd17220bc4181826d02221b1a3eac4cd0fee1f5240ec3ed08aa11a23fbcbf706321b2441c865907da141a088c0cd02211f5633186d30f4705242ba873a8f371d0c579874c8f2b09b413587d48f170fc45ab47518426002463f473786ba2f12395c055179d1ca60ea8af68e4b0754391c45d15f11c4e05f80f28dbf0c741b046bf8562308a330c383081918b60a285748c1f2cfc62244cd84261334049860f0c5a198429a86470d470fec2a946618f1a18d4329c3fb191d18b631686530cc20fbc2a9466196e2192a329c1cb0ca60fbc214465396e2182a316c6bf0c59183e32986a50a6a183a329c65307e2198435186068cc30fc434442b585660ad424c462d8c72198431646bf8292078421981d507420fbc38046a38c26180c5c2860e8d13072c598867b843a314456b46618c522f8c31a46538d321aa43528be30d39193e1c2845b083a2d8a088c34b04260442315c14903c1186e3688661029230ba305c71f0c96309435d460584d623322b0c26b0d59150e20c84868a8309b4562453b988a0834004800d05fe04e2213c26d11990f561368b8282f7072421340c7805a053a049c17b018e1b34063809302f61b2463083d5062e1aba063c17b018e14ec5f686b48a77031c0bd86d718c20bc4360830304ca1ad2063cc61012605ec5ef83d4812731840bd8093018e1bac36f86c10d9a0bcc643860d0a761a8a063cc87018e184c35481cb085213041aac3dd08362eec613830f07d1031e06383550d95031e22f80c70c161a84260841b083a1b8c0fcc38b03f1031e063869b0a6a1812063c2f3018e1a64301853b89822aa420d834f184d14d60e585348a73118c248453589821466118841b043a2b5a26bc1cd0c5113060e5842482f7024c0bd8213099905ee049821302f60d1406684c116de135c5dd44c1898231840bd832f07aa2f843c383170f3d0cbe1ee855282f7024c63084c102f62eec19785188a370d3c10e8bc48a330c3c28c8361069e14465e283b7843a2b62197cc610a3631841db80bf065e2bcc28843b78426322c1db81d303c60784044813d076a120464e451b97760c3c28d88cd0a6a09941b083510fe514d61878c6b103d146e3308141185d14663d087950f162b1c3d6432f85622a8c1978431069e102c20d8c268a23193c5ac87248a0b0874598417b87ba0ffc282817b0a221eec26e878a8a23108454c841d0ce105ee2a9817b05622df421481c90c6d05ee31587030f3605040e4817a8a0b154c6478638876f322c6228ac1000a003413b83b689bb107460344db8012003417f44c18126084c26084cd98e2033464344c18126084c2608b6f1776137426d8c6109822eec18782130a0a07540f0813d099a144464888cd1936097405f8c8b076d14460a08652899b197440c87a3107a072c158823116fa08744238bc507160d3c60a84cc8a0b1ccc394874518e60bcc10e8aa9069e2f1226ec67b16b21d4226dc345019a135e0598b1c89830f742608428899b07542ba823703c604f40838089076a120407944c3838e108a260c1c907ef0734319409398c2024c1fb84c10da61bb45c883d48983024c63083f70982130c18f83d489871a2c58986c889830fdc216c2f70d990fde04980cd042631c46308093042603341a283f70982130c21687b506220f52216cc610426024c06683f709820d1426183d5062219b4216874287ab03341a2821306c20d3c28283d50675130e33187ab085a1cea260c3f7012603341a282130cfa1f140e58c5b0ea510be04480f2885b07540e58c5887ef024c5cd83f68823099456343f7819a0d14109842f011232721f4c34f06c10d5635f82b1187d0c8e20d848e85ef09a436b4185824e126c266818485eb0e2c1db426988aa14420d9c3151039000603a8000812731840498c8903661b1c35e86d309ba1b920d9c09318c232240d98269153a1a3a134c26909ba2a743434269953a1a2212fc32b0a6a0cc20d9c09319122a74345409398c2024a082c34f0655031e179831d09b5024e0f880d9012604140d980c70ffe1d3443a85610ac619d4413831d04ca0c0c1838ac706ce0d8416382f505ee024408082af06b209a426b40c781b2097c5cd82f303e20c14466808d0122099413087210a861504326881315522a8c1aa80c7098209a624d813f0ae9097e179865710621f6c396831d03aa23345b5825d105e118c1c58361069e31bc3ce8575153204f462641b3863e06cc12f8a9d063e1c5c1328303085a11aa12fc1b305e60c7c0f888cd153a09bc13282610a36146438f8619060a2a8c554808d06aa031c2608a9b027e126a0d9c31f153a186c38883e90e56118c1fb8a9906c206cc381410598da32841908bff185a1f543fb86450a7214ec15881d508ae0bcc58a81e303c22aa421b80750122) (ReplayFast.packedGroup 6 0x1de03b809c831304e40c44839802200da40fc45708aa1c5240ec03d007624fa305c00d0016182a3fbc06906f917d620a83b28b5316a40ad85f48fd70e2c1ff83b4826704cc0ae47d586820d6c19c442b88d210ac1d0425b888a0cf412d82bc828f051c26f47d3882e0742032c06506f91e8e03f8bcc8f370514573456588861104066856504262c6a3c5c0cd042608223a5c0c115e51d060ec81e88d9f0a74540469183ae10da1c4c3450711199e20a866683f311840fc43fd86821b3a1dbc2290482073c638431b86361c341fe83b70d221d6422f8ad708ea106c1ee83a288d711545a943b786360edc38643fd864a1d2c3ac431b8e820c6c0f6846b0eb10c6e38f8b6d0eb21d0418d83fc8ea301740d7474b861e1c7c1fe87408e73023c5764735805609da392c08f06091a463a0846b88aa1a442354723843a08ca11ec06b04791b3e1ad83788d7f083c63e46918e720c543a0468b87760ed41c6827687a30f442254673842e046c01a4667871e05341da4665801e032c641466182fe067a32fc17d0795066632f8a4d12e20664506465f8cbe06540cd896c8cbf257c0cb8a028977002425d424d849a003a30fc61f0c29196e35581410c7519662668c3d1085184630888f3173e27da315c1d70275187e34b817f0ded1846308817302ce240230ec91d14b605b451b461b815603ba308ca21173e243a305c1df049d181e1a48be88c0b01ec03e844a8a87021c225442f885e28840b8890e8a7711cc535453182b621e2259c04f01e9126e08c804f157910be0b7817912010e8e0e68422873b0734355439385f60af2165c2cb06420c543f542cb90660c6c3ef418f8692063a02ac09300aa0c3c1654389819a0cf2165c34905d6063a02acbf700a9062e13682ca80ab01540c5843d01260d2410985430886074c22483890726024c109839518e231bc1a780bf188e133419643938da61bdc36e869307061c8a1c4c1d30892024c10983950712207c1c483a3188e133408a83930966072c1ce850687471e8c33143898dca1bdc36e8693099a0b461c18af68317062c168809308920e5430d83a3085e0bcc1c4442f8ce61ff40a4826b07de0e921d1c6db05e20e22168c2d10126074c2248395074610bc24d84b385e60e0c466826b0c821ca430c449b97c6180a217c62b05e60e0c30286b115ee1a1a1d1c3a317c6190a1d1c62b17c61aca1cac35b0ac90b460e982d107060e5432d85050cb22bdc30e439587060e5431586c90d160be457b43958e62309436542d18126084c1a48be90892033419e82d1159d0e4e5f1879287130c0c135860a8647050c3c542dd864a09fa165c26b0fb503a613680e8831f04541be405580aa063c0c582cb0cc6109c32b42cb831e01540c584cd05ba0e0c1658323084e10ba191c4cd10761ca439d42dd90a230e441842cb831e01540c586d3084e1b1a0c7c055031e062c42188570a82209a0c5c21301260d2420c8be881d309ac3e94055831e024c10983490316015422f8323099a03a408d8229047e0bac1be8051015a2f3a074c45f08a203a4341862304b30e0c5e840e9831e117c1918093029203a405f8331055a0b2c1818b3310a103a622f84630126084c104821d0916126a02ac18b071201540748663119a09ac32640e9899a063c049875102920b7405f832d06620d3c156825908f60bac1a48b7f01d20b7a12cc25908960dfc1d182cb84ba0b2a16ec09304262b4202ac213012611343a8818f0a760964225837f05ba14142598055072a00141c9450585e6310a1c9c0bf06620ab413d82ca85bb052416e83a08713062c0c78c47031e024c3a8844d04b2112c1bf874b0712187c32d87250cc90e2628382dd87ba0c945dd418b831e024c3a8821305ba0e2411482070316003417582ff05820144566847b156d0b7622f84630dee185416e86f487130e24049834907261b4c30a84cd0d562334182825d0112072c29880bf0a0a2c52298c213041231740794393831e024c3a88213089a14ec05f825908960e4c30986070966015430883df170614c458a43938426024c2268751031e0964566821d0726112a298c25d0a0b0ab41654393812611340c784b300aa2cc435482dd0d4d015604982130726320402a81190a622f3c01582ca899b0bcc620449b89360bac0838b7e893708cc24d44b3849e096c165449b8f9a0b743e54389831e1b5436582f1060609ac359432388be118c43a867510e60b761ef841d0735096622082ff049e0964165c34905d6014416e418f8126084c1a480cd06b6148c60f8ad1031d0ad60448b5a844b0d3c191413f88aa115c39e411180820b2a049c1110126089409f884504d22162112c13f0222024c11282b504d219a215ac13f01260444112831f153a1a440a08a9a844b1b3c39a8b590cbd04fe08884cd0126084c43b884d027e31c405f80cd10e22bcc430413f8126133437988770cfe21fc1c4887109361f242b7856d0eaa07542ba81e3028e04fc0468b31044a089c25980bf056a2c52259c21315a5126e28287c887131f242b7856d042603341a288610eaa0c44178889b0e520224048808d070e0e24079849b020e08cc1b18225044e0d5c259439d860a0c0c044839d18562f3a217c6c7184a1cb21cdcb570846065433042f787061ca2088c111099a0e6c21782f704d2199c612873e85ef))) (q (q (ReplayFast.packedGroup 6 0xd2c24182e28cef19dc4fb40df92aa037c06e899092ab0f4406d895492e727bc4ec80db135921be4378c0f10fd251e1a082fe915f22bc2c3c3f10b0d0bf601c803f128d0bee4f3897301ba2752007c44b05fa0bec00745c1839a17021aac42906aa109253ec9c5118e0ee2505c02502a901c608f807094030d6c115849492bb28044ae8197141529465428a51081229f24dfc14909bd025604a80ee80270b9c009492f83a2295a1ebc443088e0f5a155c2190bd60aac22e85ac855708642f085eb0baa0c4c17882ab060608642ea85e10b3608442db81d704ba09ac2fd838b169624ba155c2190bc217542f582f10b3608442db81d7090617f45b085fb0556097464b837f086d0aae14483e506260aaa4acc3fb08510f6e4d083da929b0fc44df493f87de1082264c93f12b2036c4a644bd871624ba071c0c101c501de26484bd00ed29e656188c691a7087c25c481d82120d8a09cc443087a112409c46f78102027a086c0fb02191bc610b8c6880ab0e5c02a46eb82da2cea064c34701911b6e1a38b928da300e440e466584261992362c20f18e11aee19a835c8d5300a456d4077820601da04ec1970139184e30988d3053e0a6448f4613951229e415289228a330fd456986f6846f042411b43f58d761b6c1fa86c50da2099454e830287eb1b4428c86f10d7609ac36d830308620fd41cf45999556024a28cc5190826113457c86a9155a14d430945198b322be435485190dd62c6e0848bac8db72c6c36d4aab882e2aaa58dc5190dd60c443684af995a61bdc22f86db0a321bac0f68b6f15f22c361ee8b09884208941b04b0583da1afa1dbc20f076d1d0622d874095fb11845ce8adf12312be628c86eb061e0c6455986f68a332bf456986f705ba1aa457c81cd0a312be657c83a30d512bf6569845f0ded2be61fd86ba95ef117c16e4ae7822a0d24192837c95cb0d2410b8b1895ab03041964ad388d61b6a568c34915a92b3e1798b43065a1c4e04487129583105c2964ab7889e2ec254ec2f10db52a6e047830681c7023c07149ff86fa01a405c402b805609ea327c3e70c9d27f61c0894093eb036c1b149bf828a0e864fe83a0935f0c442a0423d847a08fa4d0cb0d051d156e004800d1932156c13d49958336065c4ff4963804e2b9249cc463092524c61158492895705fc6424293961a0a4a064c4391269005e00b80dd095603220f2c21901e5068e0eb8149132605fc0d180df03c924be20a83b891fb0c542a048ef842e090245fc1ef08e602e21e8c3d111de22fc0b9816d11fa24bc095893091fb23bc45f816d11f924d620b84be826b04d40af4933879a0a52160c335058123fe1b5835c87a324cc0378938879f0f3c1e841398272064247ec15d126123c607f81bd095d23be034893891af086402780f891a729fc14e892687770eec49a48d18f56171404786aa919326bc1628938896b113c25a43d3965e0f4c00682968047008c04c48c780560262462c3150fdd20f619284748c3b187441e88c702de231241ec17102f2258a30ec973107a2322217c42f0c392176469885d11ae05b44d0485d932a05bc468416b91fa05ac42e88ef11fa05ac42e88f082d723f40ba817702d623fa477c16f11dd252e3f78bbf11350a36002828c9277252c49d49998692121a4cac17102f226624b8c417155924de0bf8a9691c30f741508bc690bb05c40bc817713e920de4708936906b04f42ba410d81ba04322adc4130ab51bbe006800b03bd1b5e20983b287e70fcc4b846c984322172102c2050895179e2f386d28d870fb41f186ee8ac3158436145e784da1b1a215c5e7089a10ac36b86c8885726542158301089e113441a8861028a113c22683a510c120d62f3831f1069179e2f38115137e265441b8a4d88ae1cba41bc5e7022a26fc41b8321011e172a41bc44d149a1b222f3c8370bce1134526c6dd06421ac236bcb910dad28de37981430c2927de37381430c1925a60168b088bcf0c3c04489f70172179c59589688cef05140a086768bcf20dc18089bf0bce051459a4a27828a0e924fec43303c120de4ca842b93fa113c41b844d085620ea501c44f089a101a4fec44f106e051436449f793ee27f2096c44f003e0554096815108fe11ec02e8067036927f62268b9a93ef0c3c23e87f690bb073c6344859811e1b1a41ac44f089a20d442f88590602253c42e49bf889a26fa2f3c44f0bce1b624e3c08f0ba926fe36e844d1076023c2f5445788ae11a24dec5f9011e212a2f3c08f0bcd2656227844d07f20fc4430499383ae2d2235fc229041e08f435f4989843e2a5c118817d1831261e10f82308a7714ec53f48f991f20a7c50d4983800a2bf24b8c1450855242e20a83b48e83056c3a048fd92e2242c47e497192e205b40b48a0e92e327f40b98a2683b70034002821303b525b607d8b0492af0d041a480d292a3120424281b4928309b41cf43bb92a2255c4a0407d88260eea03cc07900fa0ce24b4c47f08fa03ca4a8c0e112810dd61ba806d06ed253e1f68b829287250c06f80db12a1250e4a180e1137d24de4a78936927724ec4c380dd1325257e4c080dd1319253e4c780dd130525064a780db1281255e06f89bc927b265449e80dd131121e61fc8878927f038406f89c6921f05040a186f291e7007c62f487987e20f9c43e483d82da25a204ec0110089) (ReplayFast.packedGroup 6 0xc542a281f50b721ce434c41f58a2207d42a282cb0a820d4c29e4541818a151416581f50a220c542a085470b961ce435845479136151c04787e48a8f16442a386868a831ad439c85ce8a230c542a286b7177e2bb218ac2cb018a151418a8511089a25c431489bf0d3114462a285110a7b2b6410f87148a2307d416580c5089a25c418a83538a220d3c1f88ad9043a2b5c20d84c308461914117831106c50c5622689710f1a14d432341f58596030c0628343064a2ab2062c71b03ea031416580c3062a0d3c29e81ed15662dbc18783dd06a61f4417885410b8e0c1404786ac8a832acc1878345042e044c121806116ce03e229ec8010fde0c441b0435387aa0bdc4024315818a0b2c613841b03da10dc5b741f5818a2bdc16540c58596030c0fa835b062a0b2c1a980c303ea0d6c1a7853d061e2eec1ee8ae904da25045c18431018914f6574854106c21fb20fac2cb01860b440fa83158f0e0c543f041f58596309c20d81f5061e2eec21bc3dd08410e663ca8b83100907d6061854505960d4c1cc87d1178a0874136830305de10d40fa80bf067e0ab416343998a822ba21a9c2cb01861e34168833990020c560e6835485a30c9422b42cb8a8a030c2d7835305960b4418a834f06b60ce440343158db61c840ec87e906860c5449a864d17361fd4178845d073214f44094315868610ec21c8337091e0c5440942d18f2610dc40382d1069e0ce65cd836085a31c841a181d911a602fc19c87f505de0b4440944378fd20d0c2e485d5086e2ab42e6830f1701173604786bc8b931e4c390821f0b921934409853f82fe14fa2e4c35b12e210e449844378f261c840ec88d3017e1f541778813070610da18ac41b0b910b2e2d782cb0b5e0fb418a45c9855a304222bc34115590d4e2d783530b5e115c2e487db100e26bc3fa45c997362fda22bc5af08ae030c1a087db155a0c3c2a087f488af0fb422b871111fa1c522d7c0e90fc5146e20b8c0c87430d6c36d42f790120d8213fc381186509be10e8aea8187030c137844d08be0e8413f87df0ec61f8c35781ed05ba1f745b787e105f20d441ee8ad50b9225c431f85070fcd09fe1d0826f018616bc2e6827f0ff21acc4df864284ff117c16e827f061e174417b81ed0a350bde17981ed16de0f7422f827f061e0b7410b834b02261da40eb86190ed60bdc29e87f306a22b3a17bc7ed05ee20123b5c64105a2192a30cc6190a0e1c7a3b4c68703b21da22e8c2f30fde20041a88ad5060a2cdc1b185d1011202fc0838ab48ed3180c29e85188a37117c16e8b6f07ba0bcc28d87cf0b3d146e0ec851b0afe14f42e945cd8ed2189434a876b03da30d45b745af874209bc22680c3042a25c42d7880b0b9a11344b88417042a2a9417987cf0b22172c2cf87290706174a405c7f90d6e17440eb80c103ea07b44c847cf8a362b5438c83510e2916be22689710b5e1a545a881d50df10e861d0871b8fc6253435743a184de030c1d0880b07e211343e789710f1a191c38d821f1661202e1f88768874309bc06185451016203440786290d3205241d0480f8d12230c301480d8f1a191c35b84c303ae106c56b821d1359202e22689711016173635987390b99146e060851b15a9202e22689710f9e1f941798ad510130d3c5af8c268fcb11344b887d7929a16423e7cbbf0d6e2d6c38d4547843e306a28dc51b097115163b4894d0d2914fe0ec81f28a7b0e0c1cd813b086e106c5b4426f84de0e1e3f183538fd20b2e1f986ae84df09bc16587f884df161c061835301d20c544098b571706097413786bd070e0c040f1438785e60e1c182440d882e015c0db431581d20fd45fb83150d610fd61fa854708d10fd65fa830117ed03a62c3880d01d211b21a9c3530ed10b2e3ff83ed027f04fc1658466870f04f435e8149138e19342a2806f13ed0d4e3b68a9d17ed09be0ec87208303106c60840e9918a2032061c0c30fb21f5c1f88b57028a1ab2061c0c303021f7c07487fd03070fc45c1418181861f3c0c087e50562304420d886f184d060606187cf0fce30ec17980c586060c3c5dd83dd074a05141fa40c38f9e203c3f1880b0ff20ac4179853f0a7a2a8c55480c1018603141a78b7d0ba2309c404841b081a2af42058183030220041c382c706a609bc24c480f8ed61da43b187e587e20f523e7c7e50fb61f3c3eb83ed15b611543e847e5901e1f7c3f387e305622df43f284631822106c247886f869e2a4c3ee480f901e2c74597826d10de1ffc4a787fc90df203c58e8b2f04da2ccc633886e966709b45c1894117b6204a597c80b101a1fe415882f315462aa405f80c1069e174455e8801063e2d141b382c90112041c02080ee957b10345c7817f0232018c55e8646963b1dac3b4876d07da0f52407cb1d04da2fcc407894f10212c763fc880b10122be61588b7c95d325343564adb88ce0c543e84ad388920e220c5c7e9031620322b4c2130ad12ab61ad8374938f271c3f44aab86b60dda54ec765062a1d8a206c4631272123c10e841b03e610cc20649b5842e2ba2229c16913690f8e1f1845308d12a1620e851893ef086402b8917882e06e21ccc3990605244e4888913122d279e20e84208967045c25946cf92521b3c54549d9888e110c2248b9907b126b6405813b0c8d264610e823c810f021c64e43b5871e04ac1da4955979e)) (q (ReplayFast.packedGroup 6 0x2d4442747f598c2015443e47f3876209d23f8c8dd0b59114e22986de8fdf1b1c0a086568f13101c45742bb866a0aea3b2c8e10de51b5e36b8a448e8323ec30a453798ee14da38ac715121e19fa38ac145146d199610b8641889e241229bc4130a6e325433243e387160ffc2308adf18c50e8e38a86410fe20e8c1f1821d0e821d921d1c3a30f1208a41f1c6410fe20d4c1f1845f0fe919860e386608d630f9c21043a38fe619043f8841d07ce0e8a320c6410fde2534358494183921982320c9410c821c545ac86b09283250c1ff894092871c541c5890b027a15d4358494188aa1fd2330c1410cc11f5e0e687d691f323e450e47d7839218d218fc31f0fad1fb63f6881a927f16e435281410c6924ee1ff890a924b2f4c49645c9805a009c2e448e990e6056c3a648e791ce0a6c15388e891ef1024212411982320a3a46ec08f0e75236e1e3829491b30804596480189b604ba229c45311ba23640b388010616236a46cc8f70616236246ec9f902e605b44d84453924a0c2c4d9845311b9172e0e685ca925b08ac56b48e793d60a8447349118c8e249414c891092572e5c15e492782b6162238dc0030e350a8e5cb82ba80cb01a403242938546184c2388292924b2004504490d88be1e32484c41f184d037e06f89c301be25244c247cf8f9e24ec14c8836829b10541c7814d0771241e226897090232044431884f082220ba482c34b160104d60af84db0269240e3af86610f9908d60e2823491fb17fc047885084df02fc13748fb8cc6023c2c648e187be1bd2346c21702261a322e7c2ed04ea0c9c2e748c996062bbc17045cf83162e6c53f41b38366173a154c05d05511f8e62487e28e5708a436447138a7a1aa2346c0970e5514f60068bea87e72bb43898aea87db0fb41f9401781f6005a236c46d057911a610b8ad10a7a19ca1f9c3f30d1a11a2462c1cf036121be10b89a48bcb08642f2481f823e02e240cc41f091d20561788690901f27e440088f68c0b181453e480d880a242a405c43f06a5202624281b8900b206c02186628fef02bc3fb480193f22ef448247e5839a1f923fcc77f0ee20c443ba47e5839218ea0f4c16703d117761f887808bb71f942ed82f90bb91fb660b882a8fcf300c42647e585e60bc42f1445b88b61d0c22c875688b7116c22e88628fc72ff442447e190ca21ec18888508fbf21dc2fd81090f911f7604f80b88faf17e42f083110bd51d2e0ec8b6088630fbc21842679076210c3a5884a8317099c0c547d190c2213444d88768f9f250c4af83d08f2b087c313478d84560d4a3b1ca49125605b45344711849e2f221b5c8130fb60ac43ff42cf97960dac167833685c70c4c2f042a980d20b8a133c267109a0994135882c84cf099c135881a85471d8c38882a90546247a3b4c83711820a744a183d10ed203744c0476b919226aa3b4c98d053a263a3b1c71115020a94494471b801609ea388ca7f124e0a9c54746ef920a0a6448146df93f62ea447d816d14191b5e483829f14811b3e4848a3f053a290a362cbcb0d6f0bac20c45718ae21b3a357c925121a10244964647861e0a9414f8a5d02e6285231fca8d150e1024529462f94da251448d40c58682031230cc3ff16e502960528b46886309ac1cf84310605089649f82250dbd17961a28ab688db002c068445596aa0fe45a984550e5e207c190846c8bbf113c20a82191331174e1a08aaa84b701740dc41c1868a033412d4185963e304458b81c10309174610f8ad88b9f205440c45cd86b62e1a2e5c1c90c5d17260c881b68b8f056c35345b9828a050c30041f5869607d2259c215096515a61a2856884e30e3413842fd80760bf20ffc1ff0271156e1ff8afc8a0f00142ad431f8a0e0c7c60e40e9888203a2043c481089618140434319985a0c7c18c872e817b048405e43d78892110c5cc83d6887b10f44ec45af984230122c8c2f3155106d602f81b48597083c23182290d8a09a41658c6e8ae323842b889228aff113c2098aa48a8f035c1ad89308a8b182c13b454185aa09d229ec0a7015a08fa28dc219156d09c613886d68247073c09182150481092e1c58b9d0496318a288c349159106ce18f81b28a0f17942ef4153801a001c0a944458362282c0da440d85b6258c16f43f589020df21edc2f10e490e861a3837c81eb086402b834b01e90e6608381e48727046c477438782362b921a9c41f09210ce63b68793043e1c8218ac97514e20b1453542f78432103211ecaff0361046637789a081d3111422483da806b2e3c08c80630069030e061823d160a03a41c342cb9542034c0ee8acc84d30d6c5fc423d8e3608f43c686990c5a1c0211ec269047a0b2c3eb8b1b129a1ad2165c269047a1442134c0e9089a030c11e859906720fc4134894d17be1ad2134c2f7073108f60748325065e2eea0d1c57516b604f404489f718522c9a074c0e9034609a44a686bc83eb2b0402a41a38fea0fb41fa86b0818b0d6c3ea83930675030e38d80c3059603140fa83a1047a0d0c28d854506a62dbc1ee853d062a150428385cb0fe6068c358450785e2226c3b4808f0a0e174a2a0c57f0c062f9c32043158686146c18a453d818603140fa83a1047a14464a5880086a70b2c0f681f4847b0b2c06281f5042e15140f6823d043a2b2c05f8aeb09721a1a18ac645100a05fc0a18c8c83eb) (q (ReplayFast.packedGroup 6 0xb443f543878462137c0e2813d0cbe06c21b9c8e709450d6e1a580f3179e2cac5f840e9887603a2085c0ff02150cee1c5893a810f120c04340a581520292191c1ed064a0e1a17ac3ff05e90b461ff83e304e209e409b41cb8f26072c32642078426081a15bc5310ea508160f68b6e829307b430c40cf859e1ba4134846305a205243738519040a1b041f880ce840b081415b86e70a32065c5c286b4856f09a420b82cf0dd2115415b86ec859f0f9c16742d188aa1bb2167c9e70a310af60e88a6284d308142108519085a1bb4306841b083a1ba40fc83230dcd08161fd86b482930e2c1ff8415076a092c1d940cf87aa065a053c149039606940f380e115e10266550820480f31d9c1fd84550efe154c3ad87730ece07b40cb80790c322f943bd40798dfa07b43be803582b6058c017401d803a0b441ad826908ae118c01a83411262033c04f807906e60b3a03cc11f07f9007613485cd06b6115c2318035068201e405382bd095e00742918930803b026446389c5003a02b422082f4814f0d041ad807904d224e422b8463006a029c1fe82bd06760cdc594843b126201bc03180cd03fa27140d786c4857b09a422b80a707fa118c15e843b08920bac49542bd84d20d6c231803512620bac1ca82bc895f01ac03783fc88830f24308426984d20d6c4844269823e0ff41348035095e11043ea8b2b059d12be08f83fd068209a401a835b092601a411580cf013e304a256c6230f2a18ea24ac069016d0b3e0348c1284d312b408f83fd0ba60d6c1a084af04d2110421c87d5059e107c24a81fd112112be256826906b60d042208337057b136415e44ad806a09a42b2841f140112a644788b9053a22d2134c35b103103563ec87610c7a250435640c5883e125201ac121006a09a41ad83410db60354062403587fa174c10b835b006a01bc05689b4894727cc4f7829d11d512865ad8752893f0f8c3f5422787fe089a236c347158110de22f893081ab11b406a43ed900a010c42c425784ae04dc14b420b8fe21a4a0eec485040e082c0ee895684af0a5c148825707710e361c683b8866b166c2fd862d0b5904262bc8677021224fa106cad304190bde2278bb285d3056c01740f787160ecc577855a80af0d2c10c805701ee0bda173c6c30ec90b163f187e0856f1fac1ff827107c509e620a81bf97861fac2ad802d0989065e3998279108a065c32e8415037e2124366864f0aea211c09e87ea84f32534366424583da00ba0dfc84b16aa1cca0cbc73316b21b320a9c1430c11043608683ed0fae054c0e881ef080e296a0a9c3f9021b07443f281510e2a07bc50240fb8f8a21ec33e877f0cc21bb2078c4550fc90376203888f114e05cc456409d83ae2e3203bc2030321012616284a8808f01d406d84b701e100de03b810c805f28c40378069005e10dc217402f80d2240403189650022054c0248b75006e012451682e7013a28d40378a21037e01a4480802f00c6259401c806d13c6127c02384af01f62732024c0491466027451a8153145601bc510806312ca0a3c47f8b03048a0ca451782e5058a0adc26784ad0392134204ec06d13c60404031896500d22404174806f144206fc0a98a2b005e233c251809d16ea18441478b03145e132c0c98136813b20e4480404982a628ac0378a21037e01a4480802f00c62594008803900da278c1528037093e012451a82e9020212ba024c06f00d2018c4b2806d13c6054c515890100220a9401b86110942129c5108047139a037404e8045143e064c55f40478942129c24f8153145601bc51081bf00d22404017806312ca004401c806d13c609e447884af145203f44db807f008e0b1451783350f462b8406c809d0406287a023c049008e065c06c8b39143d09e617382e5145a28bc55d833505d60d720a9caef145a0b9c0378a21037e01a4480802f00c6259401c806d13c6152425884a70c2200b400886eb076209e40a9819300920b0c3f9454980da278c07d80fd139a2cac4db427984f200ac161854913350ed61da815c88b711342cc4409826e12ec17f40f781ee05f4604432b88e6298a0a6cc99029909260a881d1141d089e23084748033107400c4129889e25c200cc4550f9a1d6410f87848003000436486f4800320442fe87830002024c20487cb0dea068c3ab40018dea1a043c58873043a218c17c83490bfa1e0c109875708b6000410480bf003217f43c188810fea2a8c41740198a36220412c887c80031a0420487cb0eae089c10e845b0f1621cc43182f90bfa03642b981f70886124c1a781d517a2078c195824903c20cb4094801900011e2e10e85fd0f061e2c22483948d03102456c87ca8bfb1a042fe821908121f2c3ab86f5109e120426f813d1311213e20487cb0dea1a042fe8757043e0864348c233020e0fca2fec5fd0d221bd2405c21d092612441a7841b06ca08bc21246818d022d3437a439981120e62204c6f508121b262fe875703aa22ba204c4090d922372204c40904521e0a204c6f5081217f4348c75703b222ba204c6f511ba1a440898409043a23bc0e284df085204f41ee880b121510263ab88dd0d22105410a81130cca20bc0ec84df03c604f40448aeb079602fc0be80ef036201040e282c9084a1024440469190fa220442786f511c2116c1c1869091c30bc443148dd8d021bd45ac8756915f) (ReplayFast.packedGroup 6 0x6b20abc03902ad0c8601c8498863300e457142bd8072125a02dc03900b50a8e239862e844b089409f8af701ce1a8c3dc422595ee0c94113829502c60c64190822505460af409f8c310ce22d6437142bd95ee08941518325044e04fc3a4828906ba0af2112c45f107a0f74192822708f204fc19887070e920734144822506bb0c4c3984331827e0c94113816306621eec0ad828914860c4c3d043318bbe0c941138163027e0b74195c28902b6073451143218e7a214c327885486330c94113829515ee07442ef831910661b5439e8bef0bc50c660378163027e0c6418982dd0e620a245d04319864a058c09f82dd0512290c09f815b0d1e1cc42d3808f096d0b7637187490bde2fbc420422586562992073c39701ce253409f8be30a310396072845f027e1b2c350822505ba033a072c13f07de0e5c072814504d60e9209fc2b707f204fa17ec365020e10940e28ba4856f0adc3ff417b87ce05ea17cc64f0a310ade35980c30e2e0adc3fd83ff01ee2d6420a8642856f193c3fe42a383920734318428b8426181a143c06914e9045e28c814510fd03160628489022d031623180c4822f09fc0e78215022e0904090897e84ff118c22f800103de00d2134c5ad16b21632133c74316b219b2104c74d16b219d20dacaf3017e08240cec62716b21bfa076c45f08c6000432c81b50b5a09fc2fd80ed027a06720dac45f06be06d41338770836b2f9c39c8774822f0a1c24081c704d2045c23181cf048206d405780b300da05945d5428788aa10e40e384d7003a117c17b85ce84d3007411fc45f1735081e21680ce838f1154231845f0002071c35841f78c9e1a4a0e3c001083a06863ac851916b21a0a0cec5750416079a08bc117003a118c0b1823f08be044c01784550002056c15b87430416226c39d414388aa000208bc23f0242118c0b1802f08be114408b8b53000223a415b83510285045e231845f02c600bc0e3823f020e045c228819d0342056c349862302821a4c0f381130415071e11f810708c6058c08b845108be06740d083eb005e056c228831908cd068622f84630002071c0d08c0b04d1071e605874e8343118c22f800116262d6433c419d82c606740e38000833b00bc0a1815b0e7e2d74397414385d21d0a08bc1a10286045c0838463033a071e42d832106c5067620a845f08c606720a1c1170342302c067845f08c610fc20a84051216050c09e85750e9d068622f84630002045c20a819d880a050e0178463087e0ecc1ae829114ee0efc537411788be118c43c840106ba29da076c45f01d7118c21f880c81cf1b2c072c94d107d01de00e887680af137c21081750849010e0e98206807f022402b403d8d8e166c021861480770a1c14583a28073115401c81170a16145c01d8b5909fd00e601d803909f200e403b803b09e6140a01cc0eb007204f40a08143007e144c28787eb03ee2df428c4039838e00e401e819c80ef00ec03b811709c20edc273403b81ca01dc01d803901da13c428680e70aa103b601d803f162a0cc417c854e81cb03b403b8117003a138c28580e5019d03b608b803b007203b40d080e70a65068607680e5034203b400e8bef032d068600e851d01da045c072851681db01dc07580ed09ca113427681a10a5a0d0c27584ef082213a2076c07701da140427140ed81da007428080ce81db039408b85010a1503ae2ab80770a5213da03bc0770a3e01dc28a807716b2142403b803f007a15dc58b856f02522c842a64077822e11d403b8093007600f40758077031a1b4403189d281d703ac35d843681d701dc01d803f007a03ac0c689d081d701dc151844d01d603b427d42a3807e00e401e818d12d501de01f8039007a013c2918077054625ac17e80d700120642151c5250a46013c22685270da2117c4838bc511b20a8a293c0770a463002292c52306b901de22d804f007200fc292803d12d6061c17e80770a461cda292c2bf0a470864226852289f70684243447589f611d2290c01d057d13ee10c852e88eb045c23a850b076e13e223ac3250a5e084c27d85010a4a148429383130a62118411384750a560f741358bb689f7140427d453184261484293803b007207dc14a828912f603ac4ee43b7807200f427a4117822e2bdc1db452f8342181a1dbc3b70a6213da294c51509e700ec01c80e6876f14541db851f16b21cac2844117807600fc08b84f30a52158c58a85568a5307b4297850d0d7e1404294452f807600fc58a8a950a9d13ce08b855d0ab20be401d803f0661045e27984770a2a045c1dbc5010a5d045e29884f7019a045c1db45318a2a00ec01c80e70aad11de5d7830f08be07b4586847689e700ec01c8567019e14c427980e7032d14c622682170a4706844d244d7868624d2268cbd70851128625080ce82d323e436b816702d22452267caf50371132e3f284cb0462196a265c7e50462240c31d44c584ea09ec0138916896305140a0865482a712c40a986d88963051425842d585aa0bb21e0ca8915220f0452244b786262b72152c6cf0dde0a9414f8a3a88d7137428c432188d60fe45268321074512c60a08668895f07342df44a38392135a22bcbb9123511060b388f4887716942d084110b4510b626f807887fb2bac06d8aec87e3202c118420d819a08321f1ca5d12250ed618b8b08872b023c0a281e685a3))))) (q (q (q (ReplayFast.packedGroup 6 0x64c08641a582e6229a0a4c1a5029105be0cf817102de221a0edc44502a105260008a030292113c0e5c53d051d0696016819f089e11fc23d81510a7a297c13e82d7099d067e0378a03089e11342c388ba829312a40a488b11115052614d82a11111032e2d787e681870c240f5404388aa1c52000c043019600040cf845f01861e3c41e81cd07ba035400040c380862bdc00040438002030c22f804302922f0c2ad81f907fe0f4c1254149819605243c781cd0196200c1aa8000829300040658baf061e067c40181ed040a05241ee8215076d067e00080c300860b420a4c0010186032c0a486b90e3a2d643244035877a00d209cc28b0125035633d8230819b07341f840cb877a032c06a80cd0c9e1e42066c00108be0ef406640d58002117c38080cd839a08c410e8352819700045d783250196010c000821717d204741de816303da00bc5a0815b038a0d5438c40cb80020ef40b180cb0d0e056c12240cb80022c141de800102c607b40e382e90b3e1ce437c4043819614640658483090200040618ab70086106c20e81f90d71010e06580430d32130430140cb8086032c061848309022adc3808b590c51032e0008535090612040618ab700860004251864b082618f4232823106aa08743228bc5003a0d3c1d18afb056d010e0658043019a1c7c5ac864a819b1464021c04303e2120400080c305ee104c06a80cd0c06072409c801d029204fc57c86b8827300041aa80ce819b000406180cd12821ac40a48648819b030c000841b083a07e432489410d71032e20a80c28087120c240800101862adc58286f90d2a2d64312400188aa1af4061823f0baa04e43c9804304321054000876d06720e1a000c1390f26010c06587db102603341b58b7d00020e2c163855304ba0f742fa40cd847e17540218345019a067c403872117362d6c1cc8366833f08fc2ea85df008704e40e5864d028208fc2ea81390f26137c598819f0eda08740be804303c1032e11f85d502721e4c12f876d018604a432681cb16622bc410e8107019602240a081e68197084c1a580f901e62e9c02080cb09ea06940be813d03b614da12fc23f0baa030c094827e82731c8435e81390baa2fbc3f44139818604e43b68269012604a412f826902721db4133809284bf04e43b687ff06d6097c17987e88273085c35e827f1026030c2278129082a015c26f841d027a000409c84bd08c60e2c4d28ac30e2109fe5a6864c84d3204c134876d06921af406182f712821932134c229072601bc030846884cf099c06683450965099e35e85d5047f08fc04787e8847f1af45ad872084132ebc0fbc30f1611071e10283dd08be2ebc1878b09032d06764a68518822f033c1e580788193141419640c5816a0a1a04ec15b0b2d006600c80c5013a03240e3409d88aa0274061845f08c6000408b819d031607dc1f0839e83ef2b1c43040c588aa027400c801d08be1964231800108a210e40fb86930de614643558a8505ce130c30a8209068e105c29680c48413179c5c141f788aa000408b81f717a21d520fbc455000207dc0ea8b6083ef0f7c4f3831a813b006422f846300020274104823f03ee00642bf845f08c6000432786230bbe08443f88aed0dfd08fe22f831b0d06032413f4209813a006422f819d04120c6c28c868303aa177c5a885fe8413117c00c84630002193c00e874d15f21cb204ec45f08c6000404e82f90d25027600c801d08be118c0008b5906361d3420e8af90e5a15fc04e870f09860f94390409d88be199410785ad013a1bfa0cec45f033a06d622a86d30e762d64331419d88aa00640ce801d08c6117c0008843036a0cc440d8af910a106d622f827f0e75067622f84550da61cec316884c8033115400c417b823a2e9208bc381070a21fa076c351166e27d456e40c58e961a5a00cc01908be118c16780008033117c11f8117086e00643a98b590cfa03b4062807881db117c42f875316b219f420a82f1087e137c5fd8302803310dc22f8463000208fc00c826705e21c9413480ed033a0fac1c281a081db117c133844303e21594109820906a203b40f787e503a206d42458a5881db07c422f8267088608a40da4019886e117c2318001047e00641f381bd13ce23f200cc117003210dc22f8463000208fc1e185e508be20c422f886518d6104409f4019886e045c22f8463000208fc076826705e21c9413480930cca132c256801902f503b621b8117047e117c21c812907b609fc26b80c501d90f6e3a183db0b5910de22f8463000221441e1c41d0d61045e4a6811708be1d545ac867f018b09fc11480c4822f117c23180010eaa11443c0815b07ce0f0c08b84de836706cc3f642a3854615c2216c05d00ce25421fcc3ab0359025604a8b2d0a850fbe61b84c4824708a409143eb88b220521dfc31d10850ece1da83b30f610ede2688366876b050c5d78477064a216a1d9c6a307450d8e1d987a706c61e1a1d9c3b308aa1eaa1d9c3b30f4a1a743168704876711843c383fb0766065c1da879e87670ffc230883c86bb0d7c1ae8bbb0d3a1e1c4a687a507fe1e9c1b1c4dd0f510d7618781970f0e117c1fd8b08837b078c21a83048217171c34240ff8b4a16145ac859280b703fc0de810b093a016a198c34705ed06b62278604827306b409c81ff039e04745d141ad882a085446240398072) (ReplayFast.packedGroup 6 0x134c04f80b9157209a2012c023003a117c012840905e5008e0118325177604d45ea8103184e007401684d308be011c56f809f01d200a405c40e982aa04bc0748402826b040c0168c2706d2105411d832515ae2ebc1154103864a040c113841e8207008c5ea853d003a117c0818ab905ad040e011832515662eec5ea809f0206011c5d788be82070c9401680a186da0dc41ba402d805a0c9401181cb0133089c14a402d864a011c0328023005a0c945dd83b102aa007422f82dc80f716c455485b480cb184c000404780460c945598bbb175e007422f835f15be02bc00f806907420df41bd83f50692017416e8155044e0eac1d882950002019c21681ad014206440f883530132123429080df00ca01c403d804707821704533407b8066275c5418a7b13da26ec08181c305ca055a023c29900360c044ed804713e101c65228a3d05322902032c99d0ed616840ad85d680470c94011806100de01ac033818f06fa0fd424281b700be0a5457782a280bf00041d08613158629e43ee404d85d232642e4402380460c2c1928065064a2eec01181af08be0134000813300be089c038821100f62b5c07481ff026204fc1c883ef063501ee1e38275035e04cc18d800080e30134192805f044e008c0d781330002117c08c819113060c6a02fc32517762ebc011830b0806105411d890c809b008c1758070804704d4196806309020d1c24281b10692017415b805f009a008c5dd8ab3175e0a4c45f40239566017422f802300f60912149cab308be1bdc122c001048a0a4a15bc22704ea018c151c0011776117c30983c7078a0f3456b80e903fe04fa09ac32d068e12041b782b70002017400e845f052a04d4151802704ea0cc434542b7865a0dbc1a3805d067609d415b432d864a0cb2198c4730c210ade00082a3052a117c12d8331056e11cc1e686108663107c1e383d302d50cb602f806306f90c6e15286df101e2444323829908810c2e2408808853f0e8413a40378ec60a7c47688df11ca232c1858036861b136414742f98d3e0be44a687ae85f31ecc17c830987f6000217cc2f90842106c20e81f9076500fe26f8aed027a00fa17cc4550f69025600e80348027004c04a42f38026317a174c0130a890b8e00984d68133004c04c429380260a4a16ec013100104660098118826b004c09a42d780261c4a168c01310dd0b3e009840c8263004c09842cb8026266215bc01307ad021e0098086850f004c165427f8026144213ec013154909ae0098934801f004c007426980261aa2133c0130b31097e0098ac084b7004c4d0425980260f3a127c0130c15092e00988f28313004c0c4424580262c2a11fc0130c1d08ee009852c844b004c11d420580262e220fac013173106ae00981aa83b7004c12741c7802612fa097c013025d05e60098aae829b004c55841498026121a09fc013089504ae03188c881cf0d0c01a40dd802625c201ac035025603740a487b681bb00d4095836300020d7c18e80e705da0d841af8035027e03741a7845f08b624c2073c013000200d4095813f0e0e1eb407387bb0512117c14a81351741039e073813f006a04ac38380dd0d422d64318812904f1039e01a812b01ce1ee201ac179027e071c01a814c833f0c34536414d829a0004208873c806b076c0cf813f03da00d430c83b4833f05340008265058604fc13a81ed033d076e0a681a5882200020cfc179029a0b0c1768a6a833725640004179827e0c8c06e414d827e037419180dd029a199409f80dd042e039c3708747022607b415a835a82c318bc000414d800204fc5d7830f102e10c441182ed0e4e0fec3298651082a05340df8161104a0ba40ad8473148d05be1f280008293089409fc455027e052441388430822215a0a4c65910ae1d3400981490ef203744b886750dca11740b787bd0cca21c412c887482df24dc43a4149802603740fa8c6110e1037609f84550292215c2f880dd10861964189872481bb115406e82250dc9052611280dc825b09ac00040dd829205bc06e812d01ce219a096c0cf0aea2d6409e866f067621ac327886881bb052409680dd02561a841ae808f11361eb20b7c12d01ba1c1c58d87448293037409684550f7a21b409f83bf178104b606e85bb02571a8c09f40e5802611b206ec0dd08aa1b943a685f117de210a06ecbaf064a000411681ed01ba0394370861908d61b8a06ec1ed0d7e039c0e380dd0c3217b439c877681bb0b74009845f026a07b435f81c705d2169c39c86fa8027004c0cf847f08f604ac12d80dc825704b400940dd8026017400980dd015202d4095800108aa11f423f844d01f205240b7823f113e224c45280e105c610aa0b7c19f112a225c0cd83d08293000422686630e822264189866c82570374057801281bb113c22687888027004c227844d048a0374442816f080e223a06ec44f089a05e40b684071151004e0cf844f089a004c200887902ca223c45681a5033e113c23f847b0256076a009c013029203741e688ba8027037444680dd116e052406e8013079222ea009c245077a037410288bd002622ca102c20502e6228a122c0dd033e22aa11fc44f089a010a0a4c19f02920374455414982f20522102c02d0969052644680dd840a052406e819f02f205dc450420581ba067c443814902ea220a06ec149033e113c22680dc83d7)) (q (ReplayFast.packedGroup 6 0x82e22a820a8557115425042a588aa0fb207dc45501f50a8e22a8740853f115419a429988aa1fc214bc4550fdd0a4e22a861e8517115447d427b88aa179a134c4550bb9099622a87f884c31154468425788aa1332128c4550739092e22a883a848b11543a1423f88aa1dd2119c45510bd08b622a86dc844711543af41ff88aa1f120fdc455103507ce22a872c83d7115432b41db88aa1b1a0e5c4551041070e22a879c8357115441541a988aa152a0d0c4550bb1067622a85f8833311542c6418f88aa1aaa0c5c4550d2d05e622a869282d31154369415f88aa1c3a0abc4550e75053622a86628273115433e413588aa18ea097c4550ea5049e22a876e823f1154313411d88aa1bfa087c4550ee1043622a8622820711542e240ff88aa16da074c4550cd9038e22a861481bf11542cd40d388aa17aa065c4550b59032622a85e0817311542aa405588aa0154630803680af115428c80570bfe1d645f7885080af115400c80b910f61464064878500ae106c247834f058a0d82064c0c90173032c2ef80b8819711540d040c988aa006443d80c90f9a08a46378491069e106c17e40c988aa21ec00c80cc817311540ce8036815f07240e686368153073430b40a585a200d2050c2ad013b0cdc01a4099939e27540b688e280ef09940004011864601dc06e801100f711540c5401180ee037413a832302360d241af8193042e03641168587080e27bc08781c7098e129c03d867312f2011400880a5124101ee02e81ab0352248450c817314c101de1a482f680bf0c4c00040478902202c1c3403790c200dc41681a5109900de01b80dd00bd00de02380370bf601dc3c080e50219011e03d80cb008e17ec379884d011b023c0de407b806e1bcc3e4807b011a024c0d18754811b1bcc2fd884d011e1f4203dc035006e1bcc3c0807b0bf61f7c071884c80f71e04379803f00bd00de02f803700e304740e78ba4806f1e0401b887700e217ec03bc6f30e72213201bc7810de60d7c00c8057083600dc2474047811a1e0403d87c90132088c03b801d10c21bcc06c884d01962bb40448c4f008d02661a2807b0f921bcc046878103ae08c426f8233020e07cc1f98195043219fa046c01d01261d54379804f056a15a203dc05f022601c41a2884d10c2032c56e808911ad01c6091835f00ee126a035cba70069017e379867f16b21d52023c6f315da024404682f1068a1f240eb856d03d619fc1558b2703ca20b405f83610d2207841818b2506ae08840938261064100de06583e88057302c3ef83668053105c1a381c6804b0b540a44023804e0ba2009c24f04f5002619280251776002401180690026117c127800b013e02e4463828b075a1502012c0a10047047c009800b001a00a45598baf0012027c00e8ae701a6117c0ed81d31776008c1d088c716f222fc033815d00020a7c11380df01fe10ec012857d06561622012cc65039230c42cb4013805200240158ae700260e8413b802100bd004e009802b00462ebc559800117762f4c0e88029004a02bc0b4402b80da00245dd845f0056027c5ca80810e3600b61d4813e8057002403480b905d61cd2009cc27005200240128bbb07ba2acc5d78023003a117c1af80010056058c016804706922b9c3fb806300de100c1d483ad0272004c2a3818d013e00dc0cc8a9905f20c4c1b14037901e114c01b83b3083a19aa023c02315660094004802915ae309c000802b02c600b45dd8baf08be011c0358402808f2acc01280090052309c000802b02c600b41a3836904ee0084023406b87520eb40d6814913fe086c0fd8b95027d011e014805e805b02bc1b6806b02d100ae004822704ea0024113871b00020d1c0158ab30fee309c04f8023175e089c56b8029004a27fc083836d11f21c8c49f402995de0026004802517760004014802d15ae01bc5e988db063500b601680291776008c0238071091a0f1c1bb84030902095a038c02308be309c14a825b0232089c0fd86b702f1011e000802900de0094004801d08be0c6c0ae84db03e900b6036802980122b9c032828f00160c3404f881e801300945dd8ab30046007422f835f0012017405480af11b60a5456b822704b623640ff8069031e0e8406f8579132e019c2bc8099140e256c4e489df132a00544b64009956602bc0348025008e2acc5dd8023175e002449f837d07420d241bd834f005a0074014805d07ba00d4054807b017e1a24064400987420df41a4837b069e00b400e80290012008c02e8ab3006a089c0af8001015201c403d80bf01922eec1ee8baf02821a2408540298012008c00e80350bb603a42bc822702be000401480710282027421d40e9804a011a04cc95d0b0500b601183f506fa0d2402e8ab3004a255c054802d00f60e342bc8047808e000203dc7cf000100b600e837d06f60bfc1d08ab312ae0d3c1a48485004601741fa8025000202a43e7802d0af2011e50e8a170532286a016c01d0bb600040118025006a117c11383b9088e0e3c11f815f00e201ec014843b03b2056c63285968053162c5548580804b2eec559802308be12ec09b81510762009404c8065015e092c4a3837c804b00940118bbb02a200045d781d107620ebc113813709760074034829707c600a40a6860701a6094456f8769054a0724493857a805301a401181370976007422f848506ea) (ReplayFast.packedGroup 6 0xda08dc39701090146027800f00ae014420a8037020a022e158808a820b03a416b408b83020412028c21100ae052404582b1001e0844082841b00a1041600c848f04ae0412045c08b03e5045e073826a82232c0c16d812b05d903fe53a82a1123503ae20b80e705bd022e1a3808a81d307ec04781a0819b002c57640bb88c6050a05cc2ff01c500c60b48c890061029e0d3818e8117008c0e0808b03b6063c15f8257069e02ea045c1c10032008c240808b006e033402b81c304c20ac45be8143071606b413d81ef134d022e0ea80230116029c5a881a0814f022c13681c118ce015a045c1d50382008c242848101920d8c05c81fb014e15d40f182a3027a052c045805713120e0c1588b4f030a05f41318111036d03362ba813d00462d6c2408057019a07ec1588b7d0286035e1978918819b023c0d0807718cd02f60ce834f010f0c7c1b0404781fe023c0874023869200640118363019a065a011c1dd008e02f4011404786921204043834b090a076c09381c303560064023834b03b612040438127052e137a02cc07700b102f61a78019092608741a481dd0902021c24280bd01ae0d440ff8079070e033a06bc481010e1214116823f070e0be205ec0bd06a207fc08b82070272065411840bd85f22cc407440bb9552015a02ac04f00a9021e02782130596024a027c00f009e02164a6803680b30a1c46640518562102c553843302fa078409e823c809f105402781c703ba006402c8c6e809f07bc0428213082a013c0dc808500a20164094827b00ae07140378087043a03ac249408796ca0ada042c051001e015c094827b027a07bc2ba81f302be0ac40e68a7100de295203fc04105910166109841505962c3a028c21303ba2ada021c0370086050c3cd8010808700dc0a1887900862272025c019092100f602f8adc8023004415c4029858a078a011c59100ad002e0058af70096008c02c802905aa0ae2011c023061e002c57b8051054601fc0b4803d045901fe5ac820a80a32bdc025800b0572023c12582150612048421481c50482082c10e81d508ba07a42ba404b80162bdc06f8023061e012c0d08029054601445a680fe80c30af4252405195ee083c2bf829e80970324069803d85e200c603b83028047002c57b803101be082c028804b01fe230c01b803d068e073c41a801909022704011830a8097048c025405180162bdc018804b05ee0a7a025c03100162bdc06f820b16b20a8a01ec0ff169a0a8a018c00b0242022401880bb017a01741dd807f1622083c4ab8b18806301440058af70062101401e804b00b212f420a8187193208540c8823c80b3002c57b83090109012e09082eb074100f6018805101120ec41d7803d068e00a415484bb013e2e2a01ec13d00162bdc105804b00c2023c15c81db007a016403b897700de25ba030c00b041615d40b4404b8016072402582a28063002c57b820b00c200c4025c575057100c6030804b00162bdc10580510612048415184bb026e0724043803100b22c1c4bc8b5912fa0c040b44087868e15fc20983a1044a083c03180d105f501860058af700a20c2409e8061010b323c151406180ae002c01482f70572242c0e0808f071607ec57c814280a3002c57b803700a2010c0a282b880a3002c57b8037080e082c02581510c5a0ae2025c309024202244f080db01c2272c4b0805d05cd002e044800b02360d24339806306f1002e00480890ce6014403086f10096017408d8349042e03cc008827f012a00645d2848d01ae0ba408c83330312002c042808705760b94186414182d205040a6430d8832015c1d3863f0d5e0a7452842e796562e2a172c16f0b0e0e2c0a142e391820a8441b42bf8572038c598821d17b90ae606081a485070254067834f05c90306007818b01be0a0c13580e702d200640608b37069e124c0bc821d09710a0e14180df019e2c6c0c74283801e062c06f809500520304186818e80030a0c0004285850a0002140c28100010a7614e800085430a84000429b85360002153c2a700010a261448000854b0c5c0004287863a000213ec329069909ee19482be81af0ca406b4035867a00d211dc33f0069083615c803483bb0d1401a41c1868200d20c3c123050d03de004845a807311cc07b403183260a9200ec0310071003e108800f04fa033c00e82e3031e061c0d3cb1b01bd061e108800f04fa00740b4855f011208b46448adc803b00d4108800f04fa033c1168c8918d5003e00781dd006e076c13d82c6801f0b9c23181db003a033c02b8211055a0ac401a8c8900e2063c5e080df03820e241a2820d089208ec0d38187001e025c2b442e780ae07740a182e713cd00760ee803703b6015c00e82e707aa05a200ec1db00ae007401a82b103ba00dc0c0805703b6007401a8b87045a0d3c57d41dd8626050c0ee841b08c62f64128c2510335077620a81db00ae084418d80cf003a05240918035031e2a9c56c817d043a077218dc3130286118c18d82fd98de0d3c17e431b84a210920d2c1db045a06940b443138786015a186c8d302f10bfe02b82ff083610740a18463092205e410e853e85ff072421242e599120d82155c2ab056a033a16ecb1b04c10b5e5ad81f285ab023c0fd42d186e60002162c1d703aa047213ec41704f90ade11881c2856b11544de403788aa00da01ec4550079))) (q (q (ReplayFast.packedGroup 6 0x59c017405380ba05cc48d40299422019c48d817708ae29d40178403079a00a40b040519566002a026c003009e0be2004c00900150116001804f06c5000e00581ed0005008e264893c8007002c0018b6f07ba002c22f82088007002c0048003004601342fb402380160024001804516e201342f9861902c6008a026c00b00121afc03c80450e72065a001c113000500de5b7800a8007085c12181cf042e090c033800b009a085c121806f000609d401b84610d7e04640b04037809a09d401b400380a2002c0268af7000609dc049800b08be093a028c00b0c32085c121806f006d000e0018097013e02da026c00b042e090c320806715ee01bc133868d08be04640098160808f017430d404580162ebc00481ed16de0f74067845f03ed010e63a82ec807b00f401f8a80807b00f4020c2a70536248a01fca8b053a24a201ec91f02e205dc51e8adf142d00de14a8160806303fc536402b8c32002a014c00b02ba186414640238b5200ba008c0cf129a17ca007c28914d9002e014800b02d2038c0078011003202e40c58bd900aa106c11680df0046033c64480ed01ce08142098057006e2c8c1cd40298016003c008826b06960302005c02b001600c402380288017002c018803d032e06745f7812e807b003c02b80190452027417e400b801e002c01580310046043c01e823e8057075c01581e30062003c00582b4805700c401f834f001e0044015811706be095c56a8086805700c4015403f801e00c400c803f0057075c0f8802b02822d440388198807f124c10e83cb02fa014c0084031801e00443328084801f09440088057001e0e0c01b8413070a050c219803103c204f406b400f801e00fc064804100860b740cb4043807e025412b824b0e52055a020c00f019200c400881e715da043c0a08b1b01ca065a01fc03f086a0bc40f1800f011e034a01fc00f007e023c0698729053100fe5ad803d048900c6007818f02060d8c018843316a100c61b182f9031e0bc4394815e801f00c40f8800e806300c400880410086011401f8134808b01045a68030808700c4020805700861744330810c808700440948037129a00c2020c031044604740208b59023d01060d18010806300c40c58031001f01540074031831e05e410f84b9017e2a5c0be8031002203d45bd8107046900c60c78179043e2cc4071402b89be011c0f3402380220d1c10281870826010a008c1a5001e2bb4008800f008200c41a78365020e00ac064802301b62bac10e804b083610940e28241042a06d2018c045008200ac0648011001e00c40eb80190926055c10e845d09722bb406d80c306c90116020802b01920044007801906c20d9c1a78493043a0ff2015c011001e0d7c0188041008a075c00c831105e226bc3928037017a123c249841b043a015c015813b033101160fd81b301d22b72020c0450046044c00780110082085c0188019036a0c44178830518d60d8404481dd069e03cc1378492808b00440078041006200640b48b9101c605e463581d90506124c02b821d0275010602b80110062008c02081db02d231e40528415006e2c8c1ea4041802200c41af894d006e146c0ee835115f606cc63540318022003c125822d0396011402b402b882a008c007821503e2108421283dd038a199c0c88b770361008e008835f0056076c05381690062008c02c807705de0a0c05082c68057015c015803700f6060a015c00f00220d7c02b802b008a2e6c0eb81e301120d8c1b38bc1020e0324011804d029a086420a81e501f20e1c05f8041045e2c9447b82c8809b137c0c98140808b0164143807706ce0d841838a9b058e0b34562830302020d3c04882ad055e0d6417784d50476129c05f8993008900ae02781c2802300ac03f801100a201fc015800f00ae01340a18233070a065c1f58010809b00ac045807f08c606ac20a8215032e003c0f882ed00ee0c9c5cd804d14fd022e015807f010a004203fc02b00fe015c05d80370196022c04a40cb96e2076a05dc00f0bbe02ec0ed80e915d902ee2ef8095001e015c05d814305720e2c20a8b770772097463340bb95f2025203fc04f03fd00ae00781f1005603ec00780570176032c0f58aed01120254158825705162a8c08a80bf00fe03ba065c0bb012a015c007817f164a18ac10e809d154e103c0d481c30566088427a8af1028e254a05dc18f012a015c0ed82b1001e07c414980e3081e2cc410e809c8057015c007802b019e250409c409d8836107405d8490805700ac0e4809500ae01440ed82b1001e05fc0f884ab154e050c20d8539031a09ec527823914950146066800e8057002c0078aed01c5004600880ce801f003c028802a80e32d640654051833607140bd80f08057003c08f818b16b20472007c00f0056088c027c1cd033500ae007818b0056002c014402b80ae003c093802b042a013c087803704d20f52027c23f00f22adc63c81dc8057062c087804704ca06f2007c071009e003c02b8051012a0414155802b055a046c02782dd058e01dc064402b809e0254155800f0032048416e8261053202f42ba813d00560274091823a8057003c0ea804f01920bbc5b580d3063e050c4d78ac50056097425e4123842212041f88493038a080c0d84121801e046e08d889b16b6091208dcb5b02ad0146028804f001e09f4108811b156e) (ReplayFast.packedGroup 6 0x1fc036830b12ce27941d5806901c206b401b400587ba2a62001c1cd00c1000600a830f0002000c00283090aa60024048800700e6230c1ca842700f2028406d808a800f31ac0074005861e013c0488061025a2332001c0090002011400282ed061200540418003002a0c3c14a8006800b104c01e8004800f00fc46640058002002458780cc80072d7c05e4001808a001c07382c3002a0204041805100120064000825d000601f4209827101ca2cf4088814900560b4403780cb06a607f403183090c3a217404c8075002d000e000812d000a001c0738015061e002400185ab00f60c24074800b04be261c2d9400b8af2034a001c08d01fa033a000c0050002002c001800b0002001400380e7002a02040418051061e002400c841704be0444015804300c6083405f834f0582008c00840038612054400a8081001227bc0018a188017000400380e7002a020c187800908260444015806f001a0c245da4001800e039c00a8083061e0064000825f008e002c139841304e203940b1804d02d5002e4b4828d000e039c000825f008e0054041815d02d5000600380150032002c20980010195002e00c8119000a0054040808300a20c3c38d828d0026064401a8027004a0ab4038804b01a2032c20d802307b2002c1bf840a804b00640098027051a1c6c0ef89690232001400380e7006200940a480eb017600e2018c019090602dc167806f035d0016018804504ba00c400a808100a201ac00380dd000900c600c8015010201440358119000e039c0418009005602fc0318031179e1aec24182e0800b006408c8047002a0c3c01c80050a0e013617982ef060500e600a8083006a031c0b5403582c6032421e8a9f04b1001e003804500120bb400a8083005609741878ac500990036562800e80172b142f44007802a02040288019052a0464577828f04b601ac006800703a600d401c834f00ee038c005814e80ef002400a830f008a022403b812d15360d84067407796a2033c5e08060806b0054040805100320a5408c806b051e0954581830f001208ec01a834f090200040228089013e01dc042812d103a20a204fc01515de0204028830912e502260048015061e00461b08010804b0024169802480732f7400c8201017d000601c8000810702d4000408181660002032c0af000101460568000806700cc000403d81be09c4072403791aa268c0b6899e806301b403180ee805b0a24521402b80020194019803c80470b8c011400180a203ec0158037080600b4053800100622e5404f8081027e0eac308402b806e000404f80fb006200ac000808101061c6c5ea813102c201bc30840318002058c0528b9503e900b6028800100de027c5ca8295010200c40b080a70059000605580890162014406b83090002031403780fe81af015400082ed00de099c03480dd02a2035c30840ff923a10bc52d817315be284a055c0b10156022406d8019019503ee034800081570bb4000408980a202c4044802b01f602ac000806f05da104c0b18051085e184405383f8811302c4028830f011203fc0de804480932fbc58d804881ff014418780cf008a03fc096830681ff165407ecb1b00c1022604480fb800201b424a40b18162014207cc29104a6010a05cc3dd16be02e2020c05f054a065a01fc041007d03de0488085825a01dc042400380060422005c279001503d600183f68153000c05440d581aa002a079c003021503c600185ca81db089c00540e9800612ba072c49f0015038e17a800a807300e400540df837e002a06dc0f70015035e00580031249034e0018248819b242400540cb80061e32064c003125a002a061c0030b71030629d800a817f000c49840bd83f2002a05dc0030fa502e6613800a816f000c10d40b1864a002a057c4710015029e237800a814b118400540a380061672050c0030b79027600187c08137000c3e3409780061c3204ac0030e05024e00184fc8123000c1b1408b80061e5a043c0030d350216001879880ff000c2c7407b800616fa039c0030f7d01c6001822a80cf000c353406180061a9202ec0030f85015e00185c280ab0ffc00540538006185a024c0030e15011e00181d0806711cc005402f80061802014c0030c6900860018632803f000c31c401d80061c2200dc0030eb900565dd800a801f000c17c4001801e006c015829514da00040b083b101fd00060288021003600ac14a8a6d005e00cc05180ab00ba02c403389b9135225d44f48a5700e6005407e81bb003e007414080010631007e02880a3137202c44f480ab135201744ba800f003e00840178125029e064c0ac809a803b0c84142801c803700840178033001e01444b4853d02a229ac147819314da058412380a301560174058801f137226a44ba89e902aa01cc00d856b024a0182010cadf001f003c52b806708ae00bc00580210c32058a007c00b000600a40108619142205d40b3804714ea00bc0578933001d011e00580210c3228440e2816702e600bc48d81650ea100a600580210c320ecc0b780030aa60be2010c003142200a4010891b02e624ba010c00b0006014419280a30156017405889b9135227a40398109008e008413a815300921aec581819f14e50126535897514e20c5402484b10ac100864aa8bcf00421c6c1468483049a262a014ca110052295c02981af0266)) (q (ReplayFast.packedGroup 4 0x1c17680f704ea0302003c00900e60244001800701b6037400d8b4d0051001e024807a800b0014005804f0786026a002c005000e146c0278005000e04a4006809501220d240ee8059003900360008033025202441de815b02c6177c28d82ed03ba2914143808b15f20172003c00700020f7402780030022279c02b40078006001c0278091001a02340484007809e028a002c003000a001c029864f003d003602f800e800f001c006857b0c9e162a006c045000600240068013046e1882009c00300232fbc022400d811e03d444d80f0800f000c006800596b200040e483dd000a001c04b400d80020f74006805301520352006c15b0012011c000832f0122008404983bd02c60024000803301b20a1c5128a4505da0a541338a4300e200ec0368a3900b62792005c94d000700041978002800f10742114003800600bc048800700c2000402a8047006607240048163019e03cc1438a24800f0c24048812d0006030c1d240038122000c030800107ba04b45c18518800700040198009019e024420a80ed050e019c0b180f3148a01bc5128003090a03e4016800e800700040a48033077a001c07981630122000c1f381c5113a27f409e808703720b6452240078002019401981c5077a024420a800902c62adc06780f3050e291417680dd05b2) (q (ReplayFast.packedGroup 1 0xc000805507ba001400585530139002e1f480b90001001e02083b2800700041ee8553000e00041ee8091025a289c0014007812200240398001050e) (ReplayFast.packedGroup 0 0x90006000402a8005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18051 : (runProg 6 (evenMask 217) (s18051,get4 s18051 0) p18051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h58 h61 h64 h72 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u12 := (R u76 Z546 76)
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
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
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
  have good : Claims4 f s18051 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5687 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1485,(R Z7507 u40 40),Z1485,Z1485⟩,(R (R Z2714 u84 84) u120 120),(R Z5195 u90 90)⟩,⟨⟨(R u65 Z427 65),(R Z5864 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1766,(R Z7810 u40 40),Z1766,Z1766⟩,(R u126 Z3207 126),Z5305⟩,⟨⟨(R u7 Z714 7),(R Z6808 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2151,Z4211,(R (R Z5431 u91 91) u100 100)⟩,⟨⟨Z1038,Z7060,Z1038,Z1038⟩,(R u57 Z2509 57),Z4926,Z5575⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5723 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1555,(R Z7578 u28 28),Z1555,Z1555⟩,(R (R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64) u184 184),(R Z5215 u91 91)⟩,⟨⟨(R u76 Z580 76),Z6358,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1828,Z3352,(R Z5344 u90 90)⟩,⟨⟨(R u76 Z803 76),Z6861,(R u76 Z803 76),(R u76 Z803 76)⟩,Z2256,(R Z4375 u100 100),(R (R Z5452 u91 91) u100 100)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z7105,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4955 u91 91),(R Z5609 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5763 u106 106),Z247,Z247⟩,⟨(R Z1656 u128 128),(R Z7613 u40 40),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 Z2956 121),(R (R Z5249 u100 100) u107 107)⟩,⟨⟨Z609,Z6715,Z609,Z609⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3445,(R Z5366 u90 90)⟩,⟨⟨(R u20 Z875 20),(R Z6922 u28 28),(R u20 Z875 20),(R u20 Z875 20)⟩,(R u126 Z2377 126),(R Z4505 u100 100),(R (R (R Z5477 u91 91) u107 107) u117 117)⟩,⟨⟨(R u7 Z1145 7),Z7300,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2632,Z4986,Z5633⟩⟩,⟨⟨⟨(R u72 (R u71 Z363 71) 72),(R Z5805 u107 107),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1717,Z7710,Z1717,Z1717⟩,(R u121 Z3046 121),(R (R Z5273 u106 106) u117 117)⟩,⟨⟨Z663,Z6764,Z663,Z663⟩,Z1975,Z4055,(R Z5391 u90 90)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6957,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4641,(R Z5521 u100 100)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7409,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2669,(R Z5019 u106 106),(R (R Z5665 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5693 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1496 u125 125),Z7515,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2735,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨Z440,Z5998,Z440,Z440⟩,⟨Z1773,(R Z7823 u40 40),Z1773,Z1773⟩,(R u127 Z3254 127),(R (R Z5316 u90 90) u91 91)⟩,⟨⟨Z774,Z6814,Z774,Z774⟩,Z2196,Z4247,(R Z5436 u91 91)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z7066,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u57 Z2525 57),Z4932,(R (R Z5589 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u127 Z1583 127),(R Z7588 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64) u184 184),(R Z5235 u100 100)⟩,⟨⟨(R u76 Z586 76),Z6442,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1838,Z3375,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨(R u1 Z821 1),(R Z6876 u40 40),(R u1 Z821 1),(R u1 Z821 1)⟩,Z2295,Z4391,(R Z5457 u91 91)⟩,⟨⟨Z1118,(R (R Z7132 u28 28) u40 40),Z1118,Z1118⟩,Z2589,(R Z4959 u91 91),(R (R Z5613 u106 106) u117 117)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5770 u106 106) u117 117),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u1 Z1678 1),Z7629,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2963 121),(R Z5253 u100 100)⟩,⟨⟨Z621,Z6729,Z621,Z621⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3471,(R (R (R Z5373 u90 90) u106 106) u107 107)⟩,⟨⟨Z882,(R Z6927 u40 40),Z882,Z882⟩,(R u126 Z2390 126),(R Z4539 u117 117),(R Z5483 u91 91)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),Z7312,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2646,(R (R Z4992 u100 100) u106 106),Z5641⟩⟩,⟨⟨⟨(R u72 (R u71 Z367 71) 72),Z5818,(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1725,Z7729,Z1725,Z1725⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5279 u107 107)⟩,⟨⟨Z680,Z6786,Z680,Z680⟩,(R u7 Z1997 7),(R Z4075 u100 100),(R Z5398 u90 90)⟩,⟨⟨(R u20 Z973 20),Z6969,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2482,Z4675,(R Z5526 u100 100)⟩,⟨⟨(R (R Z1363 u28 28) u155 155),(R (R Z7448 u28 28) u40 40),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2674,(R (R Z5025 u107 107) u117 117),(R (R Z5670 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5700 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1535 126),(R (R Z7526 u28 28) u40 40),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5203 u90 90)⟩,⟨⟨Z460,Z6038,Z460,Z460⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z7845 u40 40),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z5321 u90 90) u91 91)⟩,⟨⟨(R u76 (R u72 Z795 72) 76),Z6831,(R u76 (R u72 Z795 72) 76),(R u76 (R u72 Z795 72) 76)⟩,Z2243,(R Z4295 u90 90),(R (R Z5443 u91 91) u100 100)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z7077 u40 40),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R u121 Z2547 121),(R (R Z4940 u90 90) u100 100),(R (R Z5594 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5748 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7592 u28 28) u40 40),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2945 57),Z5239⟩,⟨⟨(R u76 Z590 76),Z6602,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1879,Z3384,(R (R (R Z5354 u90 90) u100 100) u107 107)⟩,⟨⟨(R u65 Z847 65),Z6888,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4427,(R (R Z5465 u91 91) u106 106)⟩,⟨⟨Z1124,Z7202,Z1124,Z1124⟩,Z2602,Z4968,(R Z5620 u107 107)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z5784 u106 106) u117 117),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u65 Z1695 65),Z7665,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3018,Z5260⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6735,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,Z1960,Z3642,(R (R (R Z5378 u90 90) u106 106) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6938,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2402,(R Z4559 u106 106),(R (R Z5490 u91 91) u117 117)⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z7337,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2657,(R Z4996 u100 100),(R (R Z5654 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u72 Z386 72),Z5826,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1744,(R (R Z7754 u28 28) u40 40),Z1744,Z1744⟩,Z3106,Z5287⟩,⟨⟨Z700,Z6795,Z700,Z700⟩,(R u57 Z2086 57),Z4091,(R (R Z5404 u90 90) u117 117)⟩,⟨⟨(R u20 Z980 20),Z6988,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2495,(R Z4695 u117 117),(R Z5549 u106 106)⟩,⟨⟨Z1447,(R Z7469 u40 40),Z1447,Z1447⟩,(R u56 (R u20 Z2679 20) 56),Z5034,(R (R Z5675 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5710 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u126 Z1546 126),Z7544,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z5210 u91 91) u100 100)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6154,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1820,Z3319,(R (R Z5340 u90 90) u100 100)⟩,⟨⟨(R u72 Z799 72),Z6837,(R u72 Z799 72),(R u72 Z799 72)⟩,Z2248,(R (R Z4321 u91 91) u100 100),(R (R Z5447 u91 91) u100 100)⟩,⟨⟨Z1082,Z7096,Z1082,Z1082⟩,Z2563,(R (R Z4948 u90 90) u117 117),Z5602⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1637,Z7601,Z1637,Z1637⟩,(R u121 Z2949 121),(R Z5243 u117 117)⟩,⟨⟨(R u76 Z594 76),Z6646,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1902,Z3417,(R (R Z5358 u90 90) u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z6896 u40 40),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2344 u125 125),(R Z4485 u100 100),(R (R (R Z5469 u91 91) u106 106) u117 117)⟩,⟨⟨Z1128,(R (R Z7252 u28 28) u40 40),Z1128,Z1128⟩,Z2611,(R Z4979 u100 100),Z5626⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5796 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u65 Z1703 65),(R Z7694 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3032 57),(R (R Z5268 u106 106) u107 107)⟩,⟨⟨Z652,Z6750,Z652,Z652⟩,Z1965,Z3823,(R (R Z5384 u90 90) u107 107)⟩,⟨⟨(R u20 Z919 20),Z6944,(R u20 Z919 20),(R u20 Z919 20)⟩,(R Z2427 u63 63),(R Z4595 u107 107),(R (R Z5504 u91 91) u117 117)⟩,⟨⟨(R u57 Z1248 57),Z7375,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2663,Z5010,(R (R Z5659 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5845,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1761 u100 100),(R Z7798 u40 40),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z3120 u128 128),Z5293⟩,⟨⟨Z704,(R Z6801 u40 40),Z704,Z704⟩,(R u57 Z2095 57),(R Z4191 u90 90),(R (R Z5419 u91 91) u100 100)⟩,⟨⟨(R u20 Z989 20),Z7014,(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2504 u128 128),(R Z4921 u90 90),Z5564⟩,⟨⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7494,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u56 (R u20 Z2684 20) 56),Z5040,(R Z5681 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5688 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1487,Z7508,Z1487,Z1487⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5196 u90 90) u100 100)⟩,⟨⟨(R u65 Z428 65),Z5974,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1767,(R Z7811 u40 40),Z1767,Z1767⟩,(R u126 Z3208 126),(R Z5308 u117 117)⟩,⟨⟨(R u7 Z716 7),Z6810,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4215 u106 106),(R Z5432 u91 91)⟩,⟨⟨Z1041,Z7061,Z1041,Z1041⟩,(R u57 Z2512 57),(R Z4927 u106 106),Z5579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1556,Z7581,Z1556,Z1556⟩,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R Z5220 u91 91)⟩,⟨⟨(R u76 Z581 76),(R Z6382 u40 40),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1832,Z3353,(R Z5345 u90 90)⟩,⟨⟨(R u72 Z804 72),(R Z6864 u40 40),(R u72 Z804 72),(R u72 Z804 72)⟩,Z2259,Z4379,(R (R Z5454 u91 91) u106 106)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z7124,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4956 u91 91) u106 106),(R Z5610 u106 106)⟩⟩,⟨⟨⟨Z267,(R Z5766 u106 106),Z267,Z267⟩,⟨(R Z1658 u128 128),Z7614,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2957 121),(R Z5250 u100 100)⟩,⟨⟨Z615,Z6716,Z615,Z615⟩,Z1924,Z3446,(R Z5367 u90 90)⟩,⟨⟨(R u20 Z877 20),Z6924,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u126 Z2382 126),(R Z4507 u100 100),(R (R Z5479 u91 91) u107 107)⟩,⟨⟨(R u7 Z1148 7),(R Z7302 u40 40),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2635 u179 179),(R Z4987 u117 117),(R Z5634 u117 117)⟩⟩,⟨⟨⟨(R u72 (R u71 Z364 71) 72),(R Z5809 u107 107),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1718,Z7714,Z1718,Z1718⟩,(R u127 (R u121 Z3055 121) 127),(R Z5275 u106 106)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6777,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1976,(R Z4059 u90 90),(R Z5392 u90 90)⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z6960,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4643,(R (R Z5522 u100 100) u106 106)⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7413 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u56 Z2671 56),(R Z5021 u107 107),(R (R Z5666 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5694 u100 100) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1497 u125 125),(R Z7517 u40 40),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5200 u90 90)⟩,⟨⟨Z446,Z6002,Z446,Z446⟩,⟨Z1782,(R Z7825 u40 40),Z1782,Z1782⟩,(R u127 Z3256 127),(R (R (R Z5317 u90 90) u91 91) u106 106)⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z6816,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,Z2198,(R Z4263 u90 90),(R Z5437 u91 91)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z7072 u28 28),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R u121 Z2535 121),(R Z4933 u117 117),(R Z5590 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5736,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z7589 u28 28),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,(R u57 Z2939 57),Z5236⟩,⟨⟨(R u76 Z587 76),(R Z6514 u40 40),(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R Z1839 u40 40) u164 164),Z3376,(R Z5350 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6880,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4399,(R Z5459 u91 91)⟩,⟨⟨Z1119,(R Z7147 u40 40),Z1119,Z1119⟩,Z2590,(R Z4960 u91 91),(R Z5615 u106 106)⟩⟩,⟨⟨⟨(R u72 Z284 72),(R Z5772 u106 106),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u65 Z1689 65),Z7637,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z5254 u100 100) u117 117)⟩,⟨⟨Z631,Z6730,Z631,Z631⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3472,(R (R Z5374 u90 90) u106 106)⟩,⟨⟨Z884,Z6928,Z884,Z884⟩,(R u126 Z2394 126),Z4545,(R (R Z5484 u91 91) u117 117)⟩,⟨⟨(R u56 Z1197 56),Z7318,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2647,(R (R Z4993 u100 100) u107 107),Z5645⟩⟩,⟨⟨⟨(R u72 (R u71 Z368 71) 72),(R Z5819 u117 117),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1726,(R (R Z7743 u28 28) u40 40),Z1726,Z1726⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5281 u107 107) u117 117)⟩,⟨⟨Z686,Z6791,Z686,Z686⟩,(R u72 Z2071 72),Z4079,(R (R Z5399 u90 90) u117 117)⟩,⟨⟨(R u20 Z974 20),Z6976,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2485,(R Z4679 u117 117),(R (R Z5528 u100 100) u117 117)⟩,⟨⟨(R (R Z1364 u28 28) u155 155),Z7461,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u20 Z2675 20),(R Z5027 u107 107),(R (R Z5672 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5703 u100 100) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u126 Z1536 126),(R Z7529 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2815 126),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R Z462 u12 12),Z6046,(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5325 u90 90) u91 91)⟩,⟨⟨(R u76 Z796 76),Z6832,(R u76 Z796 76),(R u76 Z796 76)⟩,Z2244,(R (R Z4299 u90 90) u117 117),(R (R (R Z5444 u91 91) u100 100) u106 106)⟩,⟨⟨Z1076,Z7078,Z1076,Z1076⟩,(R u121 Z2548 121),(R (R Z4943 u90 90) u107 107),(R Z5596 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5753 u106 106) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7593 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2946 57),Z5240⟩,⟨⟨(R u76 Z591 76),(R Z6610 u40 40),(R u76 Z591 76),(R u76 Z591 76)⟩,Z1885,Z3385,(R (R Z5355 u90 90) u100 100)⟩,⟨⟨(R u65 Z849 65),Z6890,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2334,(R Z4431 u106 106),(R (R Z5466 u91 91) u106 106)⟩,⟨⟨Z1125,Z7204,Z1125,Z1125⟩,Z2607,Z4973,(R (R Z5621 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z5791 u107 107),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u65 Z1698 65),Z7671,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3020 57),Z5261⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z6737,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,Z1961,Z3670,(R (R Z5380 u90 90) u106 106)⟩,⟨⟨(R Z913 u84 84),Z6939,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2403,(R Z4571 u106 106),(R Z5492 u91 91)⟩,⟨⟨Z1235,(R Z7338 u40 40),Z1235,Z1235⟩,Z2658,(R (R Z4998 u100 100) u117 117),(R Z5655 u100 100)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5830,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1757,(R (R Z7760 u28 28) u40 40),Z1757,Z1757⟩,Z3117,(R Z5288 u117 117)⟩,⟨⟨Z701,(R Z6796 u28 28),Z701,Z701⟩,(R u57 Z2089 57),Z4095,(R Z5406 u90 90)⟩,⟨⟨(R u20 Z982 20),Z6990,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2498,Z4701,(R Z5552 u107 107)⟩,⟨⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7472,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u20 Z2681 20),Z5036,(R (R (R Z5676 u100 100) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5715 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1547 u90 90),(R Z7547 u40 40),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2825,(R Z5211 u91 91)⟩,⟨⟨(R Z514 u12 12),(R Z6254 u28 28),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1821,Z3321,(R Z5341 u90 90)⟩,⟨⟨Z800,(R (R Z6843 u28 28) u40 40),Z800,Z800⟩,Z2250,(R (R Z4323 u91 91) u100 100),(R (R Z5448 u91 91) u100 100)⟩,⟨⟨Z1088,(R Z7097 u28 28),Z1088,Z1088⟩,Z2570,(R Z4950 u90 90),Z5603⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5759 u106 106) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1643,Z7605,Z1643,Z1643⟩,(R u121 Z2952 121),Z5245⟩,⟨⟨(R u76 Z595 76),(R Z6682 u40 40),(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R Z1919 u69 69) u103 103),Z3422,(R (R (R Z5359 u90 90) u100 100) u117 117)⟩,⟨⟨(R u65 Z856 65),Z6897,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2345 u125 125),(R Z4487 u100 100),(R (R Z5471 u91 91) u106 106)⟩,⟨⟨(R u7 Z1135 7),(R Z7267 u40 40),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2612,Z4983,Z5627⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z5797 u107 107),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u65 Z1704 65),(R Z7695 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3033 57),(R Z5269 u106 106)⟩,⟨⟨Z653,Z6751,Z653,Z653⟩,Z1971,Z3854,(R (R (R Z5386 u90 90) u107 107) u117 117)⟩,⟨⟨(R u20 Z926 20),Z6951,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u127 Z2430 127),(R Z4603 u107 107),Z5514⟩,⟨⟨(R u121 Z1279 121),(R Z7378 u40 40),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2665,(R (R Z5012 u106 106) u107 107),(R Z5661 u100 100)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5848 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7803 u40 40),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u126 Z3204 126),(R Z5294 u117 117)⟩,⟨⟨(R u7 Z707 7),Z6802,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2126 121),Z4199,(R Z5423 u91 91)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u148 148),Z7018,(R (R (R u20 Z992 20) u28 28) u148 148),(R (R (R u20 Z992 20) u28 28) u148 148)⟩,(R Z2505 u128 128),(R Z4922 u91 91),Z5566⟩,⟨⟨Z1474,Z7497,Z1474,Z1474⟩,(R u56 (R u20 Z2685 20) 56),Z5045,(R Z5682 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5689 u100 100) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1490,(R Z7512 u28 28),Z1490,Z1490⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z5197 u90 90)⟩,⟨⟨(R u65 Z430 65),Z5978,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1770,Z7817,Z1770,Z1770⟩,(R u126 Z3209 126),(R (R Z5314 u90 90) u91 91)⟩,⟨⟨(R u7 Z720 7),Z6811,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z4231,(R (R Z5433 u91 91) u106 106)⟩,⟨⟨Z1044,(R Z7063 u40 40),Z1044,Z1044⟩,(R u57 Z2518 57),(R Z4928 u107 107),(R Z5582 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5727,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1558,Z7584,Z1558,Z1558⟩,(R (R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64) u184 184),(R Z5223 u100 100)⟩,⟨⟨(R u76 Z583 76),Z6386,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1833,Z3372,(R Z5346 u90 90)⟩,⟨⟨Z811,Z6872,Z811,Z811⟩,(R u76 Z2287 76),(R Z4383 u106 106),(R (R Z5455 u91 91) u107 107)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7126,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4957 u91 91) u107 107),(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5768 u106 106),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1659,(R Z7623 u40 40),Z1659,Z1659⟩,(R u121 Z2961 121),(R Z5251 u100 100)⟩,⟨⟨Z618,Z6718,Z618,Z618⟩,Z1931,Z3469,(R (R Z5369 u90 90) u117 117)⟩,⟨⟨(R u20 Z879 20),Z6925,(R u20 Z879 20),(R u20 Z879 20)⟩,(R u126 Z2384 126),Z4531,(R Z5481 u91 91)⟩,⟨⟨Z1182,Z7303,Z1182,Z1182⟩,Z2642,Z4989,Z5636⟩⟩,⟨⟨⟨(R u72 (R u71 Z365 71) 72),(R (R Z5812 u107 107) u117 117),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1723,Z7716,Z1723,Z1723⟩,Z3071,(R Z5277 u107 107)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6778,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u7 Z1993 7),Z4067,(R Z5395 u90 90)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z6961 u28 28),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4655,(R (R Z5523 u100 100) u107 107)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7419,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u56 Z2672 56),(R Z5022 u107 107),(R (R Z5667 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5696 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1498 u125 125),Z7518,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5201 u90 90)⟩,⟨⟨Z450,(R Z6010 u40 40),Z450,Z450⟩,⟨Z1788,Z7832,Z1788,Z1788⟩,(R u127 Z3257 127),(R (R (R Z5318 u90 90) u91 91) u107 107)⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z6827,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,Z2207,(R Z4283 u90 90),(R (R Z5439 u91 91) u117 117)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z7074,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R u121 Z2541 121),Z4935,(R Z5592 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1606,(R Z7590 u28 28),Z1606,Z1606⟩,(R u57 Z2940 57),(R Z5237 u106 106)⟩,⟨⟨(R u76 Z588 76),Z6526,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1871,Z3380,(R (R Z5352 u90 90) u100 100)⟩,⟨⟨(R u65 Z843 65),Z6883,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4403,(R Z5462 u91 91)⟩,⟨⟨Z1121,Z7150,Z1121,Z1121⟩,Z2598,(R Z4964 u91 91),(R Z5617 u107 107)⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z5777 u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u65 Z1692 65),Z7639,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5256 u100 100)⟩,⟨⟨Z635,Z6732,Z635,Z635⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3521,(R (R Z5375 u90 90) u106 106)⟩,⟨⟨Z897,Z6930,Z897,Z897⟩,(R Z2396 u106 106),Z4547,(R Z5486 u91 91)⟩,⟨⟨(R u56 (R u20 Z1200 20) 56),(R Z7322 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,Z2649,(R Z4994 u100 100),(R Z5648 u117 117)⟩⟩,⟨⟨⟨(R u72 (R u71 Z369 71) 72),Z5821,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1729,(R (R Z7749 u28 28) u40 40),Z1729,Z1729⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5283 u107 107)⟩,⟨⟨Z687,Z6792,Z687,Z687⟩,(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z4083 u106 106),(R Z5401 u90 90)⟩,⟨⟨(R u20 Z976 20),Z6978,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2489,Z4685,(R Z5530 u100 100)⟩,⟨⟨(R u76 Z1439 76),(R Z7463 u40 40),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u56 Z2677 56),Z5030,(R (R Z5673 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5708 u106 106) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u126 Z1541 126),Z7539,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2816 126),(R Z5206 u90 90)⟩,⟨⟨(R u76 Z467 76),Z6114,(R u76 Z467 76),(R u76 Z467 76)⟩,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z5328 u90 90) u100 100)⟩,⟨⟨(R u76 Z797 76),(R Z6834 u40 40),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2245,(R Z4307 u90 90),(R (R (R Z5445 u91 91) u100 100) u107 107)⟩,⟨⟨Z1077,Z7080,Z1077,Z1077⟩,(R Z2556 u117 117),(R Z4946 u90 90),Z5600⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5754 u106 106) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7594 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u57 Z2947 57),Z5241⟩,⟨⟨(R u76 Z592 76),Z6622,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1888,Z3386,(R (R Z5356 u90 90) u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z6891 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2336,Z4447,(R (R Z5467 u91 91) u106 106)⟩,⟨⟨Z1126,Z7216,Z1126,Z1126⟩,Z2608,(R Z4975 u117 117),(R Z5623 u107 107)⟩⟩,⟨⟨⟨Z291,(R (R Z5792 u107 107) u117 117),Z291,Z291⟩,⟨(R u65 Z1700 65),(R Z7691 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3021 57),Z5262⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6744,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z1962,Z3752,(R (R Z5382 u90 90) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6941 u40 40),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2405,(R Z4581 u106 106),(R Z5497 u91 91)⟩,⟨⟨(R u57 Z1239 57),Z7351,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2660,(R Z5000 u100 100),(R Z5656 u100 100)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5833 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z7761 u28 28) u40 40),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R Z3118 u128 128),Z5290⟩,⟨⟨Z702,Z6798,Z702,Z702⟩,(R u57 Z2091 57),Z4103,(R Z5410 u90 90)⟩,⟨⟨(R u20 Z983 20),(R (R Z6996 u28 28) u40 40),(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2501 u128 128),Z4703,(R Z5557 u107 107)⟩,⟨⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7490,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u20 Z2682 20),Z5037,(R (R Z5678 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5718 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1553,(R Z7557 u40 40),Z1553,Z1553⟩,(R u56 Z2826 56),(R (R Z5212 u91 91) u106 106)⟩,⟨⟨(R Z515 u12 12),Z6278,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1822,Z3323,(R (R Z5342 u90 90) u106 106)⟩,⟨⟨(R u76 (R u72 Z801 72) 76),(R Z6846 u28 28),(R u76 (R u72 Z801 72) 76),(R u76 (R u72 Z801 72) 76)⟩,Z2253,(R Z4343 u91 91),(R (R Z5449 u91 91) u100 100)⟩,⟨⟨(R (R Z1097 u30 30) u150 150),(R Z7102 u40 40),(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,Z2576,(R Z4953 u91 91),Z5606⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5761 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1654 u128 128),(R Z7607 u40 40),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2953 121),(R Z5247 u100 100)⟩,⟨⟨(R u76 Z598 76),(R Z6686 u40 40),(R u76 Z598 76),(R u76 Z598 76)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3425,(R (R Z5361 u90 90) u100 100)⟩,⟨⟨Z864,Z6899,Z864,Z864⟩,(R Z2346 u125 125),(R Z4489 u100 100),(R (R Z5473 u91 91) u107 107)⟩,⟨⟨(R u7 Z1137 7),(R Z7297 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2613,Z4984,Z5630⟩⟩,⟨⟨⟨(R u72 (R u71 Z361 71) 72),(R (R Z5798 u107 107) u117 117),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1712,Z7705,Z1712,Z1712⟩,(R u57 Z3034 57),(R Z5270 u106 106)⟩,⟨⟨Z654,Z6753,Z654,Z654⟩,Z1972,Z3866,(R (R Z5388 u90 90) u107 107)⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R Z6954 u40 40),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),Z4623,Z5515⟩,⟨⟨(R u121 Z1280 121),Z7379,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2666,(R Z5013 u106 106),(R (R (R Z5663 u100 100) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5855,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1763 u106 106),Z7806,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u126 Z3205 126),Z5296⟩,⟨⟨(R u7 Z710 7),Z6804,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2128 121),Z4201,(R Z5424 u91 91)⟩,⟨⟨Z1023,Z7032,Z1023,Z1023⟩,(R Z2506 u128 128),Z4924,Z5567⟩,⟨⟨Z1476,Z7499,Z1476,Z1476⟩,(R u20 Z2686 20),Z5049,(R (R Z5683 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5691 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1495 u125 125),Z7514,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5198 u90 90) u106 106)⟩,⟨⟨(R u65 Z431 65),Z5986,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1771,Z7821,Z1771,Z1771⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R (R Z5315 u90 90) u91 91) u100 100)⟩,⟨⟨Z758,(R Z6813 u40 40),Z758,Z758⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z4239 u117 117),(R Z5435 u91 91)⟩,⟨⟨Z1054,Z7064,Z1054,Z1054⟩,(R u57 Z2524 57),Z4931,(R (R Z5588 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5730,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1559,Z7586,Z1559,Z1559⟩,(R (R (R u56 (R Z2903 u40 40) 56) u64 64) u184 184),Z5233⟩,⟨⟨(R u76 Z585 76),Z6394,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1834,Z3373,(R Z5347 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z6874 u40 40),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z4387 u107 107),(R Z5456 u91 91)⟩,⟨⟨Z1112,(R Z7131 u28 28),Z1112,Z1112⟩,Z2587,(R Z4958 u91 91),(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5769 u106 106),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u1 Z1663 1),(R Z7625 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2962 121),(R Z5252 u100 100)⟩,⟨⟨Z620,Z6720,Z620,Z620⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3470,(R Z5371 u90 90)⟩,⟨⟨Z881,Z6926,Z881,Z881⟩,(R u126 Z2388 126),Z4535,(R Z5482 u91 91)⟩,⟨⟨(R u20 Z1193 20),Z7305,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2645,(R Z4991 u100 100),(R Z5639 u117 117)⟩⟩,⟨⟨⟨(R u72 (R u71 Z366 71) 72),Z5817,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1724,(R Z7723 u40 40),Z1724,Z1724⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5278 u107 107)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6785,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u7 Z1996 7),Z4071,(R Z5397 u90 90)⟩,⟨⟨(R u20 Z971 20),Z6967,(R u20 Z971 20),(R u20 Z971 20)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4667,(R Z5525 u100 100)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7442,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u56 (R u20 Z2673 20) 56),(R Z5023 u107 107),(R (R (R Z5668 u100 100) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5698 u100 100) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u126 Z1530 126),Z7520,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5202 u90 90)⟩,⟨⟨Z459,Z6022,Z459,Z459⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R Z7844 u40 40),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z5319 u90 90) u91 91)⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z6829 u28 28),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,Z2242,(R Z4291 u90 90),(R Z5441 u91 91)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z7075,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u121 Z2542 121),(R Z4939 u90 90),(R Z5593 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5745,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1614,(R Z7591 u28 28),Z1614,Z1614⟩,(R u57 Z2941 57),(R Z5238 u107 107)⟩,⟨⟨(R u76 Z589 76),(R Z6562 u28 28),(R u76 Z589 76),(R u76 Z589 76)⟩,Z1874,Z3382,(R (R (R Z5353 u90 90) u100 100) u106 106)⟩,⟨⟨(R u65 Z845 65),Z6887,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4415,(R (R (R Z5464 u91 91) u106 106) u107 107)⟩,⟨⟨Z1123,(R Z7158 u40 40),Z1123,Z1123⟩,Z2599,(R Z4967 u100 100),(R Z5619 u107 107)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5781 u106 106),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u65 Z1694 65),(R Z7646 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5259 u107 107)⟩,⟨⟨Z644,Z6733,Z644,Z644⟩,Z1953,Z3613,(R (R Z5376 u90 90) u106 106)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6936 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2401,(R (R Z4555 u106 106) u107 107),(R Z5489 u91 91)⟩,⟨⟨(R u72 Z1222 72),Z7330,(R u72 Z1222 72),(R u72 Z1222 72)⟩,Z2652,(R Z4995 u100 100),(R (R Z5653 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u72 (R u71 Z370 71) 72),(R Z5824 u117 117),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1730,(R Z7751 u28 28),Z1730,Z1730⟩,Z3105,Z5285⟩,⟨⟨Z699,Z6793,Z699,Z699⟩,Z2083,(R Z4087 u107 107),(R Z5403 u90 90)⟩,⟨⟨(R u20 Z977 20),Z6984,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2491,Z4687,Z5540⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z7466,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R u56 Z2678 56),Z5031,(R (R Z5674 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5709 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1542 126),(R Z7541 u40 40),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2818 126),(R Z5209 u91 91)⟩,⟨⟨(R u76 Z477 76),Z6126,(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R (R Z1817 u67 67) u103 103) u107 107),Z3317,(R Z5338 u90 90)⟩,⟨⟨(R u72 Z798 72),Z6835,(R u72 Z798 72),(R u72 Z798 72)⟩,Z2247,(R Z4319 u91 91),(R (R Z5446 u91 91) u100 100)⟩,⟨⟨Z1079,(R Z7090 u40 40),Z1079,Z1079⟩,Z2560,(R Z4947 u90 90),Z5601⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z5755 u106 106) u107 107),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7595 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5242⟩,⟨⟨(R u76 Z593 76),(R Z6634 u40 40),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1893,Z3415,(R (R Z5357 u90 90) u100 100)⟩,⟨⟨(R u65 Z853 65),Z6894,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2342 u125 125),Z4451,(R (R Z5468 u91 91) u106 106)⟩,⟨⟨Z1127,(R Z7217 u28 28),Z1127,Z1127⟩,Z2610,Z4977,Z5625⟩⟩,⟨⟨⟨Z293,(R Z5794 u107 107),Z293,Z293⟩,⟨(R u65 Z1701 65),(R (R Z7692 u28 28) u40 40),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3022 57),Z5266⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6746,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z1963,Z3753,(R (R Z5383 u90 90) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6942,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2406,(R Z4583 u106 106),(R Z5501 u91 91)⟩,⟨⟨(R u57 Z1242 57),(R Z7372 u40 40),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2661,Z5007,(R Z5657 u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5841,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7766 u28 28),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R Z3119 u128 128),Z5292⟩,⟨⟨Z703,Z6799,Z703,Z703⟩,(R u57 Z2093 57),Z4115,(R (R Z5413 u90 90) u117 117)⟩,⟨⟨(R u20 Z986 20),(R Z7011 u40 40),(R u20 Z986 20),(R u20 Z986 20)⟩,(R Z2503 u128 128),(R Z4715 u117 117),Z5560⟩,⟨⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7491 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u56 Z2683 56),(R Z5038 u117 117),(R Z5680 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5721 u107 107) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1554,(R Z7568 u28 28),Z1554,Z1554⟩,(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),(R Z5214 u91 91)⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),Z6294,(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,Z1827,Z3351,(R (R Z5343 u90 90) u107 107)⟩,⟨⟨(R u76 (R u72 Z802 72) 76),(R Z6858 u40 40),(R u76 (R u72 Z802 72) 76),(R u76 (R u72 Z802 72) 76)⟩,Z2254,(R Z4363 u91 91),(R (R (R Z5450 u91 91) u100 100) u117 117)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7103,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4954 u91 91) u100 100),(R (R Z5608 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5762 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1655 u128 128),Z7608,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2955 121),(R (R Z5248 u100 100) u106 106)⟩,⟨⟨Z599,Z6713,Z599,Z599⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3427,(R (R Z5363 u90 90) u106 106)⟩,⟨⟨Z869,Z6920,Z869,Z869⟩,(R Z2347 u125 125),(R Z4491 u100 100),(R (R Z5474 u91 91) u107 107)⟩,⟨⟨(R u7 Z1139 7),Z7299,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2623,Z4985,Z5632⟩⟩,⟨⟨⟨(R u72 (R u71 Z362 71) 72),(R Z5800 u107 107),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1713,Z7708,Z1713,Z1713⟩,(R u127 (R u121 Z3045 121) 127),(R Z5271 u106 106)⟩,⟨⟨Z657,Z6763,Z657,Z657⟩,Z1974,Z3868,(R Z5390 u90 90)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6955,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2454,Z4631,Z5519⟩,⟨⟨(R (R Z1282 u90 90) u91 91),Z7403,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u56 Z2667 56),(R Z5014 u106 106),(R (R Z5664 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5858 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z7808 u40 40),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u126 Z3206 126),Z5301⟩,⟨⟨(R u7 Z713 7),Z6807,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z2131 u106 106) u107 107),Z4203,(R Z5429 u91 91)⟩,⟨⟨Z1032,(R Z7058 u28 28),Z1032,Z1032⟩,Z2507,(R Z4925 u100 100),Z5570⟩,⟨⟨Z1484,Z7504,Z1484,Z1484⟩,Z2694,(R Z5052 u117 117),(R Z5685 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18051 ok18051)
