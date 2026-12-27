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
private def s10206 : Store4 := (node (node (node (node (node (lf 1204357) (lf 123159329751244) (lf 127555698294832) (lf 1204357)) (node (lf 14564139157) (lf 1071984270166999206) (lf 14564139157) (lf 14564139157)) (node (lf 15436464295) (lf 1572928) (lf 15436464295) (lf 15436464295)) (node (lf 12685107357) (lf 6272568601973985820684) (lf 12685107357) (lf 12685107357))) (node (node (lf 13221798021) (lf 122610245001371) (lf 13221798021) (lf 13221798021)) (node (lf 15944730714125) (lf 15638143161) (lf 15944730714125) (lf 15944730714125)) (node (lf 103915460010125) (lf 5682263782215928414216) (lf 103915460010125) (lf 103915460010125)) (node (lf 106115288670369) (lf 7969687075554907602964) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 1187857) (lf 123710025212113) (lf 1187857) (lf 1187857)) (node (lf 14966595743) (lf 3227925) (lf 14966595743) (lf 14966595743)) (node (lf 12819243183) (lf 7969741112153366380552) (lf 12819243183) (lf 12819243183)) (node (lf 5973270597) (lf 936836693758312474) (lf 5973270597) (lf 5973270597))) (node (node (lf 14161191059) (lf 15906709669) (lf 14161191059) (lf 14161191059)) (node (lf 2886000675) (lf 3457393) (lf 2886000675) (lf 2886000675)) (node (lf 105564995944592) (lf 5903624713299868942348) (lf 105564995944592) (lf 105564995944592)) (node (lf 5302214727) (lf 936856485638996004) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 1597587) (lf 123159329734800) (lf 972891880533196848) (lf 1597587)) (node (lf 14564139145) (lf 7449698347) (lf 14564139145) (lf 14564139145)) (node (lf 3288637449) (lf 1884262) (lf 3288637449) (lf 3288637449)) (node (lf 12953575611) (lf 936833394283855884) (lf 12953575611) (lf 12953575611))) (node (node (lf 112711552966797) (lf 14832853149) (lf 112711552966797) (lf 112711552966797)) (node (lf 8117414157133615939732) (lf 1941725) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8707655931444491223180) (lf 6493929528659879837704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13624729795) (lf 7969714097152671875092) (lf 13624729795) (lf 13624729795))) (node (node (lf 9731940489) (lf 123709890961617) (lf 9731940489) (lf 9731940489)) (node (lf 12819095703) (lf 3178785) (lf 12819095703) (lf 12819095703)) (node (lf 16040452267) (lf 7305703361494888349704) (lf 16040452267) (lf 16040452267)) (node (lf 6107537483) (lf 936856485370560544) (lf 6107537483) (lf 6107537483))) (node (node (lf 12013756563) (lf 129757540286628) (lf 12013756563) (lf 12013756563)) (node (lf 15235063971) (lf 3187075) (lf 15235063971) (lf 15235063971)) (node (lf 1581241) (lf 6493920523659648335884) (lf 1581241) (lf 1581241)) (node (lf 7449731143) (lf 7305703377987562766374) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 9463472261) (lf 6375923735) (lf 936857587298123844) (lf 9463472261)) (node (lf 10404224882845128286226) (lf 909415) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 102266259726498) (lf 13960085552) (lf 102266259726498) (lf 102266259726498)) (node (lf 864796144299262110) (lf 936836692818788364) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 1216014783430770704) (lf 1826911) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 2214846487) (lf 16040845503) (lf 2214846487) (lf 2214846487)) (node (lf 1433647) (lf 7305649318299359805448) (lf 1433647) (lf 1433647)) (node (lf 15235375299) (lf 6125057705276382412822) (lf 15235375299) (lf 15235375299))) (node (node (lf 11879456905) (lf 1013431976446263456) (lf 11879456905) (lf 11879456905)) (node (lf 10625756950164884652048) (lf 3547567) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 401453) (lf 114361558433800) (lf 401453) (lf 401453)) (node (lf 42336231399437) (lf 7969741127546529169444) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 10537312389) (lf 131407277777123) (lf 10537312389) (lf 10537312389)) (node (lf 12013887651) (lf 8486276978811053899804) (lf 12013887651) (lf 12013887651)) (node (lf 105015911276715) (lf 7305577262904345001996) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966989007) (lf 7305793449980110340134) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 11074117765) (lf 1794139) (lf 1071971073677705284) (lf 11074117765)) (node (lf 981871590655615122) (lf 3014704) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 24741897609229) (lf 1900752) (lf 24741897609229) (lf 24741897609229)) (node (lf 175926222913568) (lf 7969786150348663422988) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1433759) (lf 1008928926708908190) (lf 1433759) (lf 1433759)) (node (lf 4228112407) (lf 3482023) (lf 4228112407) (lf 4228112407)) (node (lf 4228243495) (lf 828753600028393480) (lf 4228243495) (lf 4228243495)) (node (lf 13826056386) (lf 6494019608349008805910) (lf 13826056386) (lf 13826056386))) (node (node (lf 14027202705) (lf 1859747) (lf 14027202705) (lf 14027202705)) (node (lf 15100813469) (lf 3514795) (lf 15100813469) (lf 15100813469)) (node (lf 105564995961004) (lf 972891877848842248) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132676) (lf 7305703376888051138596) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 12416376969) (lf 131407277777063) (lf 12416376969) (lf 12416376969)) (node (lf 843815) (lf 8486421093999130017820) (lf 843815) (lf 843815)) (node (lf 855787295844221082) (lf 8191020978444014092300) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16040714443) (lf 7969885243834116915238) (lf 16040714443) (lf 16040714443))))) (node (node (node (node (lf 1335429) (lf 114912791199888) (lf 7305793455477668479024) (lf 1335429)) (node (lf 12416458889) (lf 1044962122311188646) (lf 12416458889) (lf 12416458889)) (node (lf 3288653861) (lf 1671244) (lf 3288653861) (lf 3288653861)) (node (lf 12684992669) (lf 6493929530858903093260) (lf 12684992669) (lf 12684992669))) (node (node (lf 9664798852) (lf 999920078253867162) (lf 9664798852) (lf 9664798852)) (node (lf 18143888187405) (lf 1900760) (lf 18143888187405) (lf 18143888187405)) (node (lf 130303739076749) (lf 5903624711100845686792) (lf 130303739076749) (lf 130303739076749)) (node (lf 13356277955) (lf 7231844334202947633172) (lf 13356277955) (lf 13356277955))) (node (node (lf 2214731785) (lf 123710025179345) (lf 2214731785) (lf 2214731785)) (node (lf 10671579287) (lf 3195163) (lf 10671579287) (lf 10671579287)) (node (lf 16040468655) (lf 1044926382142177288) (lf 16040468655) (lf 16040468655)) (node (lf 4765294601) (lf 7969714100451206758426) (lf 4765294601) (lf 4765294601))) (node (node (lf 10403111059) (lf 15637979301) (lf 10403111059) (lf 10403111059)) (node (lf 11208532131) (lf 3506545) (lf 11208532131) (lf 11208532131)) (node (lf 12550824099) (lf 6051198665889813790732) (lf 12550824099) (lf 12550824099)) (node (lf 6375989323) (lf 936857585150640164) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 1597603) (lf 119860928987282) (lf 114362364133444) (lf 1597603)) (node (lf 828750302433935496) (lf 1941709) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 10994520702001000833058) (lf 12349390886) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 12953575599) (lf 7969687071156861091852) (lf 12953575599) (lf 12953575599))) (node (node (lf 918820095555379332) (lf 15101305037) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8117414157133615890572) (lf 1941693) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8707709976289488486540) (lf 5903651732698609958920) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14161600707) (lf 936839991890591764) (lf 14161600707) (lf 14161600707))) (node (node (lf 10805715085) (lf 123709890896033) (lf 10805715085) (lf 10805715085)) (node (lf 14966579351) (lf 3195179) (lf 14966579351) (lf 14966579351)) (node (lf 12819226791) (lf 936845488643506184) (lf 12819226791) (lf 12819226791)) (node (lf 113263389532354) (lf 936857584882204704) (lf 113263389532354) (lf 113263389532354))) (node (node (lf 14161240211) (lf 129757942939812) (lf 14161240211) (lf 14161240211)) (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (node (lf 1531963) (lf 828743704692031500) (lf 1531963) (lf 1531963)) (node (lf 7449862223) (lf 7969786164642314584102) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 11074084997) (lf 1777753) (lf 936859786321412164) (lf 11074084997)) (node (lf 10404369013426501148690) (lf 16040911055) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1417261) (lf 13289062470) (lf 1417261) (lf 1417261)) (node (lf 1581121) (lf 7969714092754625363980) (lf 1581121) (lf 1581121))) (node (node (lf 1302673) (lf 15101321435) (lf 1302673) (lf 1302673)) (node (lf 2080595991) (lf 1949918) (lf 2080595991) (lf 2080595991)) (node (lf 3288719399) (lf 936838891573641224) (lf 3288719399) (lf 3288719399)) (node (lf 13758931139) (lf 6272631657866327261206) (lf 13758931139) (lf 13758931139))) (node (node (lf 14026940553) (lf 1013430876934635680) (lf 14026940553) (lf 14026940553)) (node (lf 10625756967207516225552) (lf 3539291) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362477613) (lf 127555697967112) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082885) (lf 1044926384021225508) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 85771907383428) (lf 128108608643271) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235113123) (lf 1277980) (lf 15235113123) (lf 15235113123)) (node (lf 105015911211163) (lf 7453151215494289850380) (lf 105015911211163) (lf 105015911211163)) (node (lf 16040730831) (lf 936856485773213734) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 13221601413) (lf 52232909840411) (lf 972891882009591878) (lf 13221601413)) (node (lf 981886983952621714) (lf 1859795) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 26941055082509) (lf 5460866824533992112136) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115691389105) (lf 7231817312605183361044) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 1695903) (lf 1843297) (lf 1695903) (lf 1695903)) (node (lf 10805829787) (lf 3162383) (lf 10805829787) (lf 10805829787)) (node (lf 7449468967) (lf 7231871349203642138632) (lf 7449468967) (lf 7449468967)) (node (lf 15436669122) (lf 936856484699471894) (lf 15436669122) (lf 15436669122))) (node (node (lf 1204243) (lf 15638225093) (lf 1204243) (lf 1204243)) (node (lf 123705863938193) (lf 3359079) (lf 123705863938193) (lf 123705863938193)) (node (lf 97318457409680) (lf 127557308579848) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707854107422429315212) (lf 7969786163542802956324) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 14563860617) (lf 128108608413863) (lf 14563860617) (lf 14563860617)) (node (lf 11678310562) (lf 126454307012636) (lf 11678310562) (lf 11678310562)) (node (lf 855787295844155546) (lf 1044916486805815308) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14966972615) (lf 1044943976341749798) (lf 14966972615) (lf 14966972615))))) (node (node (node (node (lf 1597573) (lf 1008921229322190992) (lf 7969876242132420296752) (lf 1597573)) (node (lf 14563942537) (lf 1071983720075411622) (lf 14563942537) (lf 14563942537)) (node (lf 2617548809) (lf 1785946) (lf 2617548809) (lf 2617548809)) (node (lf 864795044787617948) (lf 7231817308207136849932) (lf 864795044787617948) (lf 864795044787617948))) (node (node (lf 1155085) (lf 999920078253801626) (lf 1155085) (lf 1155085)) (node (lf 6936696433977169445004) (lf 1900728) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6936768500368374268044) (lf 6051207670890045292552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14161584323) (lf 7305631310497920057364) (lf 14161584323) (lf 14161584323))) (node (node (lf 3288473609) (lf 123710025179297) (lf 3288473609) (lf 3288473609)) (node (lf 12819095707) (lf 3244315) (lf 12819095707) (lf 12819095707)) (node (lf 11745452199) (lf 828759097586614280) (lf 11745452199) (lf 11745452199)) (node (lf 5973270537) (lf 936856484967907354) (lf 5973270537) (lf 5973270537))) (node (node (lf 12013723795) (lf 129757943185604) (lf 12013723795) (lf 12013723795)) (node (lf 11476967587) (lf 3539313) (lf 11476967587) (lf 11476967587)) (node (lf 102266595197074) (lf 6124985642184786214924) (lf 102266595197074) (lf 102266595197074)) (node (lf 7449731147) (lf 972891879727890468) (lf 7449731147) (lf 7449731147)))) (node (node (node (lf 106663500726404) (lf 6376071191) (lf 114362498351174) (lf 106663500726404)) (node (lf 972865490509791368) (lf 1941677) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 95669055742114) (lf 108863462883376) (lf 95669055742114) (lf 95669055742114)) (node (lf 12819325103) (lf 7231844329804901122060) (lf 12819325103) (lf 12819325103))) (node (node (lf 918828891648401540) (lf 15101304989) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1302559) (lf 1810621) (lf 1302559) (lf 1302559)) (node (lf 8707709974640019669132) (lf 828752500516749320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15235342531) (lf 936856484565254164) (lf 15235342531) (lf 15235342531))) (node (node (lf 11879456909) (lf 1013431976714764496) (lf 11879456909) (lf 11879456909)) (node (lf 14966841503) (lf 3260715) (lf 14966841503) (lf 14966841503)) (node (lf 16040452263) (lf 7969786148149640167432) (lf 16040452263) (lf 16040452263)) (node (lf 119860593524939) (lf 828753601907441700) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 1243008891726479364) (lf 61029808136231) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12013854883) (lf 3383707) (lf 12013854883) (lf 12013854883)) (node (lf 34638576050203) (lf 7010429357724455305228) (lf 34638576050203) (lf 34638576050203)) (node (lf 14027448523) (lf 1044931881713664038) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 13221568645) (lf 794713) (lf 972891881875374148) (lf 13221568645)) (node (lf 120407060603027) (lf 131407076245678) (lf 120407060603027) (lf 120407060603027)) (node (lf 26941055131685) (lf 1704120) (lf 26941055131685) (lf 26941055131685)) (node (lf 35738356162593) (lf 7969732107153134878732) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 1433745) (lf 15101321423) (lf 1433745) (lf 1433745)) (node (lf 4228112411) (lf 1949886) (lf 4228112411) (lf 4228112411)) (node (lf 3154468903) (lf 7969732104954111623176) (lf 3154468903) (lf 3154468903)) (node (lf 112163408068740) (lf 6493992586751244533782) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 11879587985) (lf 1892579) (lf 11879587985) (lf 11879587985)) (node (lf 123705863954589) (lf 3473761) (lf 123705863954589) (lf 123705863954589)) (node (lf 532529) (lf 936856483759947784) (lf 532529) (lf 532529)) (node (lf 130306155323595) (lf 7969759141945038684196) (lf 130306155323595) (lf 130306155323595))) (node (node (lf 10604437650) (lf 128108608643239) (lf 10604437650) (lf 10604437650)) (node (lf 94569074278532) (lf 126454307012636) (lf 94569074278532) (lf 94569074278532)) (node (lf 102816351084699) (lf 936830095748923404) (lf 102816351084699) (lf 102816351084699)) (node (lf 13893198023) (lf 7969876236634862157862) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 11074183301) (lf 190221820583962) (lf 127557309087814) (lf 11074183301)) (node (lf 18143888236565) (lf 1728691) (lf 18143888236565) (lf 18143888236565)) (node (lf 103915728511141) (lf 5682227753418909384712) (lf 103915728511141) (lf 103915728511141)) (node (lf 106115691323553) (lf 7305604288900155785236) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 1695919) (lf 193520556818520) (lf 1695919) (lf 1695919)) (node (lf 10805829783) (lf 3211535) (lf 10805829783) (lf 10805829783)) (node (lf 11879702699) (lf 7305658325498614562824) (lf 11879702699) (lf 11879702699)) (node (lf 15436726471) (lf 7231844337501482516506) (lf 15436726471) (lf 15436726471))) (node (node (lf 1812111379) (lf 15638225061) (lf 1812111379) (lf 1812111379)) (node (lf 15100813457) (lf 3285391) (lf 15100813457) (lf 15100813457)) (node (lf 864788446912544912) (lf 5534689831825006821388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898083468) (lf 1044931881579446308) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 12416360585) (lf 131407143526599) (lf 12416360585) (lf 12416360585)) (node (lf 126455515504802) (lf 1409068) (lf 126455515504802) (lf 126455515504802)) (node (lf 846779546229620890) (lf 8781316788803793485836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16040714439) (lf 972891879862108198) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 1335443) (lf 123159329751184) (lf 7969885249331675054128) (lf 1335443)) (node (lf 14564139169) (lf 1908967) (lf 14564139169) (lf 14564139169)) (node (lf 3288653833) (lf 1835104) (lf 3288653833) (lf 3288653833)) (node (lf 1564735) (lf 7305604284502109274124) (lf 1564735) (lf 1564735))) (node (node (lf 95117487743109) (lf 15101305051) (lf 95117487743109) (lf 95117487743109)) (node (lf 8117288054694580748428) (lf 1769656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8707709976289488486564) (lf 6124994647185017716744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15235326147) (lf 936836693355659284) (lf 15235326147) (lf 15235326147))) (node (node (lf 3288604689) (lf 123710025113761) (lf 3288604689) (lf 3288604689)) (node (lf 14966579355) (lf 3277083) (lf 14966579355) (lf 14966579355)) (node (lf 12819226795) (lf 7231916385199915925512) (lf 12819226795) (lf 12819226795)) (node (lf 5973254153) (lf 936857584479551514) (lf 5973254153) (lf 5973254153))) (node (node (lf 14161207443) (lf 129757943185572) (lf 14161207443) (lf 14161207443)) (node (lf 12013838499) (lf 3252619) (lf 12013838499) (lf 12013838499)) (node (lf 4228177943) (lf 6272559594774731063308) (lf 4228177943) (lf 4228177943)) (node (lf 6375989319) (lf 828759099599880230) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 4630683653) (lf 5973270551) (lf 15570960568) (lf 4630683653)) (node (lf 1269787) (lf 15906480301) (lf 1269787) (lf 1269787)) (node (lf 102266125508770) (lf 111062486171696) (lf 102266125508770) (lf 102266125508770)) (node (lf 12819325087) (lf 7305631306099873546252) (lf 12819325087) (lf 12819325087))) (node (node (lf 918828892453707908) (lf 14832738461) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2214846491) (lf 15839494332) (lf 2214846491) (lf 2214846491)) (node (lf 8707709976289488437388) (lf 7231862342004387381256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14161633475) (lf 936859783100186644) (lf 14161633475) (lf 14161633475))) (node (node (lf 14026940557) (lf 1013431976714764448) (lf 14026940557) (lf 14026940557)) (node (lf 53330676293661) (lf 3522881) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040583343) (lf 1044931879700398088) (lf 16040583343) (lf 16040583343)) (node (lf 119860593516738) (lf 7305658340891777351716) (lf 119860593516738) (lf 119860593516738))) (node (node (lf 10537312403) (lf 196819964190790) (lf 10537312403) (lf 10537312403)) (node (lf 15235080355) (lf 7084324429206577840156) (lf 15235080355) (lf 15235080355)) (node (lf 105016045559987) (lf 7231790286609372577804) (lf 105016045559987) (lf 105016045559987)) (node (lf 14027448519) (lf 127555698212902) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 10000375941) (lf 1843417) (lf 127557309071428) (lf 10000375941)) (node (lf 120409073885339) (lf 3014766) (lf 120409073885339) (lf 120409073885339)) (node (lf 26941055131661) (lf 13960298570) (lf 26941055131661) (lf 26941055131661)) (node (lf 175926223028272) (lf 7969759128750899150860) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 1695889) (lf 15101321375) (lf 1695889) (lf 1695889)) (node (lf 6375596059) (lf 1818814) (lf 6375596059) (lf 6375596059)) (node (lf 4228243499) (lf 1044925282630533128) (lf 4228243499) (lf 4228243499)) (node (lf 843847) (lf 6494001593950499291158) (lf 843847) (lf 843847))) (node (node (lf 14027071633) (lf 1859779) (lf 14027071633) (lf 14027071633)) (node (lf 15100813471) (lf 3490145) (lf 15100813471) (lf 15100813471)) (node (lf 864788446912544912) (lf 936857583271591944) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724033677) (lf 828759099465662500) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 12416458903) (lf 131407277777095) (lf 12416458903) (lf 12416458903)) (node (lf 319523) (lf 8486367050803601473564) (lf 319523) (lf 319523)) (node (lf 855787295844221098) (lf 7969660049559096819724) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14966972619) (lf 936857585284857894) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 13221666949) (lf 122610245066907) (lf 1071975472529522776) (lf 13221666949)) (node (lf 18143888236557) (lf 15168323762) (lf 18143888236557) (lf 18143888236557)) (node (lf 130304007577765) (lf 5903588682303826657288) (lf 130304007577765) (lf 130304007577765)) (node (lf 106115557171377) (lf 936833394820726804) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 113261375897744) (lf 123710025212121) (lf 113261375897744) (lf 113261375897744)) (node (lf 12819112095) (lf 3260687) (lf 12819112095) (lf 12819112095)) (node (lf 11879702695) (lf 936839991085285384) (lf 11879702695) (lf 11879702695)) (node (lf 126457663250626) (lf 7305631313796454940698) (lf 126457663250626) (lf 126457663250626))) (node (node (lf 12013707411) (lf 15906709701) (lf 12013707411) (lf 12013707411)) (node (lf 8265006124671624773776) (lf 3375473) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105564995960976) (lf 5682263784414951669772) (lf 105564995960976) (lf 105564995960976)) (node (lf 1695823) (lf 7305793448880598712356) (lf 1695823) (lf 1695823))) (node (node (lf 14563844233) (lf 1071984270166999238) (lf 14563844233) (lf 14563844233)) (node (lf 15436406946) (lf 105564659515436) (lf 15436406946) (lf 15436406946)) (node (lf 12685107373) (lf 6051207673089068548108) (lf 12685107373) (lf 12685107373)) (node (lf 16040845519) (lf 7969786166841337839658) (lf 16040845519) (lf 16040845519))))))
set_option maxRecDepth 524288 in
private def p10206 : Prog := (q (q (ReplayFast.packedGroup 6 0x1ca187c2170545035e06b824e81e703cc187431f851e10aa17ec31f05f90596005800902c90ce6145826482eb05d414f41d783ae101a199c333038a0f8a19bc14b092d099e146826683b307fc0ec432386720c8c19b43398672041c08283dc86730f4c08483ec8257089c1168098805b0aa4156812a8023004401640c7818e0a520a4c1490221028e05180a1013a0e32051c38501460ef217ec2fd06e10cb62168317800a008a187c3770742027c1d443038736027c1d142fd874a027c1ce42e9802603d213ac275053d0b9e019803b04050666005800903310b7e077825285b70954143826681d703ac0a280fa85ab053408042b9851e0562148c1c3082d05ee159814f056d058e00f81b480d30ad40a4816302f601a404c41d98286123a024c161033a0762016c049005909ae135826704ae06d211ec23d07fe0e6408c83da847b08f408a811b072d08f61ca811707a9089600384628437052c07e41c983920cb41eb83cc842b006c17441c9839204240818338840b0d4c200810707dd07261f383d7068906660b282e682ef08b4157406180be018414f406b80d60a7a06ac24d04a608d406a4163831a0a0c0bb415d83320a620a9c2910435043e15a80c783fe0ada04bc307018e0604114809702c60c040be82af021e08c410a82fd047a0b5415c8420821f08a404b810f0449031e0be8181018e0734182830105fa0c0c0a981c9062e0c3c1028059007a057214bc291052d0a06003800b041507de16d82de8313000c00581b4818f062414082b503fe031c11c41cd839a07dc1e1445388a6076a063c0c70911058e0c4816302f60a0e0a482b48503062415b41fd85060a040fe81b8891300e4066816282fb0a2c21440f581ce03d2072c10d04b20392087c2a902fa0f0c08741b181f206dc1f441af835e06c2015c04f0055114e0e781ed03b9030e06180630131102e02b820684ff0a1c12a827e84df0a1c205421b836e09ba072c0e504d102ee05d80de816f02dc10d41f580b207d2111c141092504de09b8452843f050c21a41cb818e087a087c1cd0396002c0d78489021d05f615582a9012e088c14e817c887707fc0a4803e878707e415942c1803a01ca079c2c101e60f0a211c04908450f3e13b81be870f0f3c0838386871709e408042c5845e02aa160c0a3013a0e2a0e9c1d3040501b603682c10589102e12a8264877f0d941c7c10706d1067e176819f0876056a1c3c10507b10d260e08348869f067c176434382060d22195c25504cd0c8e1a783428643070c205431f863e0efc050838e863f028c04e8386863b0c74191831b013e0c8218ec31d063e0284195431d8146027418e40a9830202a21f5c28d055d0ec610783b0879f0f3c08483e885c7040c082834c85af0b5c17143d186820f4408483ea869f040c1a740a98452025c05443d7820e04141eb449984aa0a0a0bcc17f02f106fe0fe81be892f03b407d4429830210a210dc21b012506c60d8829e892b019c03a402f803600ba1c9c217054d09c6138829e8713028c04e838881e702841c940f181e203cc14f420580b208120f1c1e30575124e02a8491817e00fa0d0c1a102b1123e02a80c1007d122e0fe81bc83eb07bc1014173828e00fa04dc069013505860fa848a818b03140b98147032105660b0803502b112360b482a6891706a40df4489812e088a06dc17f055d035606d80d5007d121e025803e88c7000407a4407803600aa202c0c100ae118a201c405080e071c2014405838607142024423802200aa10fc21f084512160288483802a008a13ec219047106b613e829e835706b40d5829e890305040cd82ec88ff0b9c0da419d83de06fa0abc14100aa06740ab447d8476081a176c05902bd0b4600e82ed05a111ee0cf82ae88f3050c0ab4477819a064223ac141019a1192239c0210369029e06480a688e300240dc446f83f606f2236c1fb0371048e01a8033032104860918121055d034615d80d0887b06440a782b2825300f40c8412582520aac09242ed800e01ca174c04f03ae00b2173c1a7034a0a7a16bc2d704790b66002843c85a3007407a42c185ce0b0215dc2e905750b3e16882ce85af0b6416b42db85da0b6a048c0af012111860f78460886f004c21b42eb80a61132053c14f05d5024602e809d0121029605382ad014911ae008804900451106123844088d3001c07d446781c6053407d42bf8476034a018c2bf0061119602c846383e200fa172c00700e9066617282d1059e0662230c27b0379117e02c845d827a00fa22dc13f007d116601b815e85770aec0184457834606d222ac03d040d0af615e803088a705b40854451807200cc0af444f834606e20cbc155032d0bae0f9803e85970bac165444d8026008a225c1ed007d0b760a580fa858f0b7416342c385d60b0a068c2c901a111260a582e181c603ea15cc2b905c10826002800b01e903be00a842e81db03b4077829e801b039c006416382f205ec0b1810c8403080401b8208888f000400481b4888b07d40d481ce81d309cc14f40e781ce03a414f444380c2082a220c1f1087f030411c443d801201ca21dc28f055d10e60f88206886f0144011443580aa06840af443384960aba218c241055d10be0298022885b07bc0dc442b845e060c1574429845e0aba213c28f084b08ac157442380d60262210c1530531) (q (ReplayFast.packedGroup 6 0x93c02b824c81db0b0400f8268814b00cc01d820680b7016c011406f80de0292075c2b503b20ada074c059040d0386058828481b302fc01540c9888e007a023c29d008d018e03280c880af015c03140d380b211e2034c04f03ad00760c68068801b007400640cf819e045c0e281c106a9033e20d8411038e0d5a066c14b0201032e13f849908ce0caa062c0d9045a085c129406383e6018a05ec25301de023205dc1f3040d00960128115070102e6067815c816f09e416a40b5846a0a4c1594025804a04541d9811b077102c60d581b8815f052c23b402b887a0ada00bc0170055024e0d581ba80c7053c248404585420232001c003016e024c18d8109020e01141b180e306c9016e01a80fa808b000c01a80930636041c1a74031848610e2001c003008a0dd41bd803108c20dc2018c00301260c6c084836304c602d2001c37506d2000c01881ef08b60d9402d804303ea0ae40ac8093063604141b1811d055d016e01881ef00c60df4001845d06ce010c05781f4806300c41ba806306fa02c4101804300b604f41b380af815e075405e40b186ea00c41b88093063602c41b981d3016b070c1b740b186ea018c1be815f027a0a241b3403186e20dd401e80310006119409a8378815f11ec1b540ad82820ad204ac0ed01f9024e1ba809300a60cb2049c11906ba02b4049837880c70254029831b00c60da41bd8383006a0e2a04ac06306d207cc001809506ca041c069831a812b053401f406783460f3a031c1f300b2050c101804300b70dac02c819e8087080c115820680630024031837100860d7c01881df03ce07840708378808b0d641b24031815e0de40188045016a0dd41b4803d00cd00c6031837100620d741078377015e0de4021835f00b602c405c836106da02542028374812b091401a803d087e062c04a80ba80b7032c1b280e906da016c0a080cc80b700c41ae80cb06ca0dac074836d00c60dc4107837700860d7c0988003057a0b2c07b805b06d2066c062819106ce05ac085811302b1016e083805a81d300c41ae80cb01e103861b98221039d032e057837900c60dc4018835d000611a401e8145029a0d9c1be80cb01c20d841078239048a0dda070c469015e0de40a28367029a0df4098813f06d20114018835d02960db405c80cb05760b2401e8003032a02e415f82388197010c1af8221017902d60018041007e07c41ba40af80620d74031809384220dc202dc0890635010e021836500620d7402d809306d202d418d8167015e0db2049c05b00860d94018835d0282032a02dc04306ca0334018835d00860d941b5816706da066c17683748087010c00380fe8087001c16e836d06f609e4031837106fa07a4018835d016604c402d8009000e010c1b4804501f603ac15e803d06ce0b0c0b68092817b0a241b940af82820e3a033c03106ba000c23a805906da116c078406388e207bc1ba4043827e11a2018c03100860df40a18369029a0d9408381190635010e057803100ce019409880e106d204fc031811102320c6c1bd804301d20dc2021c1e9057a010c1ba80bd06c1044603180af0262044415e811906d60c6c021811e80c7018c1af803101c20da40a0836d027a0d9c0b680af007a016c00482c30127024c1448219039e0dca070c35906ca001c032806706f609d407f40b582060d4c1b140af806200f4031835f015e02d41b0836d06fe088c0a583bf063502de1b4805906e900c6018836d08d20d941ba835906d212041b5403180c60d7c032805b000e061c0708031058e04cc0ff81f9016e0de2099c0e100ce0194099827106f504ce14a80e0816f0dcc05b816d026500c6004806500ce0384031835f016a04c42348365026e00c400181df007e04e41bc837508ca014c1b48107063504e60f38371035a06fa09bc003008200fc0f9837481c3018c0c38065000e000c1be80e1008200fc1ba81ed06e60a24099c10d06cd04460f481e502c103861be806306be02d40c3846906ca0194003810d06ce03840b68111026e0dac0898079063604141128362822304c402d82cd05960b1c15e809303d2079410c8371088a0dca086c11102f20432098c131000e03ec1b2837502760df400181f30265047e03b836081a7040c1758362819b0d641b440bd86fe0c6c02c8365020a0dac1b184350342047c08e803d0866081a056c345015a0dc408c820f06b902b61ba846d00a60c5a001c375015a0c6c001836502320d7405e8379019a032e0b3836c817b02b418d820d068902b60018365015a0db41b58481071d02b61bd800306ca02b401d8033007204e40ad835d019602f41bc836100860e141b4819303520b2406941a9815a078c15d837303d6079c1be837103520f3a0c9c19305d90e160018383820e0d92069c47d01a5056e00180f182ce0d92023c0f102210116023804506c20dfc18d4003807203ec00180330046056a1a7c0fb06c9056e1bd831b007600cc01c82e101f604041b583630006002c13d810906e20da40e1836f06ea0d3c0da815b084e081a064c0c900e905861b9816106e104d61088382826704cc09a836908be0d9a1c1c07506b90dfe041836a86b3040c083836306360d4e1758374868b0ddc044836a823301e41b54117882a070c1ac4115822e046408a8382822f0dfc08b83b483a30ebc0e8837480e7005c039401f803e) (ReplayFast.packedGroup 6 0x3c008811900fa000c00c401b87ca0f840e083e28033003407e826904b2005e09e81c50051003615182a7001e08941048263001a004c067808305d2038c129400d802e003c151848d02b2098c13080fd0412089408982eb033a042c0068431084a10cc0bb82b705ce02641688449013e05740a8819a801b0bac0078209044a044c1568057046e110403a808d0886003200bc00f022600640c980f4801f006c10b82a70546003c0168017024100b6007802d0566090411a82170546006c089828d04c6036c019802d001e0acc120828d01b6085c11a82b5091a048c101402d801e006c10b82a3022600b412080fd051a098c06d81f3052a00d4101803382ca076a016c21701fa036200ec2470496015a007c00f042e004e07e8144801f085c00780cf0036085c13182a2801f006c10b82a705461234089823b0026020c175811704a6094408c822d0846039c07e825d04c6051421b844d005a018403c8035008200cc0b580c702ea0ac408880a1003a00a401b800f02da03c42044037878a106420983c9077602cc09d81e501a1003e0e0800f078e01741e5402980520ff2019c035091a05240d4402987e607041fb401d875605e407c82f88037085c00d801d009a016402a8051006e00cc05680d504a6046415680290259011e03a80448053009c0a2844f0051009e08b80cf088e03240c5401d803602b410b848d02bd006e00d8125025e00740a68237038d007610b80fd042e123401a801b025e0a3406d80f28037006c15182a7003a0aa41568127002e02fc0138047046a01da013c01b054e00741518017017e0aa411582ad024e08b421180fd022600d40258027009e017c03180c300ea001c032810c80c70074115822d0846006c07e82a70546005c0258027009e011202fc2a3054e018c022404f884601cc02f804e80c7018c027c47f0125011e01f81730505005e116822b0846092c027801704820adc15980a7008900a605a82a3019e09dc139827b056a0384023829e80370074116822b055208fc124817b0212108c0898145012a026c00d802904d5007610b801c80530a840e4401d80ae08dc11a80af006a060c00e80290406031200ec11300ae08dc11a80af00d205fc00e40af890e00fc027825280d311ac02b82350546123405780b102b601a4082415b80ae08d405882a3091a02bc23580ed82ba059c07681a102b607040d7412f855204ba03bc077056506b60a282d9037100c602980308177014c05d409782c2025a0b4c1ad061206dc0a281690625071607c82f48137071407b402d88d610dc016406f84ba0182035c06f013601aa0b2c165039d071e11a8182838b0a840a340bf817e08dc12882a1061d070e0db80f902aa0fa20c0c0f906160a841fd4161830205da088c113039904160888161020604141a541bf806a11520b6c41b083e09b41fe415d82ba05b40e381c507e103ae11180ea837309dc0a1c46d056502b60a180ac835f040c197410b8806042a084c255021106b60b4814082eb072c0ba414d842e015a089c217022504560a682da81fb0a1c15140d9856603f403b40cb819600ac08a824e8197091c06c409d856e018c14f409184ae09a2036c25504ca113c065402184de0b6c065802108ad017602e809d00da02420d5c263039106a615984770569064e10482250415060e0b9843b056901de12882a3020e0a9c04182a700ee033c15180b7054e087c13180c18182059a0b0c16107f9053612a828703fa0b8401e814d037209fa088c33307c904261438266815f02dc05740b1816206e2083c2770915039e14080e68183044406081070206064c1078326820f0cc4107832481830e1c0848107076102fe05f80c1056d04460c1820f076a044419440af856a02bc15941a182b6060c0e08346833f00f422c419b81f20bc2049c093019d060e0c983d881e703cc0c140cd819a0b5415a40fd83e6028a079c03b046e028e05182b2814302841e080a107120e7a001c00301e6070417e409581fa0a0404a4153852e07dc0a9416582ca06ba055c03f01ba0232038c0710155053e0a7825281db0e1c0c9833080c30184076412f855a04ba0cac08305bd064e1c38343067902e60aa80b8831701d404640a382f60a52001c0a30606000a09ec0fd043604f20c1c191018d05c615682ab03ba076c05280530895037e06f840a813f0bf418e81c30146000c0b8809f073505e60e883ac82e30e8c0e183a482db0cf40e0833a82cf0f441718335020e0f6a0b0c33f038a0fda0aec34107ea070c1fc415b8426071c0e2840302120f7a0a7c1f1049d051e206832106a10516237848b0565050614382a4827f0b5c14c413d829a0ad209cc1b7061104de0db82fa8237095c08d404782e2011a00ec0390039032e14380ca81b3036415b413583e204ce0f982b282630a2c212411f833206d208ec18307d5046e0d9833881bf00dc01d80de8157006c05541198552094a089c2270225045e1158252822b08ac17340d7846e035a063c0c70569015e02b82b28053060c01440b182ca02c2070c29b053a038206ac22d01a900a614780290259044e119805704660aca088c105076d042e1a38349069903de1ad82910839011e0a38046814303dc050809f074d03de001809d0721038e113820a8027038c009805a81d30bb401e80e881e3055417b4057856e))) (q (ReplayFast.packedGroup 5 0x5415280cd063e0a2c00e80050392098c0168049028d00b60be8135040e00d401680c6802b0a9c1c9802f00fe02140188053002900c6241846b006200f40098171058900c61038014805f0a9c1c98141005e01fc00a802704020a2c01881bf020100c6102806f039100be1538393002a00bc04580bb00620aca012c0250076028a019c01905f500360b4800c805f05a406f402d82d2048a015c169033d00a60b48450804f05a4074402582d200aa011c1690601007e0b48190803b05a40ac401b85e600660b48301000202e41834015828204e40a2840c8027080418a4011820203fc01c82e4801f05842148200801b00ac006812904f90036087827c800b0824002400b84520c12003c2a100d9001614581b30121000e05483048003085c15382a30002001c00481a5034e000c0778005001608b4120801f013a0112005c0050546000400180ef000e066400480d700ea023400f825f02c1001600e80038002001c153800501ba020c05f8003033200341518077046a03ac01f818d056a02dc0824005800e00240058003000a0a9c2468001017e01d408980c501320a8c0078117003e00bc022848500b603f4050801105de070c178401182a206c417a4007800600041538011018a02fc0038117036a00540134007800e0044007848d054e0a8c05b81590006003404181048023007400082a3002208dc0098075092a019400bc25b053d004e00380010546003c07780b7091a0564001800d0181004600080ef05460a9c24682b70196093c0c7822b088e058c0234007856608dc15a80030002003415182a7001e044c07e80cd000e004411680c5032a0854240825b04be025c03580750181004600782a7001a000400182b5056608dc07e80cd000e0a8c2468013001e0a9c006800100060ad415980fd019a001c1158241036a0054008401384b6097c03082af017a06140b78495053d004615982370006009a003c083048e055c082400380020a8c03381a302850006000800d054612340078003000e0ad406980b7020e03b2003c01300060a9c240800d0002044c00380ed01f60a0419b40078002000c1538481001a052c076400380020a8c15380bf00ee0314067823508da02c40838009056a06b403a818d0155000600982a701060004217805308d600140898003029e080c09882ab08a5000e120813300850006006801b022e094c11682510462006408980170002001c246800f02320044153800d060a03f40ac813d00fa008c014800300f200d404780e5018e061c012821d05a60b3c0cb82fe804b08f40128103041e0c3200bc00701fa005a00cc253022e0a9c05f812b045a) (q (ReplayFast.packedGroup 3 0xa8c01380290042000410080110012062400d800b000604740038199023e007423980710556001409e832280230a8c0138021028a004405880030035001e01e803b003e043a002c007000900a60448004804f021c00240218102001200bc021002b046c08a401382aa008a008c29303f60aca004c005019e0a8407b4005802a0014008814100120a9400980170356051a00bc2a7002a05041528013000a004410b80a5092a01d4032829f04ba0722008c1410022001200ac00500f60a9a004c1bb037a002401d807480270a9c10b8005005200ac0138075092a06f4032840f002e051a002c1410726004c017822f0726) (ReplayFast.packedGroup 2 0x2a6000414383088003000c1518001000e00140048319014a003c006400980460554000828b051a080400e8310800f000400b828b04020c62001c2a30012000c002828b0029001600c8145019a00cc09b818080070a8c01380210006001c004821300020c1c009828b000a0094118813e8013))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10206 : (runProg 5 (evenMask 217) (s10206,get4 s10206 0) p10206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h58 h61 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u3 := (R (R (R (R Z4273 u26 26) u42 42) u90 90) u106 106)
  have u67 := (R (R (R (R Z4274 u26 26) u42 42) u90 90) u106 106)
  have u5 := (R (R (R (R Z4275 u26 26) u42 42) u90 90) u106 106)
  have u69 := (R (R (R (R Z4276 u26 26) u42 42) u90 90) u106 106)
  have u27 := (R (R (R (R (R Z5317 u26 26) u42 42) u90 90) u91 91) u106 106)
  have u36 := (R (R (R (R (R Z5353 u26 26) u42 42) u90 90) u100 100) u106 106)
  have u43 := (R (R (R (R (R Z5373 u26 26) u42 42) u90 90) u106 106) u107 107)
  have u114 := (R (R (R (R (R Z5376 u26 26) u42 42) u50 50) u90 90) u106 106)
  have u53 := (R (R (R (R (R Z5378 u26 26) u42 42) u90 90) u106 106) u117 117)
  have u124 := (R (R (R (R (R Z5380 u26 26) u42 42) u60 60) u90 90) u106 106)
  have u52 := (R u56 (R u36 (R u20 Z2685 20) 36) 56)
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have good : Claims4 f s10206 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2077 u100 100) u120 120),(R (R Z7695 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R u76 Z588 76),(R Z2661 u123 123),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R (R Z5342 u26 26) u42 42) u90 90) u106 106),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u126 Z1536 126),Z6905,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u65 Z71 65),Z2336,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z657,(R u124 Z3117 124),Z657,Z657⟩,⟨Z1119,Z6732,Z1119,Z1119⟩,⟨Z1649,Z7064,Z1649,Z1649⟩⟩,⟨⟨Z334,Z2482,Z334,Z334⟩,⟨(R u71 Z740 71),Z3415,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z1163 71),Z6814,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z1820 36),(R Z7302 u40 40),(R u36 Z1820 36),(R u36 Z1820 36)⟩⟩,⟨⟨(R u65 Z422 65),(R u114 Z2599 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z823 1),Z3829,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6886,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1990 7),(R Z7541 u40 40),(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2082 u100 100) u120 120),(R Z7723 u40 40),(R u65 Z32 65)⟩,⟨(R u76 Z592 76),(R u53 Z2735 53),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u20 Z982 20),(R (R (R (R Z5377 u26 26) u42 42) u90 90) u106 106),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u127 Z1583 127),(R Z6927 u40 40),(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨Z293,(R u126 Z2384 126),Z293,Z293⟩,⟨Z701,(R u126 Z3207 126),Z701,Z701⟩,⟨Z1125,Z6753,Z1125,Z1125⟩,⟨(R u65 Z1698 65),Z7078,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z361 71),Z2491,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z748 71),Z3469,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z1171 71),Z6832,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u53 Z1879 53),(R Z7463 u40 40),(R u53 Z1879 53),(R u53 Z1879 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R u114 Z2611 114) u122 122),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z847 65),Z3866,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z6890,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u7 Z1996 7),Z7581,(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u43 Z2207 43),(R Z7798 u40 40),(R u65 Z62 65)⟩,⟨(R Z620 u5 5),(R u56 (R u53 Z2826 53) 56),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u58 (R Z6513 u40 40) 58),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1600 u91 91),(R Z6941 u40 40),(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z2401,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z710 7),(R u127 Z3257 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1129,Z6799,Z1129,Z1129⟩,⟨(R u65 Z1704 65),Z7202,(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 Z366 71),(R Z2505 u128 128),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z780 u12 12),Z3620,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z6843 u28 28) u40 40),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1931,Z7497,Z1931,Z1931⟩⟩,⟨⟨(R u76 Z477 76),Z2640,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z854 65),Z4932,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1484,Z6894,Z1484,Z1484⟩,⟨(R u71 Z2012 71),Z7605,(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2295,(R Z7811 u40 40),(R u65 Z67 65)⟩,⟨(R Z647 u69 69),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1082,(R u58 (R (R Z6681 u40 40) u52 52) 58),Z1082,Z1082⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6988,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2449 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z722 7),Z3335,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1146 7),(R Z6808 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z7227,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 (R u114 Z2542 114) 121),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u76 Z797 76),Z3763,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6874 u40 40),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1971,Z7515,Z1971,Z1971⟩⟩,⟨⟨(R u76 Z580 76),Z2646,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u27 (R u20 Z926 20) 27),Z5007,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z1496 u125 125),Z6898,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u71 Z2019 71),Z7614,(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2079 u100 100) u120 120),Z7705,(R u65 Z22 65)⟩,⟨(R u76 Z589 76),(R Z2663 u123 123),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u20 Z971 20),(R (R (R (R Z5363 u26 26) u42 42) u90 90) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u126 Z1546 126),Z6906,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z2344 u125 125),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z663,(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),Z663,Z663⟩,⟨Z1121,Z6733,Z1121,Z1121⟩,⟨(R u65 Z1689 65),Z7074,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u7 Z339 7),Z2485,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z742 71),Z3443,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z1165 71),(R Z6816 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z1822 36),Z7303,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨(R u65 Z424 65),(R u114 Z2602 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z840 65),Z3831,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z1279 121),Z6887,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1992 7),(R Z7547 u40 40),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2131 u106 106) u107 107),(R (R Z7743 u28 28) u40 40),(R u65 Z33 65)⟩,⟨(R u76 Z593 76),(R u126 (R u114 Z2815 114) 126),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1044 u5 5),(R u58 (R Z6409 u28 28) 58),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u127 Z1588 127),Z6928,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨(R Z295 u69 69),(R u126 Z2388 126),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z704,(R u126 Z3208 126),Z704,Z704⟩,⟨Z1126,Z6764,Z1126,Z1126⟩,⟨(R u65 Z1700 65),(R Z7102 u40 40),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u71 Z362 71),Z2495,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z749 71),Z3519,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z1172 71),(R Z6834 u40 40),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7469 u40 40),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R u114 Z2612 114) u122 122),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z849 65),Z3868,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1447,(R Z6891 u28 28),Z1447,Z1447⟩,⟨(R u7 Z1997 7),Z7584,(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2242,(R Z7803 u40 40),(R u65 Z64 65)⟩,⟨(R Z625 u5 5),(R u127 Z2868 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1076,(R u58 (R Z6541 u28 28) 58),Z1076,Z1076⟩,⟨Z1606,Z6942,Z1606,Z1606⟩⟩,⟨⟨(R u71 Z320 71),(R u127 Z2430 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z716 7),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1135 7),(R Z6801 u40 40),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u114 Z1744 114),Z7203,(R u114 Z1744 114),(R u114 Z1744 114)⟩⟩,⟨⟨(R u71 Z367 71),(R Z2506 u128 128),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z783 u12 12),Z3741,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u56 Z1197 56),(R (R Z6846 u28 28) u52 52),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1951,(R Z7499 u52 52),Z1951,Z1951⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z2642,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4942 u26 26) u42 42) u90 90) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1487,Z6895,Z1487,Z1487⟩,⟨(R u71 Z2013 71),(R Z7607 u40 40),(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2310,(R Z7823 u40 40),(R u65 Z68 65)⟩,⟨(R Z651 u69 69),(R u121 Z2961 121),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1088,Z6713,Z1088,Z1088⟩,⟨Z1637,Z7060,Z1637,Z1637⟩⟩,⟨⟨(R u71 Z331 71),Z2454,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z733 71),Z3382,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1148 7),Z6810,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z7267 u40 40),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩⟩,⟨⟨Z387,(R u114 Z2589 114),Z387,Z387⟩,⟨Z799,Z3784,Z799,Z799⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6876 u40 40) u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1975,Z7518,Z1975,Z1975⟩⟩,⟨⟨(R u76 Z581 76),Z2649,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5016 u42 42) u106 106),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1497 u125 125),(R Z6899 u52 52),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u71 Z2021 71),(R Z7616 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2080 u120 120),Z7708,(R u65 Z23 65)⟩,⟨(R u76 Z590 76),(R Z2665 u123 123),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u20 Z973 20),(R (R (R (R Z5374 u26 26) u42 42) u90 90) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1547 u90 90),Z6924,(R Z1547 u90 90),(R Z1547 u90 90)⟩⟩,⟨⟨Z247,(R Z2345 u125 125),Z247,Z247⟩,⟨Z699,(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),Z699,Z699⟩,⟨Z1123,Z6750,Z1123,Z1123⟩,⟨(R u65 Z1694 65),Z7075,(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u7 Z340 7),Z2487,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z745 71),Z3445,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z1167 71),(R Z6829 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z1827 36),(R Z7372 u40 40),(R u36 Z1827 36),(R u36 Z1827 36)⟩⟩,⟨⟨(R u65 Z427 65),(R (R u114 Z2607 114) u122 122),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z843 65),Z3832,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6888,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u7 Z1993 7),(R Z7557 u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u43 Z2196 43),(R (R Z7749 u28 28) u40 40),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u76 Z594 76),(R u126 (R u114 Z2816 114) 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u58 Z6505 58),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u127 Z1594 127),Z6938,(R u127 Z1594 127),(R u127 Z1594 127)⟩⟩,⟨⟨(R Z296 u69 69),(R u126 Z2390 126),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z705,(R u126 Z3209 126),Z705,Z705⟩,⟨Z1127,(R Z6796 u28 28),Z1127,Z1127⟩,⟨(R u65 Z1701 65),(R Z7147 u40 40),(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 Z363 71),(R Z2501 u128 128),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z751 71),Z3522,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z1174 71),Z6835,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7491 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z2632,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u65 Z851 65),Z3881,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1461,Z6892,Z1461,Z1461⟩,⟨(R u71 Z2007 71),(R Z7586 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u43 (R u36 Z2247 36) 43),(R Z7808 u40 40),(R u65 Z65 65)⟩,⟨Z632,(R (R Z2874 u117 117) u120 120),Z632,Z632⟩,⟨Z1077,(R u58 (R (R Z6549 u28 28) u40 40) 58),Z1077,Z1077⟩,⟨Z1614,Z6955,Z1614,Z1614⟩⟩,⟨⟨(R u71 Z321 71),(R u127 Z2435 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z719 7),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1141 7),Z6802,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7204,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 (R u114 Z2535 114) 121),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z788,Z3761,Z788,Z788⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6858 u40 40),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z1953,Z7508,Z1953,Z1953⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z2643,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4947 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1490,(R Z6896 u40 40),Z1490,Z1490⟩,⟨(R u71 Z2016 71),Z7608,(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R Z7825 u40 40) u52 52),(R u65 Z69 65)⟩,⟨Z653,(R u121 Z2963 121),Z653,Z653⟩,⟨Z1113,Z6715,Z1113,Z1113⟩,⟨Z1640,Z7061,Z1640,Z1640⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z2475 u40 40) u46 46) u64 64),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z736 71),Z3384,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z1158 71),Z6811,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),Z7299,(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩⟩,⟨⟨(R u1 Z392 1),(R u114 Z2590 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z802 76),Z3823,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1232 u120 120),Z6884,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1976,(R Z7520 u52 52),Z1976,Z1976⟩⟩,⟨⟨(R u76 Z586 76),Z2651,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z5198 u26 26) u42 42) u90 90) u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1498 u125 125),Z6900,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u71 Z2022 71),(R Z7623 u40 40),(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2081 u100 100) u120 120),Z7714,(R u65 Z31 65)⟩,⟨(R u76 Z591 76),(R u124 (R u114 Z2694 114) 124),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u20 Z976 20),(R (R (R (R Z5375 u26 26) u42 42) u90 90) u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1553,Z6925,Z1553,Z1553⟩⟩,⟨⟨Z285,(R u126 Z2377 126),Z285,Z285⟩,⟨Z700,(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),Z700,Z700⟩,⟨Z1124,Z6751,Z1124,Z1124⟩,⟨(R u65 Z1695 65),(R Z7077 u40 40),(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R u7 Z342 7),Z2489,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z746 71),Z3446,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z1169 71),Z6831,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z1833 36),(R Z7378 u40 40),(R u36 Z1833 36),(R u36 Z1833 36)⟩⟩,⟨⟨(R u65 Z428 65),(R (R u114 Z2608 114) u122 122),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z845 65),Z3854,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u27 Z1358 27),Z6889,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u7 Z1995 7),(R Z7578 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u43 Z2198 43),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u1 Z44 1)⟩,⟨Z599,(R u126 Z2818 126),Z599,Z599⟩,⟨(R (R Z1074 u69 69) u117 117),(R u58 Z6509 58),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u127 Z1595 127),Z6939,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨(R Z298 u69 69),(R u126 Z2394 126),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z707 7),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1128,Z6798,Z1128,Z1128⟩,⟨(R u65 Z1703 65),(R Z7158 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 Z364 71),(R Z2503 u128 128),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z774,Z3619,Z774,Z774⟩,⟨(R u71 Z1175 71),(R Z6837 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1923 u69 69) u117 117),Z7494,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z2634 u49 49) u52 52) u59 59),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z853 65),Z4924,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1474,Z6893,Z1474,Z1474⟩,⟨(R u71 Z2010 71),(R (R Z7595 u28 28) u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 (R u76 Z2287 76) 124),(R (R Z7810 u40 40) u52 52),(R u65 Z66 65)⟩,⟨Z635,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z635,Z635⟩,⟨Z1079,(R u58 (R Z6653 u40 40) 58),Z1079,Z1079⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6978,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R u127 Z2437 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z720 7),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1143 7),(R Z6804 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z7216,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩⟩,⟨⟨(R u71 Z369 71),(R u121 (R u114 Z2541 114) 121),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u76 Z791 76),Z3762,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1229 u84 84),(R Z6864 u40 40),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1963,(R Z7512 u28 28),Z1963,Z1963⟩⟩,⟨⟨(R u76 Z578 76),Z2645,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u27 (R u20 Z919 20) 27),Z4986,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R Z1495 u125 125),Z6897,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u71 Z2018 71),(R Z7613 u40 40),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2334,(R Z7845 u40 40),(R u65 Z70 65)⟩,⟨Z654,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z654,Z654⟩,⟨Z1115,Z6716,Z1115,Z1115⟩,⟨Z1643,(R Z7063 u40 40),Z1643,Z1643⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2481,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z739 71),Z3386,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z1161 71),(R Z6813 u40 40),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7300,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩⟩,⟨⟨(R u65 Z421 65),(R u114 Z2598 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z808,Z3826,Z808,Z808⟩,⟨(R (R Z1233 u84 84) u120 120),Z6885,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1977,Z7539,Z1977,Z1977⟩⟩,⟨⟨(R u76 Z587 76),(R Z2660 u123 123),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5237 u42 42) u106 106),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u126 Z1535 126),Z6903,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u71 Z2023 71),Z7639,(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10206 ok10206)
