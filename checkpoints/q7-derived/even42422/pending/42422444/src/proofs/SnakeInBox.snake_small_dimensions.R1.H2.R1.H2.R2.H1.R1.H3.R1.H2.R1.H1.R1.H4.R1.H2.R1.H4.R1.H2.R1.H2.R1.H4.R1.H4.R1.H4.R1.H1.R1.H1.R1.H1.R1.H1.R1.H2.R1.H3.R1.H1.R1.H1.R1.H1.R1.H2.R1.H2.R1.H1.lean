import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s36518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 909817289648668704) (lf 57349)) (node (lf 88255274378863047984037892) (lf 13422362664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 15435874390) (lf 48933703852041) (lf 48933703852041)) (node (lf 893005) (lf 765696601867108360) (lf 893005) (lf 893005))) (node (node (lf 42334217805837) (lf 5771788299) (lf 7969786164642314584102) (lf 42334217805837)) (node (lf 130304007577765) (lf 109962706092076) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1130500272888872972) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 999910174259494920) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161207443) (lf 15033171979) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 12214288438) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905947) (lf 138002668584992) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 1071984264059142156) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 85767947468828) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441187619047604256) (lf 126456722931776) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603345246266892324) (lf 1130514570432561222) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3547567) (lf 1044953870738587668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 774704906874748956) (lf 108863999754272) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1026943867054456872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829040083011) (lf 1035953265735155812) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040902862) (lf 118753161641992) (lf 16040902862) (lf 16040902862))) (node (node (lf 647185) (lf 6040272907) (lf 828759099868315690) (lf 647185)) (node (lf 3154468903) (lf 1008900881645305900) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 138001058529300) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007723) (lf 6493920523659648335884) (lf 1007723) (lf 1007723))) (node (node (lf 100615985488019) (lf 864776894657396764) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 100062672371766) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909938767) (lf 1130496976098770982) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293473) (lf 6272586620770541846548) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 94561490010152) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 13422510152) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 1130525566756962392) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 6125057705276382412822) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 100059182333963) (lf 1071975465952673824) (lf 11074117765)) (node (lf 1400875) (lf 918828887084269612) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 137998104625160) (lf 51132458688525) (lf 51132458688525)) (node (lf 1007715) (lf 999890383049900040) (lf 1007715) (lf 1007715))) (node (node (lf 1433759) (lf 1035937874518523976) (lf 1044953872617635888) (lf 1433759)) (node (lf 1450033) (lf 1008911876090232884) (lf 1450033) (lf 1450033)) (node (lf 1777875) (lf 138001058545686) (lf 1777875) (lf 1777875)) (node (lf 17248821441) (lf 6125012663782550487052) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056276323024916) (lf 900805692213329948) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 136352328261814) (lf 1117004865827602490) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 1130517867088445482) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309867) (lf 972858889278324756) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 5771788328) (lf 53330676293661) (lf 53330676293661)) (node (lf 1679555) (lf 112157300277324) (lf 1679555) (lf 1679555)) (node (lf 135805189808295) (lf 693635708220506120) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 7969786155846221561878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2751602697) (lf 7113867275) (lf 891813892295540772) (lf 2751602697)) (node (lf 26941055131685) (lf 94564040261676) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 138002265882632) (lf 5436465227) (lf 5436465227)) (node (lf 1126035161941164210) (lf 114361557975048) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14026940557) (lf 126450683002891) (lf 130857454469230) (lf 14026940557)) (node (lf 105564995960976) (lf 125351037157428) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769431) (lf 1130507970409906202) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7674584201973245181964) (lf 3178761) (lf 3178761))) (node (node (lf 86871888846986) (lf 10469457948) (lf 86871888846986) (lf 86871888846986)) (node (lf 35738356244535) (lf 8265042170506912530496) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 138001998348358) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 936849887495585812) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 5771837480) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 13691076684) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030211084363) (lf 82465519747080) (lf 61030211084363) (lf 61030211084363)) (node (lf 3309935) (lf 1044953870872805398) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 127554354970656) (lf 548871)) (node (lf 125355869642914) (lf 1035940071326973992) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270279) (lf 1117015860944044122) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 909811792090447880) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098442) (lf 1138740) (lf 972878685722574886) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 8412634126500250615852) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 1130517865075179532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456441) (lf 127557308121096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3556941843) (lf 15436144742) (lf 3556941843) (lf 3556941843)) (node (lf 65424633159703) (lf 900819986804178998) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 138004682096672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522841) (lf 6124994653782087483412) (lf 3522841) (lf 3522841))) (node (node (lf 103364630364308) (lf 10469687324) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115691421881) (lf 918844281186779208) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906709733) (lf 138004280164422) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 7305604289999667413014) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 85771235835932) (lf 15570763808) (lf 1335443)) (node (lf 1035923583015338118) (lf 15033172008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 15435907174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 747687700647411720) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 1105978) (lf 891813893100847152) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 125355869110316) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 936830094205911060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007709) (lf 7453151215494289850380) (lf 1007709) (lf 1007709))) (node (node (lf 100066162565254) (lf 1026906483658653724) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034212558) (lf 1130512369261789222) (lf 15034212558) (lf 15034212558)) (node (lf 3162407) (lf 7305604288900155785236) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 918828887084204072) (lf 12819095707) (lf 12819095707)) (node (lf 5570650179) (lf 9150593976835685220424) (lf 5570650179) (lf 5570650179)) (node (lf 128108608643271) (lf 666609712007053320) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539287) (lf 7674584207470803320854) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1351813) (lf 105562444922920) (lf 7305658340891777351716) (lf 1351813)) (node (lf 58827831894059) (lf 1116987273641361452) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114947084) (lf 82471224000520) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 679987) (lf 909820588183601160) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 112159514902604) (lf 936857586492899398) (lf 1187857)) (node (lf 3288703017) (lf 109956934729780) (lf 3288703017) (lf 3288703017)) (node (lf 48934106587159) (lf 1130517865746268182) (lf 48934106587159) (lf 48934106587159)) (node (lf 3219847) (lf 7305604284502109274124) (lf 3219847) (lf 3219847))) (node (node (lf 50029725442067) (lf 1008892084880834588) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576115755) (lf 704570) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600452128) (lf 1130534359763107882) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522861) (lf 7674584206371291693076) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919820304) (lf 126450682724392) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1876169) (lf 112157300310092) (lf 1876169) (lf 1876169)) (node (lf 9076843046387410583718) (lf 765693303332175880) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424613) (lf 972878684648833046) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138699) (lf 327691) (lf 1071957877390688292) (lf 1138699)) (node (lf 11068532859376786292772) (lf 7527136367765052981292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 138003608223752) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 130854232637448) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 123154631229530) (lf 8191327255104513048646) (lf 1543675923)) (node (lf 3959857203) (lf 737332) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 1130522264061280282) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 7453250294686092181516) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 105563585773596) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 112163071557696) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6778806307) (lf 118759604838488) (lf 6778806307) (lf 6778806307)) (node (lf 3440955) (lf 8191210134026410508308) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 136347495383080) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 126450683035734) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801067) (lf 792716001010696200) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441009) (lf 738675003700281370) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 972868784883023904) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 123151745466408) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638077641) (lf 126450951569498) (lf 15638077641) (lf 15638077641)) (node (lf 130307430383788) (lf 127553683800072) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112711552966797) (lf 100064618528822) (lf 7969885243834116915238) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 1035922479141011500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 1130485979774369812) (lf 5436448841) (lf 5436448841)) (node (lf 141303956054201) (lf 127558247759880) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537312389) (lf 868363) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 918834385582129206) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869901) (lf 1130500274499485732) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 7305586274501646270484) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 8412724189696705167388) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 9150503904843137646664) (lf 141300197744817) (lf 141300197744817)) (node (lf 1062977070778040484) (lf 1130525565817438282) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195211) (lf 792716001010778134) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 94567060045864) (lf 972886377069330464) (lf 1089541)) (node (lf 26940786663461) (lf 15301640232) (lf 26940786663461) (lf 26940786663461)) (node (lf 927853687049044106) (lf 16845283360) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449747505) (lf 891802890870751240) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433745) (lf 105562176667712) (lf 127555698294832) (lf 1433745)) (node (lf 12819243183) (lf 136350985551916) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 1130534358286712852) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056429) (lf 1044916486805815308) (lf 2056429) (lf 2056429))) (node (node (lf 5972877333) (lf 7084324429206577840156) (lf 5972877333) (lf 5972877333)) (node (lf 9076653869361651925158) (lf 105559156588602) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269275294) (lf 1130525563401519142) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 1044919785877618708) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 1035922479140667432) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 1035937872572366920) (lf 1728707) (lf 1728707)) (node (lf 131407277777063) (lf 738667307118723080) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 7969741119849947774998) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 9060401192) (lf 828755800930730020) (lf 319495)) (node (lf 90068884532267570048622602) (lf 819749695953223724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480331) (lf 16844587016) (lf 15906480331) (lf 15906480331)) (node (lf 2023635) (lf 101166881308680) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 1117004867103031372) (lf 936859785516154954) (lf 5435957261)) (node (lf 4362477585) (lf 1117002666804314164) (lf 4362477585) (lf 4362477585)) (node (lf 52232641470535) (lf 138004279771158) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293443) (lf 738667307118886924) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 819740899860201500) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909034) (lf 737338) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345490649) (lf 1130512369932877872) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309873) (lf 7674593213570546450452) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 900819985864507432) (lf 2886000675) (lf 2886000675)) (node (lf 1876101) (lf 8486511192379956658252) (lf 1876101) (lf 1876101)) (node (lf 128108608659657) (lf 891794094777597960) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359079) (lf 7674737329858134196246) (lf 3359079) (lf 3359079)))) (node (node (node (lf 614411) (lf 1008900883591462956) (lf 8191291207615796346916) (lf 614411)) (node (lf 97318390292645) (lf 864785693569187884) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 666609718919331852) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 127556100014088) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422773267) (lf 9329000538) (lf 7969930299621600002122) (lf 3422773267)) (node (lf 100067571941522) (lf 15301640244) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901705) (lf 137999715434528) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 936849886958714892) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 8265042150715703230492) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 1026926274868363328) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 138004682702958) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 7969885233938512265236) (lf 3277119) (lf 3277119))) (node (node (lf 29140078338083) (lf 105558888153128) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486430125394151096454) (lf 1035951066443415638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261412394) (lf 909809593067159560) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359091) (lf 7969732114849716273178) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 101166881308704) (lf 1335429)) (node (lf 56628540203047) (lf 125351037190184) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 125359358771296) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 12348293128) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046286980976582794) (lf 109960491499578) (lf 8191327237512327004198) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 1035922479141044268) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 1130493676355878932) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410315055288) (lf 666609712812425228) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3691241495) (lf 16643981323) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091735) (lf 100061598629942) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 1130514568150859812) (lf 6241755165) (lf 6241755165)) (node (lf 3178785) (lf 8191029990041315360788) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 125354795368476) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231151800) (lf 1117002666804428872) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 56631493189671) (lf 972891876976427088) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457357) (lf 972859988789952534) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 3489988619) (lf 972891874627551264) (lf 1409392645)) (node (lf 1333091880732508196) (lf 16643981352) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 113263322349706) (lf 138001460928574) (lf 113263322349706) (lf 113263322349706)) (node (lf 202317387923504) (lf 765703198936973320) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1695883) (lf 109960491614280) (lf 8191246178216592326704) (lf 1695883)) (node (lf 16040452267) (lf 1008906378532012084) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 1130493676490096662) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 6272568601973985820684) (lf 1941693) (lf 1941693))) (node (node (lf 2214764553) (lf 774704903854850076) (lf 2214764553) (lf 2214764553)) (node (lf 9076653868811560468630) (lf 1008916274136809530) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690051105) (lf 138001058709546) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457321) (lf 101165002129428) (lf 3457321) (lf 3457321))) (node (node (lf 4362346527) (lf 100059182432296) (lf 4362346527) (lf 4362346527)) (node (lf 15235342531) (lf 112156226535500) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 909804095508938760) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 7969759134248457289750) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 125353654517800) (lf 7674638258362913259556) (lf 1630343)) (node (lf 95669055742090) (lf 100067101294636) (lf 95669055742090) (lf 95669055742090)) (node (lf 130306155323533) (lf 138000520839176) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 127555160375304) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 123154362794070) (lf 127557308973136) (lf 3288604689)) (node (lf 864788446912544912) (lf 1026932871938015284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65426780905495) (lf 1130494776270176282) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 909804095509102604) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 100066027552796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 15435874362) (lf 12953559197) (lf 12953559197)) (node (lf 123709958062288) (lf 1130525564072607792) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473717) (lf 7674611227969055965204) (lf 3473717) (lf 3473717))) (node (node (lf 6644129827) (lf 1026920777309929512) (lf 6644129827) (lf 6644129827)) (node (lf 56629748359235) (lf 1026932872340865100) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108541542600) (lf 999880487445102600) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441003) (lf 1044946174291296278) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1663115) (lf 11543863340) (lf 1071984265669754916) (lf 1663115)) (node (lf 130303739125925) (lf 900814489246040108) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 137998104789004) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 999907975236206600) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1026943869403299936) (lf 1044953874765119568) (lf 12013707411)) (node (lf 1387172460461588500) (lf 100061598400566) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136904298930377) (lf 16845832224) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 7674737324360576057356) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875818004) (lf 918820091662532636) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 864796144030826654) (lf 1008911876761583680) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 1130522266477199422) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 8191264177221939052564) (lf 3440961) (lf 3440961))) (node (node (lf 55528357437477) (lf 105560230330408) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1035953265466703958) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 127553415331848) (lf 7315742821) (lf 7315742821)) (node (lf 3375481) (lf 7969885237237047148570) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 936838887815544864) (lf 155653)) (node (lf 125905692565667) (lf 112156226453544) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061658452038) (lf 868438) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 892973) (lf 101165404733448) (lf 892973) (lf 892973))) (node (node (lf 80999653353768227677749252) (lf 6040223755) (lf 1044931881713664038) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 918828887755554860) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 1130507969470382092) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 127556905418760) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 1117018060974129252) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 864791191127326774) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 138003205521440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 5682272796012252938260) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 1026906483659030556) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 12885770304) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241507) (lf 936857582399258694) (lf 15638241507) (lf 15638241507)) (node (lf 3162439) (lf 1044957169273520148) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 774704907143184412) (lf 111063023042592) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1035951066443415592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 126459138850916) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902830) (lf 122052099178504) (lf 16040902830) (lf 16040902830))) (node (node (lf 253959) (lf 9328869434) (lf 7969903260431649685546) (lf 253959)) (node (lf 4228243499) (lf 123156845821996) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 1130507970007253012) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 828743704692031500) (lf 1007707) (lf 1007707))) (node (node (lf 819742003734659206) (lf 918820090991149084) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 12214517814) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913153249393756454942) (lf 1130500274633703462) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178789) (lf 6493947549655459119124) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 819749693805658152) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 8412724213885960978504) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 1130534362850115672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 6272631657866327261206) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155205) (lf 3892641803) (lf 127558247759904) (lf 1155205)) (node (lf 25841543503907) (lf 94563771777068) (lf 25841543503907) (lf 25841543503907)) (node (lf 51132727140365) (lf 81371712356360) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007667) (lf 127554489204744) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 13422878792) (lf 1071984266475061296) (lf 1695903)) (node (lf 35737416622121) (lf 1026926274868150324) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728661) (lf 1130507970141470742) (lf 1728661) (lf 1728661)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 1261056276323024904) (lf 918820090991247388) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 16644513974) (lf 13690830906) (lf 16644513974) (lf 16644513974)) (node (lf 53332287299617) (lf 1130522265135022122) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 999880487445200916) (lf 3391789) (lf 3391789))) (node (node (lf 4362346513) (lf 6040223784) (lf 4362346513) (lf 4362346513)) (node (lf 1876163) (lf 13690912844) (lf 1876163) (lf 1876163)) (node (lf 9076870068535266394310) (lf 81366008102920) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539297) (lf 891813891356016662) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4899086345) (lf 136348502523944) (lf 936849888569327652) (lf 4899086345)) (node (lf 26941055131661) (lf 94565114003500) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 114357464334344) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 118759604551688) (lf 991349) (lf 991349))) (node (node (lf 14027202705) (lf 136348502523990) (lf 7969930297422576746566) (lf 14027202705)) (node (lf 105564995944592) (lf 126450683002932) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510288983) (lf 1130512368456482842) (lf 6510288983) (lf 6510288983)) (node (lf 3227913) (lf 1044925282898968588) (lf 3227913) (lf 3227913))) (node (node (lf 85772310036618) (lf 8412580074508629049372) (lf 85772310036618) (lf 85772310036618)) (node (lf 34638576148527) (lf 900825485704495168) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040483) (lf 138002266783818) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 972878684514615316) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 6040272936) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 136353133035596) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030211084331) (lf 738672804676943880) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342703) (lf 8781623039076013375510) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 792724797103849504) (lf 286739)) (node (lf 1026915284114751620) (lf 112157300195368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012103) (lf 15033172058) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 936833390257324040) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 100059450884107) (lf 999900283486847014) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 918828889097732140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1130525561656688652) (lf 1712209) (lf 1712209)) (node (lf 136905775325369) (lf 999917870841004040) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3557007381) (lf 15435874315) (lf 3557007381) (lf 3557007381)) (node (lf 11437512784544503578662) (lf 8265042165009354391606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357895706) (lf 1130494776941264932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195163) (lf 6493929535256949604372) (lf 3195163) (lf 3195163))) (node (node (lf 103364630364300) (lf 1026906483659063324) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115691421873) (lf 8265060189303468556360) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132901) (lf 1130534361642156102) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 7969687076654419230742) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 1008892087498440732) (lf 130854232637472) (lf 1597587)) (node (lf 1035927981061849222) (lf 1035953265466703912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 136354877866086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 765702099425329160) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 1138746) (lf 936849889374634032) (lf 1187979)) (node (lf 7449600047) (lf 126455380754476) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 936830094608564244) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 893021) (lf 7674512144379207122956) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 1035913683047612444) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 126456051843126) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269275294) (lf 1130514568285077542) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211559) (lf 7674539170375017906196) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 94563771711528) (lf 14966579355) (lf 14966579355)) (node (lf 6644392003) (lf 123158724870216) (lf 6644392003) (lf 6644392003)) (node (lf 128108608643239) (lf 675616911396012040) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 7969732112650693017622) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 109960223064104) (lf 7674593222366639472676) (lf 1105927)) (node (lf 58827831861283) (lf 11543150636) (lf 58827831861283) (lf 58827831861283)) (node (lf 12249124504285802504204) (lf 82471626653704) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 111830139851395718072385586) (lf 972870983906312200) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140957193) (lf 1008918476045942860) (lf 972886383511928902) (lf 1140957193)) (node (lf 4362477613) (lf 1008916274136809524) (lf 4362477613) (lf 4362477613)) (node (lf 52232775721031) (lf 972859991139221526) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 7453178237092054122508) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 1026906483658752028) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576115739) (lf 123151745499194) (lf 34638576115739) (lf 34638576115739)) (node (lf 12986944728738332016672) (lf 101166881923120) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 8191093040436098662420) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 136347495333928) (lf 1335331) (lf 1335331)) (node (lf 1646725) (lf 1117004865827717196) (lf 1646725) (lf 1646725)) (node (lf 9076870068535266164902) (lf 792714901499052040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457381) (lf 999900282413105174) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106507) (lf 900814492534374444) (lf 7674737337554715590692) (lf 106507)) (node (lf 11068532859376786292748) (lf 864785692227010604) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989323) (lf 16846225416) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 909831583300042760) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 125351037190155) (lf 1044953874094030918) (lf 1812111379)) (node (lf 3959873587) (lf 1026943867054456884) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1130525562596212762) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 828759097855049740) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 7527172387765978988572) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 105559156768832) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181492323) (lf 138003206307928) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 1044939577087213588) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 475176) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 7114276950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 101165136265224) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 747682203089240090) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 127554489204768) (lf 1106053)) (node (lf 1368103) (lf 125351037157416) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 15435874394) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 90162369658888) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 1008906381149601846) (lf 8191246172719034187814) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 94565114232876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 693635714730115092) (lf 6510223437) (lf 6510223437)) (node (lf 136904835801273) (lf 130857453862920) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85771907383428) (lf 1138794) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 138001058660388) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 7453160227091591118868) (lf 3440925) (lf 3440925))) (node (node (lf 2214846491) (lf 8486511165991677591580) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 112163608428616) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 138004280197194) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 101165136347158) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 94560953106443) (lf 127556636950560) (lf 872488965)) (node (lf 22542605918217) (lf 126450951569448) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 137999850315814) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315529777) (lf 936838887815544840) (lf 7315529777) (lf 7315529777))) (node (node (lf 1695889) (lf 12886007872) (lf 1071957878195994672) (lf 1695889)) (node (lf 16040468655) (lf 900819985864507444) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1130488178931875862) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 8781316788803793485836) (lf 2056381) (lf 2056381))) (node (node (lf 2214780937) (lf 7379472334386467536924) (lf 2214780937) (lf 2214780937)) (node (lf 9076653869361651925142) (lf 105560230330426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966964382) (lf 138004279902246) (lf 14966964382) (lf 14966964382)) (node (lf 3326247) (lf 738671705165398036) (lf 3326247) (lf 3326247))) (node (node (lf 999903581552459926) (lf 94565113888808) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1859779) (lf 126457259802696) (lf 1859779) (lf 1859779)) (node (lf 135805324288199) (lf 765688905285599240) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539291) (lf 8191102048734865047574) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 123154362794024) (lf 7969759141945038684196) (lf 581639)) (node (lf 90068884532267569981440010) (lf 8264961094718503436332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980237) (lf 137999715434504) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 891809487940616200) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 13691314252) (lf 972888582535184458) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 13422362676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 47834326425623) (lf 1130534358420930582) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 747674506507845644) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 819740900128636956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 15033172026) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490641) (lf 1130514568956166192) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375413) (lf 8191102047635353419796) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 918834384642424872) (lf 3422871587) (lf 3422871587)) (node (lf 1026932878649868420) (lf 1008918473831350348) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 136904835915977) (lf 909808493555515400) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 7969885235038023893014) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1155211) (lf 94565113888779) (lf 1044949473765752868) (lf 1155211)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1130484879725854732) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 909835981346619400) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 1106010) (lf 8191327257303536304202) (lf 5570256915)) (node (lf 1387172460461703204) (lf 15435874356) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272265) (lf 137999849668640) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 972878683977744396) (lf 3211535) (lf 3211535))) (node (node (lf 51129505521685) (lf 900805694495195164) (lf 51129505521685) (lf 51129505521685)) (node (lf 105565935550638) (lf 12885639232) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789603) (lf 1130512370872401982) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 8191246162823429537812) (lf 3309887) (lf 3309887))) (node (node (lf 55528357404707) (lf 105559156588584) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035937878814244998) (lf 123152416637014) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288167125515646877738) (lf 936831191234035720) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391859) (lf 891813891624452122) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 9060024331) (lf 972874282441244704) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 126450683035688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033081294923) (lf 126458870415456) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833871) (lf 104457765650440) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046286980775231620) (lf 112159514787898) (lf 1044953871946547238) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 94565114265644) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 1130494775867523092) (lf 123709085573325) (lf 123709085573325)) (node (lf 1121531562716496056) (lf 6051198665889813790732) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5838725143) (lf 774704900767809564) (lf 5838725143) (lf 5838725143)) (node (lf 135802505339063) (lf 1008906378532274230) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 1130517866685792292) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 1044917586854330388) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 126454307012636) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231151792) (lf 13422477384) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 65428391780423) (lf 1130525566220091472) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490125) (lf 999881586956828694) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 9328558120) (lf 127557308121120) (lf 2483134469)) (node (lf 1333088032240467976) (lf 819749693805723692) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679437) (lf 138001997799494) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 101166210138120) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 109957203165195) (lf 7969930285327948841008) (lf 1302663)) (node (lf 12819226791) (lf 1026920777309929524) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1130494776001740822) (lf 6107586579) (lf 6107586579)) (node (lf 140754267504828) (lf 6493929530858903093260) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 5972959253) (lf 8264916049926136627228) (lf 5972959253) (lf 5972959253)) (node (lf 136902151184567) (lf 13422362682) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 1130507971483648042) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522857) (lf 855765297221861396) (lf 3522857) (lf 3522857))) (node (node (lf 4362346525) (lf 105557411659816) (lf 4362346525) (lf 4362346525)) (node (lf 14161633475) (lf 1008918473160179788) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 936825693675814920) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 828759098526138390) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1140924421) (lf 126452897726504) (lf 7969786163542802956324) (lf 1140924421)) (node (lf 94569476931722) (lf 864785690750566444) (lf 94569476931722) (lf 94569476931722)) (node (lf 15906480269) (lf 16845832200) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 104465953177608) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 123151745466379) (lf 999917876880851032) (lf 5436088337)) (node (lf 105564995961004) (lf 112157300195380) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511432038939215151126) (lf 1130496975293464602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 972854491231813644) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 900805692213379100) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 868410) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668568) (lf 138004279984176) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506485) (lf 7674638249566820237332) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 9150611993433217990732) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 127553281097736) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 7969930271034297679894) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155085) (lf 109960223064116) (lf 828759099599880230) (lf 1155085)) (node (lf 103915460059277) (lf 8265042159511796252716) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 1130493675819008012) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 127556636950536) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1035951068658057312) (lf 1044957173836922968) (lf 14161191059)) (node (lf 1499191) (lf 1026920777309962294) (lf 1499191) (lf 1499191)) (node (lf 136354476007624) (lf 138001460477984) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326223) (lf 7969885229540465754124) (lf 3326223) (lf 3326223))) (node (node (lf 10478164982626875817996) (lf 8265060165114212745244) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105015575691422) (lf 123158187999296) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603345246266892386) (lf 1130525565012131902) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3473729) (lf 1044946174157078548) (lf 3473729) (lf 3473729))) (node (node (lf 55528894308389) (lf 1116998268757737512) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852103) (lf 125351439925334) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742797) (lf 1071939182068416520) (lf 7315742797) (lf 7315742797)) (node (lf 3408249) (lf 747687700647411744) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 972867685371379744) (lf 286725)) (node (lf 125905692565637) (lf 1008918473160097832) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061658451976) (lf 16643981398) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 7315693645) (lf 855768595756695560) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 123154362794036) (lf 8781442903887011250214) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 918828888023990316) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1130512367516958732) (lf 16040714439) (lf 16040714439)) (node (lf 206716307144792) (lf 972891874627551240) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14161240211) (lf 15301927012) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 105565330604086) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033349713947) (lf 138003608223776) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 675621310113693716) (lf 3408153) (lf 3408153))) (node (node (lf 103914386137229) (lf 1035913683047989276) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 136352327729216) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676963) (lf 1130517868967493702) (lf 15906676963) (lf 15906676963)) (node (lf 3211591) (lf 1071984264596013076) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 85765799510027) (lf 114361557975072) (lf 1335435)) (node (lf 127005875298467) (lf 123152416636968) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 15301689444) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 15569518600) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 126452897726522) (lf 1044957170749915178) (lf 385055)) (node (lf 7449468971) (lf 1026915280154820652) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 1130512368053829652) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007675) (lf 7010429357724455305228) (lf 1007675) (lf 1007675))) (node (node (lf 86871553228934) (lf 85767678656540) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015642841239) (lf 12214550582) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393488019486) (lf 138001058676774) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195173) (lf 828747003763834900) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 94561892663336) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 8486511190180933402696) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 1130534363252768862) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408215) (lf 6493992586751244533782) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 105562176487464) (lf 1071978764487606304) (lf 11074183301)) (node (lf 32438747504683) (lf 1008900880973856812) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124504285802504266) (lf 81372115009544) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 811091) (lf 792726996127137800) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 112159246434380) (lf 972881985465417790) (lf 1695919)) (node (lf 3288719401) (lf 12885426228) (lf 3288719401) (lf 3288719401)) (node (lf 1777813) (lf 1130512368188047382) (lf 1777813) (lf 1777813)) (node (lf 3187075) (lf 828747003226963980) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 85767678754844) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 6040502330) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517712) (lf 1130525563669954602) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440941) (lf 127553281196052) (lf 3440941) (lf 3440941))) (node (node (lf 6509830161) (lf 123151745187880) (lf 6509830161) (lf 6509830161)) (node (lf 1679561) (lf 1008918473160212556) (lf 1679561) (lf 1679561)) (node (lf 9076870068535266394278) (lf 738671705165299720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375461) (lf 909828289865531414) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4899282953) (lf 327687) (lf 972878685588357156) (lf 4899282953)) (node (lf 24741897609229) (lf 1116987273641410604) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 138002668584968) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 122058139484168) (lf 958565) (lf 958565))) (node (node (lf 114361021636748) (lf 1106006) (lf 8191291226307494019142) (lf 114361021636748)) (node (lf 1466419) (lf 136347495612468) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1130514567479771162) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 1044926382410612748) (lf 3178765) (lf 3178765))) (node (node (lf 86871821664394) (lf 8486367050803601473564) (lf 86871821664394) (lf 86871821664394)) (node (lf 96111964126363120197550110) (lf 109964048269376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 114361558327376) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 127555698065428) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 125351036928040) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 123151745499222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930564976683) (lf 747680004065902600) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375473) (lf 1044957169407737878) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 101166210138144) (lf 548883)) (node (lf 125355399856260) (lf 1117004865827602472) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013063) (lf 125351439925338) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676909) (lf 972862187813158920) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 864791188308672523) (lf 127555698212902) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 1008900880974135340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 1130534357749841932) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303956185305) (lf 127557845057544) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3556941829) (lf 868359) (lf 3556941829) (lf 3556941829)) (node (lf 11437512784544503578646) (lf 109963377180726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 1130496975964553252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277083) (lf 828744804740546580) (lf 3277083) (lf 3277083))) (node (node (lf 846763051944411276) (lf 85769021243420) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389105) (lf 8486421118188385828936) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 1130517869235929162) (lf 15638241445) (lf 15638241445)) (node (lf 3424585) (lf 738672804677025814) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597603) (lf 85769020735495) (lf 127556100014112) (lf 1597603)) (node (lf 1035927981531652230) (lf 125351439925288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918090) (lf 16643981418) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449976913) (lf 792723697592205320) (lf 7449976913) (lf 7449976913))) (node (node (lf 1187975) (lf 900825487650652224) (lf 972878686393663536) (lf 1187975)) (node (lf 11879702699) (lf 1116987273641803820) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1130517865612050452) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1711434936395595868) (lf 7969660049559096819724) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214780949) (lf 10469310492) (lf 2214780949) (lf 2214780949)) (node (lf 135802505322647) (lf 12214681654) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212510) (lf 1130517866820010022) (lf 15034212510) (lf 15034212510)) (node (lf 3227943) (lf 7969687075554907602964) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 1008900880973791272) (lf 12819095703) (lf 12819095703)) (node (lf 1630403) (lf 9150611991234194735176) (lf 1630403) (lf 1630403)) (node (lf 135805726957799) (lf 693631310173929480) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 1044925283570057238) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 112159246352424) (lf 7969741127546529169444) (lf 73735)) (node (lf 90067113590792198824411146) (lf 7379517379178834346028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432139) (lf 137998775795720) (lf 14027432139) (lf 14027432139)) (node (lf 2056439) (lf 999892582073188360) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 1026932874287022156) (lf 999907981276201030) (lf 2214731789)) (node (lf 35737416572945) (lf 1026930672914726964) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775720983) (lf 1130522263792844822) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 1044919785340747788) (lf 3252619) (lf 3252619))) (node (node (lf 50029859659795) (lf 10469408796) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638576050203) (lf 126450683035706) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944727638820388896) (lf 138001058758704) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211569) (lf 6494001592850987663380) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 426024) (lf 2617548835) (lf 2617548835)) (node (lf 1876173) (lf 13690945612) (lf 1876173) (lf 1876173)) (node (lf 9076870067985174806694) (lf 101165002031112) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 127555698081814) (lf 3506533) (lf 3506533)))) (node (node (node (lf 221195) (lf 94567060389932) (lf 7969885242734605287460) (lf 221195)) (node (lf 11068532857727317475340) (lf 8265006130714777223212) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 138004682096648) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 936853181466918920) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 126450683035659) (lf 8781623065464292442182) (lf 5570207763)) (node (lf 12282388643) (lf 15033172020) (lf 12282388643) (lf 12282388643)) (node (lf 6510288969) (lf 138004279803930) (lf 6510288969) (lf 6510288969)) (node (lf 3293453) (lf 7453277316283856453644) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521691) (lf 900805693153017884) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691372719) (lf 1026926274868330560) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181459523) (lf 122058139721822) (lf 7181459523) (lf 7181459523)) (node (lf 3522875) (lf 7453376399873705295892) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 900825483422728232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 737366) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261609034) (lf 855766396733407240) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3482023) (lf 101165404782618) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 101166478606368) (lf 1138821)) (node (lf 56628540153895) (lf 704552) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668971721) (lf 868442) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960551) (lf 91262015504392) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 105557411708939) (lf 7969930279830390702118) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 11543429164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 1130488178797658132) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410315186392) (lf 5534689831825006821388) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1237015) (lf 16643981319) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 918834386655871030) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 1130507971080994852) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 7674521155976508391444) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 1008892085552283676) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 109957203279944) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365639) (lf 1130534361910591562) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342667) (lf 891795194289324054) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 972888576092618784) (lf 1409359877)) (node (lf 26940786663433) (lf 15435874344) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263389532298) (lf 138000118751274) (lf 113263389532298) (lf 113263389532298)) (node (lf 202317522370640) (lf 972867685371379720) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1302667) (lf 12885426187) (lf 7674737344151785357360) (lf 1302667)) (node (lf 11745452199) (lf 918834384642424884) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 82471626735638) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 675616912067182604) (lf 2105581) (lf 2105581))) (node (node (lf 5972959255) (lf 7527046286976412385308) (lf 5972959255) (lf 5972959255)) (node (lf 9076626847213796245654) (lf 12885426234) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1130534359494672422) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 747678904554356756) (lf 3408169) (lf 3408169))) (node (node (lf 2214846493) (lf 1116987273641295912) (lf 2214846493) (lf 2214846493)) (node (lf 13624729795) (lf 13422641224) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 792710503452475400) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162463) (lf 1044926383081701398) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 125353386082344) (lf 828759099465662500) (lf 1237127)) (node (lf 783720904639398026) (lf 8412535047308448284716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906513101) (lf 137999849668616) (lf 15906513101) (lf 15906513101)) (node (lf 2056419) (lf 972874282441244680) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 13690830859) (lf 972891881070067792) (lf 3288473609)) (node (lf 106114751783085) (lf 112156226453556) (lf 106114751783085) (lf 106114751783085)) (node (lf 65427317907527) (lf 137999044313114) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326211) (lf 101164465258508) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 8264961085922410414108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 15301640250) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441489) (lf 936845487771353136) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391797) (lf 6494019607249497178132) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 100061598367784) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 936830091722391560) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359083) (lf 1044943975268007958) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1269899) (lf 94567328989228) (lf 8191327236412815376420) (lf 1269899)) (node (lf 130304007577771) (lf 105564659515436) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 1130485979237498892) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 936857579513495560) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 737291) (lf 1044957172897398858) (lf 10134659219)) (node (lf 1387172460461703188) (lf 868404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 138000118136864) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 127555697999884) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521677) (lf 9150485866255372320796) (lf 51129505521677) (lf 51129505521677)) (node (lf 105565935550622) (lf 8412724209487914467392) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007363) (lf 1130514569895690302) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 1044943975133790228) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275619) (lf 1008911876090232872) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177416278150) (lf 1117015860944044118) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941613) (lf 972859988789870600) (lf 1941613) (lf 1941613)) (node (lf 3539315) (lf 936849887898239002) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204359) (lf 9060401163) (lf 999895880608120864) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 7114276904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829174317131) (lf 15033253984) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076833839) (lf 108856349032456) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253969) (lf 5771837451) (lf 1044957170481479718) (lf 253969)) (node (lf 4228259887) (lf 11543461932) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 1130496974890811412) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058409375531192) (lf 6124985642184786214924) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5838921751) (lf 85765396955164) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 1026920777310191670) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 1130525563267301412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 6051225691885624573972) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 10469851164) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119024) (lf 1035937872303833160) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 65428391780391) (lf 138004280246352) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178833) (lf 127553415413782) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 100059182333959) (lf 999917870841004064) (lf 2483200005)) (node (lf 1333091880732508168) (lf 864785690750517292) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 51132727140427) (lf 138002266234954) (lf 51132727140427) (lf 51132727140427)) (node (lf 974947) (lf 891803990382395400) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 1008916276754251848) (lf 1044949474571059248) (lf 1433735)) (node (lf 16040452263) (lf 12214255668) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 1130496975025029142) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 7969669056758351577100) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972860937) (lf 8412490002516081475612) (lf 5972860937) (lf 5972860937)) (node (lf 12886417590) (lf 112156226453562) (lf 12886417590) (lf 12886417590)) (node (lf 53332690018337) (lf 1130512369530224682) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 891794094777696276) (lf 3195179) (lf 3195179))) (node (node (lf 6509830173) (lf 109955995041832) (lf 6509830173) (lf 6509830173)) (node (lf 15235375299) (lf 1026932871938097228) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 127552744161288) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 7305703369191469744150) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2751537157) (lf 126450682626059) (lf 1044931881579446308) (lf 2751537157)) (node (lf 95668988559498) (lf 900814488306401324) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062963875027697804) (lf 138001460477960) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 108863999754248) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 125353386082390) (lf 127557845844056) (lf 5436219409)) (node (lf 97318457409680) (lf 13690830900) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 1130500273828397082) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 918820090991296540) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565801250972) (lf 16643981370) (lf 105565801250972) (lf 105565801250972)) (node (lf 140752589668560) (lf 1130534360165761072) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522869) (lf 7969786154746709934100) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 100062672109608) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 125358016593996) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093896) (lf 1071938082556772360) (lf 136355080093896) (lf 136355080093896)) (node (lf 3211631) (lf 8191291199919214952470) (lf 3211631) (lf 3211631)))) (node (node (node (lf 42333143965709) (lf 109955995041803) (lf 7305703377987562766374) (lf 42333143965709)) (node (lf 130303739125901) (lf 8412616112101741101100) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 1130494775330652172) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 936859778536783880) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 1071984269159415896) (lf 10403111059)) (node (lf 34638307680295) (lf 1035927976698921014) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 138001997414432) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227927) (lf 7969930265536739541004) (lf 3227927) (lf 3227927))) (node (node (lf 10478164980977407000588) (lf 8412634117704157593628) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 1026926275271098432) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426148) (lf 138004280098878) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506497) (lf 7969930269934786052116) (lf 3506497) (lf 3506497))) (node (node (lf 55528894341157) (lf 12885426216) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 15301640278) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 84664543035400) (lf 7315742765) (lf 7315742765)) (node (lf 3424633) (lf 792723697592205344) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 999889283538255904) (lf 548869)) (node (lf 94569074278532) (lf 1026932871938015272) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 1035951066443415642) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 891797393312530440) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 425995) (lf 936849888703545382) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 8265060173910305767468) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1130514566540247052) (lf 16040845519) (lf 16040845519)) (node (lf 136905775456473) (lf 999913472794427400) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220629) (lf 15301640203) (lf 1220629) (lf 1220629)) (node (lf 65425170161687) (lf 7527172402059630149686) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357961290) (lf 16846225440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 6051207677487115059220) (lf 3490073) (lf 3490073))) (node (node (lf 86321998758028) (lf 1116978477548617756) (lf 86321998758028) (lf 86321998758028)) (node (lf 175926222913568) (lf 918844280918343752) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789605) (lf 1130525565549002822) (lf 15369789605) (lf 15369789605)) (node (lf 3227975) (lf 693636808134836246) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 85771235573788) (lf 118759604551712) (lf 1597579)) (node (lf 819750800901554310) (lf 1117015860944044072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 136354743648356) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040706222) (lf 130849265942536) (lf 16040706222) (lf 16040706222))) (node (node (lf 647199) (lf 9329000506) (lf 855785096081817648) (lf 647199)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 1130514567077117972) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007725) (lf 7305577262904345001996) (lf 1007725) (lf 1007725))) (node (node (lf 100065692762246) (lf 1008892084880736284) (lf 100065692762246) (lf 100065692762246)) (node (lf 100617327796375) (lf 8486529194683838267446) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913148743045081579550) (lf 1130507971215212582) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309861) (lf 7010456383720266088468) (lf 3309861) (lf 3309861))) (node (node (lf 10671579287) (lf 864785690750451752) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 1008916274808094792) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777123) (lf 138004683096174) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424599) (lf 828752501456273430) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1220741) (lf 105557411561483) (lf 828753601907441700) (lf 1220741)) (node (lf 58827831877675) (lf 94565113954348) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249052440094493458444) (lf 137998641561608) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 811059) (lf 101166478606344) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 112156226453515) (lf 909835988728627270) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 918844280247222324) (lf 35737416605737) (lf 35737416605737)) (node (lf 14497235092) (lf 1130514567211335702) (lf 14497235092) (lf 14497235092)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 32437539397651) (lf 85767947190300) (lf 32437539397651) (lf 32437539397651)) (node (lf 16644571321) (lf 125351037157434) (lf 16644571321) (lf 16644571321)) (node (lf 12986944728738600517664) (lf 138004279935018) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457325) (lf 6493992585651732906004) (lf 3457325) (lf 3457325))) (node (node (lf 6510092321) (lf 125351036878888) (lf 6510092321) (lf 6510092321)) (node (lf 15369609417) (lf 1026932871938129996) (lf 15369609417) (lf 15369609417)) (node (lf 8781695141208057757862) (lf 747678904554258440) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391845) (lf 936849887629803542) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605864921497911300) (lf 1105960) (lf 127555698196516) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 11543199788) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 138003205521416) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 15570763784) (lf 958517) (lf 958517))) (node (node (lf 1204243) (lf 704523) (lf 1044949476047454278) (lf 1204243)) (node (lf 3691421747) (lf 704564) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 1130517866014703642) (lf 5973401673) (lf 5973401673)) (node (lf 3195149) (lf 828755799320117260) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 864776897476165660) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935505438) (lf 918839884214009920) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6778806339) (lf 138002669437008) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 7453340371076686266388) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 7114014760) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 125351037190230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 765694402843820040) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408241) (lf 1071984264730230806) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 936839987327189024) (lf 548899)) (node (lf 1026915284114751620) (lf 13690830888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 15301640282) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906480301) (lf 999883785980035080) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 900819990092513334) (lf 7674737338654227218470) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 1026915279752052780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 675621316220600340) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956185273) (lf 1071975465952673800) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 1106026) (lf 10537312403) (lf 10537312403)) (node (lf 11437512780695877238806) (lf 918834385313693750) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 792723702625468452) (lf 6510321755) (lf 6510321755)) (node (lf 3293467) (lf 7010438369321756573716) (lf 3293467) (lf 3293467))) (node (node (lf 103364630315148) (lf 10469720092) (lf 103364630315148) (lf 103364630315148)) (node (lf 141300197744825) (lf 918844282260521032) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 1130522267282505802) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 747680004065984534) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7158066364012550996100) (lf 10469212171) (lf 936857579513495584) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1117018059967332392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 137999045009434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449976881) (lf 101166075904008) (lf 7449976881) (lf 7449976881))) (node (node (lf 1302673) (lf 900825487919087680) (lf 999900284157935664) (lf 1302673)) (node (lf 11879702695) (lf 11543593004) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 1130525562193559572) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105595) (lf 8191020978444014092300) (lf 2105595) (lf 2105595))) (node (node (lf 1543675913) (lf 774704901304713244) (lf 1543675913) (lf 1543675913)) (node (lf 7010591510958326464662) (lf 918839882200645690) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 1130522264866586662) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 8191048004439824875540) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 1026915279751708712) (lf 14966579351) (lf 14966579351)) (node (lf 1663171) (lf 125357748158536) (lf 1663171) (lf 1663171)) (node (lf 131407277777095) (lf 76967961526280) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 6494001593950499291158) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 112155286634507) (lf 1044926384021225508) (lf 188423)) (node (lf 90068884478223274941366282) (lf 7527091331768779194412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 137999044263944) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 127554757672968) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 112157300195339) (lf 127556637884486) (lf 3288473613)) (node (lf 4362477609) (lf 1035937872303685684) (lf 4362477609) (lf 4362477609)) (node (lf 48934106488855) (lf 1130525562327777302) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 8781343810401557757964) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 7527091322972686172188) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 7114276922) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179345) (lf 1130507971886301232) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260721) (lf 828753600833699860) (lf 3260721) (lf 3260721))) (node (node (lf 2885984291) (lf 100059450884136) (lf 2885984291) (lf 2885984291)) (node (lf 1679493) (lf 8412724216084984234060) (lf 1679493) (lf 1679493)) (node (lf 136904835916005) (lf 855765297221763080) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 7969849206241004863510) (lf 3539301) (lf 3539301)))) (node (node (node (lf 352267) (lf 94564040146951) (lf 7969930278730879074340) (lf 352267)) (node (lf 11068532859376786243596) (lf 8412580083304722071596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 666609718516678668) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 972881979022753800) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 7114276875) (lf 1044957172628963398) (lf 1812127763)) (node (lf 12282388627) (lf 1117018059967332404) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 1130534358689366042) (lf 8120967257) (lf 8120967257)) (node (lf 3326221) (lf 1044931879968833548) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 900805693421453340) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 12885606464) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 138003608961118) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 7674737328758622568468) (lf 3244351) (lf 3244351))) (node (node (lf 1351717) (lf 918839882200645672) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 1026943867054456918) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261609002) (lf 891795194289242120) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539313) (lf 855768595756744730) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 909820588183601184) (lf 1204357)) (node (lf 56628540137507) (lf 123151745499176) (lf 56628540137507) (lf 56628540137507)) (node (lf 1044953874766045382) (lf 16643981402) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7449960527) (lf 96760244731912) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046280383705464964) (lf 109955995090955) (lf 1044949473899970598) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1008900880974168108) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 137998641659924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315186360) (lf 5682263784414951669772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3691175955) (lf 16644104312) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091751) (lf 112162400469046) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 1130512369127571492) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 7969669061156398088212) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 123155772080156) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118384) (lf 1008916274136924232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808365607) (lf 972891876573773904) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391821) (lf 936831191234117654) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 3489988615) (lf 999910174259494944) (lf 2483101701)) (node (lf 26940786647049) (lf 868392) (lf 26940786647049) (lf 26940786647049)) (node (lf 112163810721930) (lf 138000521404464) (lf 112163810721930) (lf 112163810721930)) (node (lf 202317522370608) (lf 127554354970632) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1433739) (lf 109960223178824) (lf 7969885249331675054128) (lf 1433739)) (node (lf 12819226795) (lf 100061329932340) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 137998775877654) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 6051207673089068548108) (lf 2105533) (lf 2105533))) (node (node (lf 5972877321) (lf 774704903586414620) (lf 5972877321) (lf 5972877321)) (node (lf 9076653869361651826838) (lf 918844280247222330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690051153) (lf 1130500274902138922) (lf 53332690051153) (lf 53332690051153)) (node (lf 3424553) (lf 792714901499150356) (lf 3424553) (lf 3424553))) (node (node (lf 53328528793629) (lf 11543085096) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 136352864600136) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 891789696731021320) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 6494019608349008805910) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 125351036780555) (lf 7305703376888051138596) (lf 1368199)) (node (lf 783720904639398026) (lf 819749697295401004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027432077) (lf 138000118136840) (lf 14027432077) (lf 14027432077)) (node (lf 2056403) (lf 999895880608120840) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 9060434006) (lf 999913478834339920) (lf 5435957257)) (node (lf 106114751766673) (lf 1008918473160097844) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 1130493676758532122) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 855760899175350284) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 819740901202378780) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 126450951569466) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564909264) (lf 1130517867491098672) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424565) (lf 7453250299084138692628) (lf 3424565) (lf 3424565))) (node (node (lf 3422904355) (lf 1008906378532012072) (lf 3422904355) (lf 3422904355)) (node (lf 47833655337027) (lf 123158993305676) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355080093924) (lf 972858889278226440) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 7969903249436533407766) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1400971) (lf 11543085067) (lf 1044957170347261988) (lf 1400971)) (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 1130488178260787212) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 972886377069330440) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1138778) (lf 8191327260602071187536) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 16643981364) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885001) (lf 138000520839200) (lf 16711885001) (lf 16711885001)) (node (lf 3260687) (lf 7453340366678639755276) (lf 3260687) (lf 3260687))) (node (node (lf 51129237020685) (lf 109961632350236) (lf 51129237020685) (lf 51129237020685)) (node (lf 105565935485086) (lf 8486511185782886891584) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007331) (lf 1130517868430622782) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 7674755343157132083220) (lf 3408193) (lf 3408193))) (node (node (lf 29140078370853) (lf 1026926274868150312) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 15033172054) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893035) (lf 999881586956746760) (lf 893035) (lf 893035)) (node (lf 3252619) (lf 972878684917268506) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 85770966990876) (lf 127555160375328) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 737320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50032947060803) (lf 136354475212896) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 114354578259976) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385041) (lf 9060433978) (lf 1071984265803972646) (lf 385041)) (node (lf 7449485359) (lf 8412724198492798189612) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556937) (lf 1130500273425743892) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056315) (lf 6272559594774731063308) (lf 2056315) (lf 2056315))) (node (node (lf 84023517546408279781031942) (lf 819740897712603164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 1035927976699150390) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034767) (lf 1130534359360454692) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 6125012668180596998164) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620096901296) (lf 109958277054536) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029808136231) (lf 1130534362313244752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 1071939182068498454) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 100064618266664) (lf 127557845057568) (lf 10000375941)) (node (lf 1333091880732491784) (lf 900814488306352172) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388921869) (lf 138003608412254) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 972868784883023880) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1026930675263766600) (lf 8191327243009885143088) (lf 1695879)) (node (lf 16040583343) (lf 475188) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 1130500273559961622) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 6051225687487578062860) (lf 17249018049) (lf 17249018049))) (node (node (lf 5972959241) (lf 864776894657495068) (lf 5972959241) (lf 5972959241)) (node (lf 136352328261814) (lf 112157300195386) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 1130514568553513002) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 936830091722489876) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777233) (lf 112155286732840) (lf 53328528777233) (lf 53328528777233)) (node (lf 1646787) (lf 1035940071327055948) (lf 1646787) (lf 1646787)) (node (lf 131407143297191) (lf 675621309442588680) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 7674638250666331865110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4899020805) (lf 9060565032) (lf 855785095276511268) (lf 4899020805)) (node (lf 1417261) (lf 918828887084318764) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 138001997414408) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 111063023042568) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 126452897726550) (lf 1071975470918910040) (lf 11879456909)) (node (lf 864788446912544912) (lf 123151745466420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 138001058578458) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7453223273088327909388) (lf 3383707) (lf 3383707))) (node (node (lf 711654513434574986) (lf 85767947239452) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 7527172407557188288576) (lf 1564735) (lf 1564735)) (node (lf 140752589619408) (lf 138001461477438) (lf 140752589619408) (lf 140752589619408)) (node (lf 3359031) (lf 1044931880505704468) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 12214255656) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 126457528238156) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080077512) (lf 693636807732150280) (lf 136355080077512) (lf 136355080077512)) (node (lf 3285391) (lf 8191327228716233981974) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42333143932933) (lf 9060401204) (lf 7674638259462424887334) (lf 42333143932933)) (node (lf 97318390243469) (lf 9150485875051465343020) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1130496974353940492) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 972888576092618760) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013723795) (lf 15033491552) (lf 1071984269562069086) (lf 12013723795)) (node (lf 34638307680279) (lf 100062672142390) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398212635) (lf 138002265882656) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277079) (lf 8191327223218675843084) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 112160655638556) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 125357211287616) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603345245797105700) (lf 1130534361105285182) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3522881) (lf 1044949472692011028) (lf 3522881) (lf 3522881))) (node (node (lf 88253503491431971867082756) (lf 918844280247222312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166964745) (lf 126450951569494) (lf 48933166964745) (lf 48933166964745)) (node (lf 893029) (lf 747682203089190920) (lf 893029) (lf 893029)) (node (lf 3449251) (lf 101166075904032) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x354c8a58d50a3b717ac1d18503085d45be8a58d869537039c077919919b500268cb8009153645ba8e6cce3229633928e4c4d71ac1471604182d30dce344e404874c953746ac10882bb00ae1acc18b837306f6089c1be80b5018606440d881a9005a072c0ed818b0872344c54d8cf719ba32046888d371ab2354c0b5850304ca24e254dc04f2392471454d826104c631ea8e2c04f1a3247348e251c98d66062c63f8d0d19b633d469f8d4504ce05ac28189389a2706b405a8211239232f2004c2bb00ae00240ed8d1322df45bc0d691daa3bf1bf48eec7f70de9476e6608c5b026633e28b7c2bb0d661abc8b751d98c6231923a8c6d30ea1475e3188ce6a3ab474c67581a31965474e0cd819f199d474600383e6a39f17ac66351c180da01bc66d51b38082081a004c2bb0d661abc8d981ad001232e4678813318a500260d6800919ee32fc0998c5890df17ac2818a1c8013465c15d8073237e002443781cf035206b40d8819101861acc358828d00ae098468991c0a397135c08f51c180e618c46608d67009e2a6c8c78d62a33f0aec02b8d13862e089a437c2bb00ae089c18b8d3880131acc35882bb00e646fc1469197003200a4016919910de344c05780c3032206c404b8093087210ec0b38009035a4702004c0292332072c35986b1057646fc146806f054a472c0278009239a33746ac8d5301de11cc28185eb085a467c0aa470d8fbe1c328e6c23704c2318454dc2a500de11b42f58a9b049e1cf436486f30152036466a85031a0900266888cd719e2347468c80ef01b20022689c2bb06f60c5c6898d4d046e316a8e5c6b30d620aec8df828d23920dec18b8329198147260149199005a030c0d881ad087232fc65c8cb3198e333c13085eb0a062a6a8e0d1c1197921be35986b1057601cc8df828d232e21bc18b89b7146e34e48e3c24713d521be0149199005a006435986b1057601cc8df828d06e645cc1bd837d012e024c0618191036206b421d81670872471c65f8cbd196e333c65c8cb3198e0a7c03780d908e6140c130886f2305471e02791c123864716152806f1aa6346467f8d9104c203642399182a38717ac51b51c199ea34dc66d8d451a7e036414f806d01de00262398503001146fe0f1825ca37b07ec5f751bb871a46e618b8372a36f0bec1be91b0a287450c16951b58536014405491830dea0df436683730e5a0bec10d51b386f60ddc18b839ea3630b4c8a1821aa35f201c39451ad90121c2a8d5c6b30d620a4414a8077056e469a8d4c295234f077412e51a588fe14ca8d1c8070f0546862318053033e02a437886f50d8a1b343ce8787092e14741f246cf90121bca004c1550e161c3436486cf0de61e4c05480090851465e8cb8d70a33f1c343ef8792a30302a48c08718a33b01d40b0517da2fa05ac0398c8ca2eb1964326805500ae0cd48ba5197a32e02f48ce5197a32e46766848c6d233a06b48cd519d86f60c648cdc13319a546660d49168a32f03048cb8d0918da04e40998cb119a603d409151978632334c684813318d946563ef872ea32710ec214519190321fc2108c0770421463e2278434a31b1b4c39847d7901e1f5a8c5c3190245462639880a90da61be2108c2b704b1082610480190421461603a918481470294051918783a2086a8c2c0fd02c9460e16980a90e96460640386f0a2ff0374169874b0d8a1bc4054846108c645da8bec16702d205ac6588c8d22f700fc049517988de11ac8bbcd8b229636528bac0bb017a0dea8b9c0af01620dea8b8c05705761fae0ed82268db31b643f5516f873e0dda8b6c059075a0fca8b5c01b005a081a405c80b0d5945a603a8164a2cf120c29943758906155a1b9c37501820dca3b1c0c306ed1b7636e87628dbf0d4c3b286df0ff21a0289ad1350ec9079e0f281e70cc1459627b91638ba61a528b0c14b02f1457e3fd8755901e1d528abc1b122b20dda2a4c6ad0a92455c406515d8cf21afc19d8698a2b7077c017475f90321d7a8acc0c50a61455e40787baa26b20643a947ab85ea1d5e35691350ead1c4608e830c8e0f1eac40c87108db71b6c383515580ca139c6fa515390321eaa3d1c8190f451c4e38991518ffe1d5a8a7c67509c6047426d4257856a095a8a6c4f50d7a1a523dec67f096315143fe87ff0f79129e25380b30961452e03c847d076a10e28a4c0f50225451e35e869ca28b044c014820ca2871ca4403874aa2830d5c35d513f87f639ea89ec05907dd16ce2d485b30cc144ee05c80bf005d44e62ff86650b0244de35687c9226b1ffc40841df83be0784330513380b211f41f75131890e031a897c6770d351ed640387b4a25b0acc314512b8aa61aea894cc610a0631a2218c079075e10c2296c47700b2101c1d683f08a5314b406185288863113423a8430a24f0d6c35d51258cae448e1ac86baa243144435184230bf6141c35687ab223f2064405511d8572096288dc6630d0215f488cc7fb0f8f203c3e351178d5a1d1c3f68812a22b183c35d51138d461444211850c8d07198c33684e90d05057e082815ea223198c2758684a21f198c3378682a21b12f425f802ea217185c30c80a8a213180c1658638845f078c15a822ea20f143c351851d096a141a882c6010a2a1112881d103161213ac58d510389c21394585467f8cc619fa880c491092a2f52201c3df0805) (ReplayFast.packedGroup 6 0x10e43138be1101233fc684841b0fbb1f7430f45218dbe2d6c674807524d649a407b816322d2059c0c881ab0a422cb408e8c028a4331d465b8ccf189a01ac066804d180649ec5968363182a14742909181a302072294fc7df0ded4a7694e8cb7027e313294ec137026a314294dcccd1a0604cc6334ce9a52e32cc627813719be33a467692998d260d0a94bc05501ea049a94ac2b323dd4a4e3138cd2a5230abc3f546df8dbe2d6a947c38d06e51b7e36f8b2c9a9b01d40b281610d6600a400b80f7040e09fc0c7406980d2348a3d6c80f0f591d962e785908dbf0bac34f8765185a198c33786de8ecb0bac57a8667146e1a7c1a9876510321d4c9478d5f19be06a41bd82bb05622bd46928d4d04620bca947c6550d62195c57a82f305ea07bc0fd8107184a164434984c68ffb1ffc3fe528d8df202a2945cce124d6330a944d26b19bd4a1e33382e905e94a1621c8d74a507097469d527b86fa49ec5ad5281a4f62cca93fc051230e086c8f98cdaa4fb0e3466f527b965a0d845c1527984a61cfc3fb872d24ef47c493ac5930c4149ce17482f2a4e335d42368d7ea4db01d4936526f83520dea936c25b04b200a40609168a4d7069c8c2526980ea03dc0bf8162a4cf04cc932c12f192d498e15f91ef88f6189a161c2c3136d450e66d85eb19c90b0e16082c30012450c8f742c3a2860b0c4db91ef9a4a08d462d51c9a252313a161c2bf05860dec8a183290c4616fc1668cc11ade472454a42cd890e189a161c2bf2286084416086b30d5e030c0c881a9035a06c431591c1073e47bc2df837305f629d46b08d6f136e11bc16182cd1982337c26b80ef23bd498623d80c6a3970a6414d8d209537013c6a28d3d1536068c8e5522d874600428a1c2c1228601a415f925d24c20c5c9165261a2860b040349255857e49541bd525f88de11ac914525d835a0c641bd5259857e189a929c0f7233145ee05780b522f5470e8e1925318e605a463b525382e205ac64a51c3992e33540b78c78a36b32640968cb8a287450c8e18211243e494c00b91992382462c92c91b5046a48bc6288c4d008a496e0968c46a4a7494c92d918b80aa06b48c5525b8422494c8cc91c123860afc90f914324b246d411a8c4f0c4e120424391291539496662b9257a48a33d28dac2bf03a249248da5253a3860afc92992558186189a929c02923860afc90f9143053601441bb837d040e48bc41991832493117c3135143a3860afc14d8211032202748ec837b06ee0bec18c837d243645a40148017040e48bc8a180a2a48f33fc0ca8cc6a3871b140c891c3243645a40148017040e48bc4db521ba43632cc0c98cb6a3871b140c88319230a0dec06291c3033e064c2998d04a387470c62751d9832233d40c9819519b6461465e51c3846a26da362c2c10d892aae12780a90d9e1cf2364c1b10a651b168e1919700d247ac92386c908da11c436246c9a32e01a48f591c3248e0364028829f0012492462b806f0152490c37986c90e7a476414f82c903a201bc32a864d049e17ac63086c52296167c2e68aaaa3b30744037829f04be46ac12785eb18c2463c8ec524980ee0adc12c825d04be46ac13b8029039648bc8cc91b500da313a923c0d9046a491c03b82b704b209748d5801f005200b48cc9249248201b40998cb2a493117c233846d08e610e46c68d9101c206c40635247a492491c2368471249e49460998cc6a49f452c926c1331989492e69f914b1a7949260379244a48f08d406c9243248b04cc65e524383a246d48e38a36a38701a48cb80090caa193490f8c51046a470c67f914b0b9a33f42cf8a34a38701c423691c319ea490603b82b704b2097412f81cb236948fe21a9221087600cc042523d83a2167c111523b815248e68ee9186a46f1fdc3965235997a32740978c56a45f08c411a8c52a44f18c468051eb835a0c6441646e38fee1b8a416c05502511b16630914b18bd01a68cb829f0012489c034922f00aa06b418c837306f60df405b80c5056e3484091918519b233cc0c9922b0d6600ac07a84391936062469581690bd620b44c680a90a061bc469886c50a5e1c6429a81c880d301a4036806f19b234840d491eaa46718c469652318bd634aa917c009245b32ec679813318a948ae2368471245334ac8a58d28a3bf013c05491df023d489e06a8c54a44b20643b2522381860dea910c079229610d4642844f1b09487e06c80d518a1487633382f322be1a0290dc1950336335290ccd2b0b3e360290bc8090dcd485617d9186a4273364672859f2296338a88fc64b0d5a447c3f852119b0a459c6cd51918c9646443e2520f8c2a3052906c0e12417010404952098e56481e404873ca3bb4774396520580a247c2901c19302d602a404292018de2201c37251d180661b4c033821d0dc2003c362878307cd463e23a918e8e5311b42388d808daf1e2c05486d70df51b4e39487310d8a1b4c370878923a11b3636691ff8dea02a28fec0a90de21bd436286cd0dc21e1c8e8d1d100cd47ee3fb8786a3f309dc12c51f780a2014c69451f5853e18c46968d8523e211c439886d30f120f9c1d191a51b1947ce0e5825ca3e3074410e518f80e6463a8f7c6b30d5e19643268335073e0dca8f6c3a309ae0faa8f5d169056e47a6014825ca3cf014410d9187039634dc8f2c2b704b9478e236847123c3)) (q (ReplayFast.packedGroup 6 0x6448c1825f24da32f41238b34a61349ac0d58ccf25be06a466182a7196e034c0a2851f0322030c06080b5009a4bfc05486f1100e1b949828c7500664ae464880f702c6059c04280830876097c21a926d198e32f42f59292884349ac65b80c3016a00ac07380f7087200446488cc7084205c40425305a4d632dc934813919214bfe037806b197a4ba69718c74a5bf11ac2378cc72296331296ec1a9060649ba958c1a924df04cc67d51a79a9e0c0c65f4d798542074403786f70e5e02a411185930c3618ac8bc8da49a0f0ac49374c9999323282681d27b166532866508cf88d9f004405486cf0d8d1d063dc87409943196432681390266328466080f500aa049409381ad0661326696f8233046a19f464c8297054e0a846888d0704e234ec1c6928f1a064ac494d4d119a2234dc03b91a699334b7c11a867d0d661abc64c8cf7027204cc64f8cbf25d64ba264cc67d193235e2683cd1519e24a3c6834d799a0604e409f8d071af24a3e18c928e9af3328c2628d789a0f04cc94d8cc3071a4ac2681ccfb071a0d1a64cd2df046601943598c99020e04f409c92b91a06341c678926b04e2062466a8cf512260d348e1841312b5326633e834719320d7c33e86590c9a4b7464b834326120ce296ecc990cfa4b7c030804d027e0d0c1be827106be1acc32c864d05f60ce493592ff260a4c2464a8189195e0d3448992f12386039c96e5309a4d61acc02280f50226062c03980df04fe025c983c3cd04114c1664e8d45260703d497852ffa4d609c48e0819706fa4bfc9818c9d098a350a981c1d126030da43b787730fee1ee439686f9044602a42c98473225a45e297fc27106fa065c22f91c125fb02a437b92fb8fbe1dc41b452efa5de33ba138c1dd04e1326633e92df046601840268c9919e204cc0cb8cb900aa49ac07a8cd725e2347497b82fb068e0df497d80c302494bee03683690ee61ee437c80a908e64b848bc52f9855a189a97bc055024d4bd621c8d18a5e7031425752f180aa06bc09252ef869a352296ec19d00da4b7296fd2df1a5e04fc67952ed855a3482975c0f523154ba61cd8346a5cf1dd43c552e5871a0b82971c07304e6096296fc4c525bd4b861598626a5bf326c09c8cf2a5bb0d940a987730f721c3a96dd20101514b6637980a8a5af34dc1a68d4ea5ab01dc36f52d3921e0e1a138c07704e2096a95cc12f25714b4618b839aa33f076c8cf529ba53a4a6a967c34d02a54b3606980cb19ee33c44898c78a5970d3412645098a1e12d428e8508a593147460c52c783524b161588376a587189c6ae52c181824ada95ec06f0499058603a86b3055e0b6405780df02c245a407b818ea5670b1c1c351bf80ea1acc00b80450082063c0b14d4d851a0a4c06f8d4c8a3f01343ee926b00ea056c17d8a370cb21934959837d257a03040618191035206ac19c91bf00c2305448892c1027204cc648928b199e32f407b82a302c60da40b387730f721be439080a90a3e0722960c04d24d601d465b8cfb1a0a33d409782a3192e0da407b877302c61ee40b3923f8df21bb4054846508d611bc91f8cfea57f189c68452bda5761f723b3c80f0ecd4aee8b480f724d6499c64892b9827232da959c7dd24d6056c32c864d25660ccc19a81a905760dda959c7dd24d64aca95bc0af05c14ace94e929b25624ad468352b182664ad466847dd989e4ac466e8a37046e335c67687dd192a011411a8cd903b6163410652b1989e4ac43ee8c9500aa03d495980c102494ace3ee8c9501ea28dc35992b319b208cc66b80450226062c06f92a6a56b1a4c1a352b382b60c7466f52b1996604cc66a52af8eea1bba956c05908ee4aae1d683eea5531d043dc86eca417037c13f82d8a36b103c1fa4d4d855e0b82489c07301be09fc905490f8ffa1de23eec521189d1b7e0f182b504b9148609c8cd482b71acc290815b192a06244ce810b15e9174629a852882b728dc36f8b5b0a42244c0ad8b2c86c71d0400887b90da1056e93580750d5e1acc93d928106be0e6c4878363122217446a680c1018606ac667815b197608b48df9291044e164c65e8cb9005a072c57a81f70872093c663873d08d6189c40487dd19a5056e93585d11a9a02bc06080750d5e1acc93d928106be0e6c0ad8163031e46d435786b324f64a041af839b254f09fc16e415b815e49ac6488075002e056c8da899d02e231d413f80929a9b49ac2e886af0d6649ec940835f0736243c8b48029254a32ec6a691b5997208cc62645d18d5e1acc93d928106be0e6c48783030ba245a401491b5254b0abc11352a38d024a8635687fb101e20322e8c30300ea243c35980c10ba2063c4ce81630052089c64d817118f917460d580c3015e0304181926b00ea1abc359927b25020d7c1cd890f0ba2058c0148017044e024c04a827f1a162bd40fd83cd1849174618185d1236b04b464d45d18d5e1acc93d928106be0e6c487822d25222bd42e88aaf03ee46d22e8c667121e4a4418182eb058202442e88c2503f60bcc11c8ce98eb21ce63f687388ba32f8432a86b10b2217442db8bb5095612446018d9b09ae3612489c5210dbe2d6c487927b25020d7c51b86b30d5e2cb41b18c15122624441cd8cd524d632dc1818cf3055e08b48df9291044e164c67a8cf1005200b40e58af503ee058c0b28aaf049e063c06180910e7a) (q (ReplayFast.packedGroup 6 0x30c060804d0dda08742c987010c5632fc669859f198a452c663846d01521bc4379880710121b9439e8373197a0d342f582528e031bfc1098cb300da330c0c886b30d5e0b041cd9281262e334c30d83a88dff030405a81cb03a2097465e46ed809a016c0d781b11986084c6598cb701a601b432c864d0672064406180c10d661abc39887b90df21bb41cd928122164a4a376c1af00b6084c6598cbb0362330c15381910e621ee439687f70ede1bb41b98cbd069a0d9a1b9c213035e32cc0368cb701a6030405a825925c6097c6688c7480b70644060804d0cb2193408a8133261e0dcc02d835f054e0c0c19c86ff0e022c0c06591950e1e4c0463c872d25c61fdc67a876f263146561af8115042606ca581c19106060a9c37f870100da030c060804d26021cc43dc86f901524afc3f9c46d08e24a9a387c3030dfe1c041af86b30d5e0e6c5b9930516051c0615382130322030405a927f0e5a1fdc3b783688dff084c66a8233046a0c0c67b92fb069a2c0202dc13300b633ea368c5eb1a750ea6154804d01aa02a437a87f70e5a087430a8b8280b704cc1c08d05261e084c66a83a900b6084c66a806d0322030c0608cf9071a33dc06a92bf19ee11cc920924319e90ea605780c1046a33e49728cf686e704cc109932707020dcc66a4381836233ea1b9c37d261e04cc05780c12656030408a8133264e34141be930f01861964326805b06720dcc94180ef00da064406180c1017601341c08d7701ae119405486f10de61bd440388090fee1b84363870b0f221cb410e85930c5635fc2cf8d73229635d4281815502ce0ea41d0800707570fc41fc8066875302bc05a804d002210a401880330876025464143818dfe0c24180928301de01341d4821d0e621ee43c483ab1aea11ac28183808757030c05a914b087235cc1d084d708de0faa1d4c0c3018202ec2c9862b1afe167c6be91b51ae50e0661c806d0322013434f86f90da21c3c054815501aa059c986838100221ddc1d483ab101e1fcc32546ffa50603bc0c8804d0dfe086c39887b90e02047c26b8d73229635d42818b248dff030c060837385524c6a02dd30f0266030c060837305f6016c15492be80b7013407786ff19fe140c235806d022a064406180bb26021cc43dc86f90da21c0438780a9023e055490f80d700b64a6c26b81671a0233f4966840d039a0fbc1d080108dff064406180c1016a452c21c8cfd005a135c12e811f19ea1bfc1509195230d4c9e1be930f0266045410986590c9a0d7c1818339164a49ec9938cd5260a277c05780c1046a0b846ac530586060a9c08a930525354cb60e8834d2653097c126530580da4ca467e932d260a3402996c191015e030402680d708c602a437a87f70e5a4c04995c23505c233da994c06d032201348a58cff0a52109421185350a9e340406b80a90de21bd440387f70f3a1cb424b806526014c9e1af81150426146c0d95325881a12ba991cb2526430d845a8531f808a044a98cc34d06c94c5e06180c10c4d4c3605780b5006200cc95c8c82a507030405a81cb03a24a0a982c54f0a514ae622b809499a300cc66851bf8b2618aa668c16b0105325e6a482711a3d084e1098cd1261e33440d580c301824b5498b88db261a325a46dc6af00de01ac0388cf518fe34fc925918f09ae15746a0853f11b5325e96a8cd1192e04cc67a4c9799a206a49358191016a013498292b9026633ec98c8c97054600cc07b80a902c61bc40b388070dca020c12f8265237e33c2982c0cb26094c7615182991a9d4c6e3138d7ea63331e49348c96a60b051428f80c30182034c06b8d0118f2463c9828cfea37f076c8df8206a62f33440d5931582663412989c0c3018211a42368d871b4a4c462df862aa61f04cc679530d88e6189c8bc530b85563522982c5eb257d343696a87eb1a194bfe0998cfe8fd7030405d87ea9b1316fc2108d8899a3084c0a2851f24d632ec96a8cbd25ba331c2f58cd119a54b7606180b5247f0ebc21c51f38b2608a2668c42119a135e61b4888d86fa0b82210c0c3018216c43154213828a147c0d581a924d6064406080b5009a1964326821306724b746bc8cb71986333c06982a725be223497f9305015231d437886f30dea00cc40388090fee1b94363872d23e608cc65c8271197a0744210816302ce020c1238b00a3e7030405a9187043647cc65e488da4d606a46bc8cc3054e32dc06992dd0cb219341098339028a147c02686b30d5e0e6c65f823506fe22349854d799af248fc958c0d3243e33da91fcd79247e08d40998cf6a47f4b740d5926b0322030c05a804d25620a9c95c8133192e341493480f718f2058c035816726021cc43dc923ea603030405a9187043647cc67a52fd88e645e26bccd7925ba49ac0d486590c9a084c19c89dea3bb477411052a799fe452c67e4d79818202bc1708233254e4b740d581910186030405a804d06fa4ac41538d7925fa343468e92e304ba31ec0e5806b26014bf60d582711a8a09c40c880c3015e030416e862704fe352463f847300d64bf2984c7df0ee14bee67a827119e14a9e05780c101a6032c67892a718f135e615392dd028a147c0d581910186030402692fb1af14b7696e81450a3e06a4935804d0d661abc65b8cc301a60a9c984839b234e08d41bf88b5261749ac65b81a919860dfc0d58ccf25be) (ReplayFast.packedGroup 6 0x3302183c05b060e2cd46a780090842356a59ac3070186030459a91e325852e0e2f58b5a884f0a8c1a6800d001e05642138252966b084c02d92d523820c1c69b82a30322013405486f70fbe1dc4109830719ba016c0c880c3018202ec05a8cf7166a35640d78133197d2cd696a8d3705460d345a8836b0a060bec6a98439005a089a183c0c30182189c1834a67809a47f23f5c34d16690c1e5c18d090426016c5c1800925aa45e467d8cf50fe633541a68b830426016c96a91c10322013405486f70fbe1dc41b582fb25aa1acc35887eb19e20a341308a6685ff0c1c17f911ea39b452c6c84d7189ae477a686c05b25aa34ec10991c1018602d40268037039e004412783a10bd64a125c1c05b25aa030c06080b50d661abc358862700120e6c95f8b8306fe0b3c6bf8d3b1abe343401681db08720a346ba85eb1365343602d80c10176089c18e92a69707016c06180c10c4e002435786b307364afc96a917904261ac48e68b8319de352452d828d03b6016c06080bb044e35c418e919a9707084c02d92d52382064406180c1017602d40268b83230608dc96682271a1a4a0401681db0bd64bd2966c21300b64b548e08191009a2e0c05486f70fbe1dc417d8368a39b084c02d92d5238206440268d7f170647348c14b838c2e2e0a95fc2c9059627f28e6c237239a4a9e0998cc28e531ca46c584691b294a666bd81af19854a4e37880a8a4ff463c6ba4a5b86fe0d3452d51cd9a2a357c18e87eaa2f34c7414e8d3a80b7030c060862700b545be8e08cdb03a22c0a387c46b08de4732380cd5b0b5e35421d4c34d1695049e235846f1aea452c6b9405b80b606b4093837386e60aa41558d2686e734d41538d7e824f1c3c02d81ad06e6084c0c880c1016a01340938d3519de34246bf8da522f201b405486f50fee1cb41d48d4904ba072c0ee8d1f0466086c09f82fb1ae2368c94c8da68753084c677806d032201348bc80a90de6202439e870b018602bc05a834d03a2093412f917d02ae140c91f8d94824f1c3c02d81ad06e6084c0938d311af633ac1d48d45069a1c04236847119a345bc6c84701875235140e8821319d601b40c880c3016a013405486f310121cf412985eb247e36421d4c21319d601b40c880c3018202ec05a804d04ba00b40e581dd087234746c88233006e11b458180a90b26167c3788d87100e0eaa093c70f00b606b435986af024e0e6c3808cd125ba0ea46798d271a5649fc691528386fe2dca1d4c0c125060ea411a82331a214a0e35786b3035a0e6c06080b503960734941825d1a2233d469f927f86fe140c5b943a988e60644026806d01521bd43fb872d0d5e1acc0d6839b1606086c2cf82fb252649fc1d48cff0a064c8a949c5930186030405d80b51ae634ec12e802d07ed49fe1d4837f24fe4c8a1d4c06d08e62dcc1d4927f8a06354a668c6af0d66016c0d6839b08e6084c0c880c1016a33646708cd519ba336c11a837f04ba22d40e583a88e031abc359805b035a049c1cd847304260644037870119b2338466a8cdd03a208d41bf83a8824f11cc3878213018602d4093851f19b2334491f914299a3084c0c880c3018202ec05a804d04ba4b8c138802d039631dc66b806b006608cc0548b030de2164c2cf880719c60eae37083aa824f11cc387805b0322030405d80b5009a01b405486f50fee1cb43808cd119e633d497d825d046600a498082fb024d3346239870f0322013403680a90e024b7437b87df0f6e1bc440386e5018202d493f92930a0634fc12c92e304be334464352938322030c05785230a6a14f429f92931a7a350c9928d40a527084c06086b325c6062c0de898ea4ff11cc3878191009a01b4054870125ba1bdc3ef87b70de620243c8805b035a1954326869f07aa173493f8c331a4e34ac28183a3085e2d442938523182615ac2f0834b09aa134429c911ea4ff11cc0c8804d00da02a437a87f70e5a1bc440386e5018202d42cf924f04ba096497182710396097c10e823319a231ea927cd3f0a06304a380c4730e1e0644026806d01521bdc3ef877100b606b406180b5247e06448ca87011ae9465634f834d16a20dac5ad85030a0213f42f485e31a5630f48c4c30505fa447a37fc6ff19f5442e2f58b4e8e1f016c0d683730426030406980d50196035c66a8cfb1a0a342467b8c791a024b8c8c78cf50dff33fc1a685eb0a062d3a02dc37300b6084c0c880c1016a01346598cbb199e01b437f92df0e1e32f412e802d03ba32e4119931719a60aa48858b0301aa032c9748cbea217030c05d85930b3e0fdc6624b03a3120872387c05b01860304949805b06e6333c1098cb325ba331c380c5030ddb17ac60a437380b6084c32c864d036206bc19c8cc3196632ec1b98235046632fc65c8271197a0d34376821516011bb602d81af19760dcc11a8cbf262e084c65981b1198608cc65c8271197a0d3437f806d054e32dc0698191009a1c043768b588e03334c32a864d04a62d5c39e85cd1012452c3798cc708da02a2376c6550c9a334c2e685eb2296331a1b9c05b035e32ec0d88cc3196e19643268339018603041b9927b26464a4c37f8213196601b415380d30322013437687310f721be4054842508e2493c66346ed854e086c1b089ea86e7016c0d78cbb0dfe084c659806d0362330c1538cb701a6196432683390322)))) (q (q (ReplayFast.packedGroup 6 0x252967c34d16a145f66848d7f22fa0d3412f81590016093294cccf51a8a06f429146fb8df602a23f9c34d170514e66678503198d0e06079805b0186030429c81b1035e49441c091db22964c4494c81330fe54a66669846d198d476e0d791daa4a3494415182a51ae64c446bf5251a5aa34ec69e931125990e061c08539035e06c4079821300b64b548e081910186030402680a90de62024385873d24a2452c98892452532054c00580ef04a6473c66952998a7249140d8851b069a4a62922c05b25aa491467a5251998a34f46b980ef259d0e0629c81af07024c5c92887f38fe63422928c0f3018605ac96e846708da4884928531587f20fba96ec16b029645dc6468461084a106c6cf8d8988ae2cfa1c0c5390362016c96a8d8907024a1696692dc870314e40d78d890296059c07983070426016c96a91c1032202bc05a804d01521bcc404870b0e7a1e44942917b22964c54684838119fe109c2f5842b04a210ec040825f013231e298ac14b02ce06bc183821300b64b548e0816902d604cc6488c7512264cd28bdc16719fa05a40b58ca5190a244c8bd93291a2d4a1602d92d524ad3626079805b018603046c4862a8a7314e49429313a62a333a942c5390a06476c8a5924da4a233fa8edc0f31a1b493467e453980b603cc59a92d5028e084c8e08191009a06b40d9834d054602a429c86f310121c2c39e81530016093412f821300b64b548e08191009a02a437b87df0ee20c1c05780c1264a0d9a59ac0c30182189c97e8d872626473229cc16700b64b540798147035a06cc151834d042647040c8804d01521bcc37b88090fbe1cf43b893170a72361c6d28d05229605a40b58d91195e322c2f5917b04be094229cc1b305460d34281917706ce06ec67e914b0dfd06ce6b98d7b2296140c6ba4147a496140c6a240f38a7203cc8ed8b5081e7051c68680f3250a4c5c109805b25aa47040c8804d23b62cd4054933f03664cf48cb4b359a1a03cc183821300b64b548e081910de62024385815501de2cd4661533f83624b7669d82a51afd476e07991db0a3606c494cc38102664a628edcd0d060e016c10981b3237633e40998d0d018602d46678503247e331a686c0f3250a4c5c109805b25aa47040c8804d022a06b494c8d3b1afe0a9405486f310121e4496e91db1ae9051e0a38d0ca67b0a9499cccbd1a8a4cce26b8bec9a1b34340d6830700b646ec660ccf902663302686c16701e64a1498b83070426016c96a91c10322013469d8d7f19f60a940b4816b0152328c64186f3122645ec4048d1504be1b1c39e8d0c81e703cc29c532b96a20d3465e8d4509ae149a932c2fb06d514e698b80c3016a48fc98540f381e6084c02d92d523824a140c8804d262e4b3405486f70fbe1edc29c8d4119ea49949228d450a7e148a29cc5390426016c96a91c1250a06440269317259a02a437988090e7a1c2c18380af01820d340a9800b049a097c16e526581e6084c02d92d523824a140c8804d262e4b3405486f1100e1e7406180b51a8233d41fe92451a8a140c29f8d3f092e470e21d84348a73084c02d92d523824a140c8804d262e4b3405486f310121cf438580af016a059c932853923864ae41a681590016093412f92c38086024a95cccf502d2327229cd26502ce03cc109805b25aa47049428191009a4c5c96680a90dee1f7c3b886f310121cf43858307015e02d495c834d0a720564961800d0016011c126825f01264cac1fe8c88a573059c079821300b64b548e092850322013498b92cd01521bc4403879d015e02d46a08cf507fa05ac63f803f012a10ec0de8496a4cb03cc35792b90aba06bc999933924ca32da999c0f30d5e4ae42ae81af00b64b5410991c1262e4b349428191009a02a437988090e7a052c18386f70fbe1dc429c92c302ce4cca99dc43b092d4ae629492b8a67305a40998c90a667084c02d92d523824cd40998c7919ea4ccc6785335997a31d465c9333a2f64ca60e79328a58705ac67a8cf1039e099412652b9842603cc0a5816706be06cc95c8169258632b465792e98a7e2d4a961c0f5008e044a95cc05b25aa4c5c1af80c3016a342467a8d05247e1bfa29cc05b25aa4b340c880af018202ec0ed933481e7084c02d92d523824a140c8804d262e4b3405486f70fbe1edc37988090f221c2c34f92c326164ccc6a48c351a7e0e8c67a92e9257249146a28503085e148c5a881550a4e179c2f08539069603cc99bc4d5223d4ae602d92d502ce05a464e803f25714cce98b92c32616084c02d92d523824a140c8804d259a02a437988090e7a0d3499b824d04be4cca99bd31725864c2c1a6821300b64b548e092850322013496680a90dee1f7c3b88307015e030405d81cb25aa4b3499ac22705f622341b25333860e4cc6057932f81820b72995c21300b64b548e092850322013498b92cd01521bdc3ef87710dea1fdc3c38307015e030405d83e70b264c9e11682d905f60df41b2532586fa0b6298dc01904514c3e5a88b490a064c3626b8cc6a617016c96a8213260b147c980d14319dd4bd62f5842ea57302bc05a92b8a48b016c96a9244a5d3016c96a8cf50426336c3598c7f031605ac96f8d45248b06bc92252df8a06263a966c2a326154b0e06180b5254f113421a5285a62e11c42378da5035e466e8cd8d08a3fb46ec6b74b35a376) (ReplayFast.packedGroup 6 0xa9405486f50dee1fdc3ef872d0ee246840d9837b06ee0bec93c8d2b062e358a93cc04d230e08d46b1838d1aa546862818d95054a36340cf834d06ce0df431882e11aa546560cf82a52329054605f80b9029a140c6ca92fd033e01b402d804d0dbe09746958029039607741548d19015208cc37a87f70e5a086c17d812306f614e41818d74829b45f48d0815100da01346c8814d08f64c4c14b82b3057a0afc15c8d591a6235ec6a280d503a208d40ce9335084a49e299ac47b009a4b0a989d1ef029b46846c8806d009a366c06b8461029a031414b82b3057a0afc15c8d591a6235ec6a2823503a20674961414d829a189a91dc461009a0e8c91d52dd809a48ee1fe83e6829b46846c88d9b017212146c383a307fa4b746bd814d1a8a48ec99a91d2a54f461c92286d2a477016c1bd83fd234236441d18461009a48ec953530f871a35ba91dcd9108c2035c036804d0f0e1fdc37a80a9054234c41948d05026614e20a6c05b06f60bec6cd80d700da013436f825d1a62072c0ee8d1d046600dc03386e1100e1b0c008814d029248ea96ed1a1090a361c1fe83a30172118406b806d009a06741098d45054602a437a87f70f0e4a9e1f392458b26188a109c04d0dbe097469881dd054e084c68e51a18a06491405b80c5057e468496e92a71ae94b768d09245018a02dc281819f02a201b495392dc990303540658c80a5bb0ae415e82b3052e03140268d3f1aa634ac11a81d10c42164c10e872d0fee1cfc3b7824d05960d9a8d0d245057e0a5c06280b70a0646840d98d751aee45ee21a843908760e848bd51a1a48a0af41598297018a02dc281819f00da468491f92dc81e703cc054530b846a2c0a96ec04d1b1a354c69580d708ca074411a92c3a4ea2c0a8d0d2450572140c0cf91a0a48b189c0a892450a0612142408d8126164c3a922d1ef248949be03b825d003e4b72922d329248a0a8c9618503033e0544036804d0a72363407780d708ca02a437986f510121fdc385873d0f0e054c3138d8d08ca02e405f80b3090a36041fe91f324de0932961d1ef2585296e6a98d3f06be1acc35786b101c233fc1cd8c870522098c52d52dd8d661ac403b825904ba031c0ee92dca587054492282a32652189c03685031b1a035c0cf804d08ca02a437a87f70f0e1bcc404873d0e16015402d80b9016612146c083fd23e60934937815301ce04928f9c04d0396003c0e883e723e634aa937c16704be4b0c358845d190e02045a152458a06067c036924524fe46868d0924aa48b363469f846500ee1b7c12e8d8903960774937415182a24914989533d8042031a922d17d24894bfe13082c2a48b140c0a8922da5fe14e20a8c151029e49149168d7b057e4cd692e8d6ea477366c0368461266a3514150923aa66b366c230841900da051435986b1248235649718c8b08ba062c21f8922a45b01b41a68d4500ee1b7c15c927f04ba34c46c881cb03ba0a9c68e8233006e48b48f78d9aa45b013406b8461160602a42c986f30c56202424286c7245a361a922c503248a45f498553298902189a985cd75057e49746b152458a06053c036834d248a051c03b86df057209740e581dd24fe360493784770c4d4b760708294a4ff01dc15c825d005a120421c526f809a36046c68d2b1a32121406b8465054e08cc3158593160549161a6814f234311bc281806d009a4684245847b23b634fc67a809f00f210d406980330876480c910c2970c4d476e23d91b38572189a8d0c46f0a0601b46c4917d80f2120491f517b80da035c1fe91a09b13013467f8d3f1b1a034c03b86df057209741fe8d2b03ba0a9c68c8213815208cc01b80f38dea1b8c033405b8182030c10980f30196035c02d8c7719ce463c313930a99f3369426b8cd2966b322c8c78d9a8dff32348c78d9e86c74c3c6c843079af635dc641850324fd027e6a28c7f1a82140c8c78d3e80b703cc06a80d300b633dc04f91bb19f1027e07980d3019631e406b8d01231e33fc02d92d519ea4c5c68485eb19f6027c1a68b4f083e362204fc0f301a6032c63c80d71a02463c67f805b25aa33d498b8d090bd6035467b809f0426470467d86ff069a34140d78cb701de0c1c67881db04fe46ca183c04d006e073c1b1825281e7016c10980c3018203cc1838ce322964c4498543818dda35d2183c38101e6084c02d92d52382064406180c1009a2cd40d881af24a24c5c18391db229649148bd870b10121bcc8be80a8a2f705540ab80ef069a330a183d317166a06c41c080f301864b74183917b229645f69679270a2f7362c67e872908ce05ac9104307a5ba4c5c06080c300b603cc59a81b124a206bc1c0830704264b548e08191015e013405486f310121c2c39e879122fa45ec8a5932901de05641a6926ea653330c6639325884e4bd28bdcd73069a45ea96ed245166b016c96a8b35262e030406180f324a2465c1528307253346ec69c4b35a62e016c18380f3166a0e0410992d52382064402680a9253246ec0d68cc0a5331bdc3ef87b70de620243c8873d0e1647040c880c3015e4a640ab8155001a4b741a68d731afe452c97a8d74a5bb1bdc3ef87b70de620243c88d3d249633d46a284290876148c29a853f0a7a35046a1840d09514a660c880af016a059c94c917d259e35cc67d914b02d205ac6ba8ca3190617ac01f842d0876)) (q (ReplayFast.packedGroup 6 0x4a465ad914b00f24bf402686150c6235441fe925da5ba0fa41d0851d267610da921d2fd0546013405486f70fbe1dc46ae8367245b0b3c4f551c384c611d48c4d1c31879349697e804d01521bdc3ef877106d60d9c17d837d00ae1acc35882e101be4a4414982da9903013405486f50fee1e1c03c92dd0742465421c46cd82a248b40a8805b0d9a034c06a80d719021dbe52d8d008d9b06cc0a686cd1afe0a943268151229619542e692fd033e01b402680a90dea1fdc396918924861dbc218925c8edf4bf4036819f1afe0a9402680a90df21ee43f086f50fee1cb43c384fd0a021a7c692859f23e22d6430f82350bee0d3c61b876e9a4b349c034c0691a49490e6b98d29248635428c4c14d25fa01b40cf81b30d9a35fc152804d01521bd43fb872d0c9a05448a586550b9a016c52d9341267a4622974ccfd0aba4ba299ec06d033e0a9402680a909fa14040a5834f267a4cfa9a1cd7306ee0e346b05341a4ba361299ec6f1100e1c6402d933d0dff1bfc29f8cfca67f016c8dacd27236a0dda99ec6f90f721f8437a87f70e5a1e1c152805b009a1a7c0e8859f1156088c61c933785f60dea52dc07914b54976152805b009a34b46bb81d10b3e0dec17d82228dff35cc1bb837d039233f2366c14d0c9a05448a586550b9a06cc0cf806d069a462436680cb01ae1bfa366cd35054619348a586550b9a4bf402680a90dee1f7c3b886cc94b711d4071933d08711b365ac836b042a27aa0d9c05b03661b3496a8d3b05760dec19492568d9b054403c917b0d9a05340d98d7f02a2016c04f8a5b06e60a7c15483771a4646d61c68d2494b701e412e802d086e10ec21c847503ba096412f914b25fa067c036804d01521bc440386e5187a114c52d4d7fa32e35fa366c1b302a2452c0a692fd033e01b40268d491a4234ec154925d013e1b348da525d82a248b603c917aa36b1bf402d837b05f62a6c65e925d1a7106ce0a88079036645ee062923e990332048c78d56836705440a6809f03664b540a3843125aa4b3403c84fd0a0235046bc80b322f535e696a8d4125fa01b40cf804d259a02a437b87df0ee235246bc91a1111b4b54966888d06cd35e696a8d4125fa01b40cf804d259a02a437c87b90fc21bdc3ef87710dea1fdc3c38d49186a1a7c1a588ab0b2635e48d0c6311a6d35e602b899b845a0bec6bc48ab8c3e17dc3b7409f80f2016c06480d50196035c04f825d003e031c23a8d5725c632220d9c14d06be0dcc3268151229619542e6807925fa067c036804d01521bc440386e5036622ac12c825d005a077421c843708ea266c0a5918996b618545ac4c3d8066021a4cdc43b04be013405486f1100e1b9432686550b9a022452d8091133a18544cd4a5b991231f46428c7b07fa167c1198a669157053497e806d033e0d7c1b9804d01521bd43fb87870de2201c372864d02a2452c32a85cd00f213f4280869f028e30d4690859f18522d640a5834b0bee1dbc6a0809f08ea00cc8e180848edf01341fe92dd07d20e9c99b41b380f201b46a4825904ba097c01681dd086e347c21d8453006e021c64641518a06053497e819f00da05440d98d3f0ede35d415d82b126824cfa3b7c503036634fc0a88297017a05346ca8c3d09fa140497e819f00da016c026869f069a2d6c2f185e90ede0abc6a980d501521bdc3ef877106d60bec17f8a5a8edf05342818d95036634fc1a68151052e02f497e819f00da016c0268d2b03a222ac054876f05f60c0c52dc1290a711dbe026836b0ede1fdc3968061043522ae2818d2b069a2d6c2f485e3187a13f4280819f0d3e1bdc3ef877123120daa0d9c151052e053428192fd033e01b402682b7055a35d46a980d501521bdc3ef877103660d9c1bf8cfe8367053497e806d033e054414b804d0a060ab46a980d5016e1b7c69582351b2a0adc6ba80c5017a06cc61e84fd0a021a7c1a583630b2648648da8d9286c702a437a87f70e5a2c0c11081d5060a18bc88f4151836605342818d9509fa140497e819f00da016c02681511a7e0a941b188ab1aea0dec9a080a90de61bd437b88090fee1f7c39e872d0ee248b48d048ab9a7e0d3445588a9018e038c52d4363829a140c6ca81511a7e0a9497e819f00da01341b180a92683034c67f4363829a140c6ca81511a7e0a940d9805b0dea1fdc39683631aea0dec1bb82fb24f248b469543638dee1f7c3b884771b0202fc6ca82a5033e0d341b5836326270bec094519581660b820a8c14d0a06365497e819f00da46540a883aaa32b03540658d5325c6321a0d9c14d0a064bf40cf806d009a363406b81b3052e02a437b87df0ee24c4c69f91951aea0aec158933f9a56354c921c235248546562818d8d1b2a46541579334a32b140c8ca8d94a62736346ca82ad266906ce2818d8d01ae05346ca84fd0a024bf40cf806d00b601340d983ab1a7e0a9405486f30dea1bdc40487f70fbe1cf4396877123424c4c6ba837b245b0ca49165313869a4c4a99ac6311aa54c4e6c686af0aba4ba467f51a1854a016c69591a11aea0dec1bb82fb24f1468669581d1054a30f40cf806d0d3e0d34126825306d617f42f491888757013403b86df04ba34ac00f802d039607741548d19015208cc01b86f11606201c2c983ab243106ce2818d8d01ae05346ca92fd033e01b402d804d016612241ea81511a7e) (q (ReplayFast.packedGroup 6 0x19542e6834d05460674036869f0a0a13fc21385eb0856094c5ab82510c1207440ec81d70b3630cc88f4c39813e368c61c8d952343121c8c4c2bd0c4d30e604f805b192e30e26d1d18906ce0d346d18d2b1aa608d44f55189813e46241578c39059a365261cc05706ce0a8c036819d009a02a437a87f70f0e1bcc404873d0de2201c3ce834d013e016c61c923b0ba2164c21d8423087e4c6c45382510a66097c0598487012e32328c4c09f1b4636548bdc48725c1368e1b382a300da067402680a90de6202439e86f1100e1e741a6809f1872016c2e8842304a614cc0e884871a6930e602d8533114b11e42438d9e8ba30ff42e8849686cf027c4528366915701e423f923e914b016c8d24367813e016c18288ab114a0aac0ce809f00da016c02680a90dea1bdc3fb87df0f0e1dc41b392d51a7e30e44cdd2d51a3a11e44cd8d89a342350268ec05b0a65266e15792d500ae0aac05984791a8248ec2c9899a86cf2294155819d013e016c61f81491a3a0d9c692d1671b010d9e04f819d00da30ec28284ff06cd30ee02d91671a510d9e155804d0152016c64b807700b6096412e825f039607748b386f50fee1cb437888070e460aac026869f1876354468b8235006e08040ff821d043617fc17383669a3b01dc155806d033a013405486f50fee1cb402d83d5036634ac90c8d53046a087411081cb05f60c0c12e8cc7017a04a20d9c06d009a02a402d83a30366348c63d8c97818a14ca63dc0770de6202436386f1100e1b84036804d04ba072c0ee8d0b006e08dc008806701d60ffc64d84c51a5d06ce03b804d01521bd43fb878700b6167c91d8533018a11e412e8d5703964c2a0a4c07700da0134054809f00b60ab4138836b04b2097412f81cb0292459c6c086f310121b1c37888070dca01b40268d17190a00dc0d9414980da013405486f310121b1c37888070dca31ec01b8c811a5631f41d18148990301342cf8233160531ee37988090d8e1bc440386e500da013468c8c7b074600cc0a4c149010530fe155806d033a013405486f50fee1e1c02d8d3f1a4230c461cd1671a7930c602d859f2476350459ac4790a65229604f830500b62294455d1670e5122966a480770dbe34d41af8373033a01b402d804d01521bc440386e10d9a357411a87e122ce362a3f0c05b0fc20ffc1fe8da31b3e11e42a7852e8fc301dc02d804d00ce00cc01b8533191a347c06291f88d9b1bd43fb872d1a9201dc36f8d3506be0dcc02d804d192e0ab411981cd04ba086c00f802905f60c0c0918cd28c5f16746c08d3d08c2476c6c2459d88d2118c69f91db1b19165e14e82a71a45107e0268d291a7a354403b82b904ba08d40e5821c860b016c0a842fd9a7e476c6c44151890e14ca0a6c30323bd027e0a6815105fa452c6c3809f0b2e0c1c6bd830506c7369420f82a508e201b402681d106c6167c3178b02860f165c036819d069a0c1a2cbc0cb01ae2cd2183cda5054a452c6c3847100f2013405486f1100e1b941838d590c62366c8c784750dfe322a183d14b1b4a361c23882a5009a02a437a87f70f0e1cb418380570dee1f7c3b8805b055e296c6cd859725ba164c932822c8b2f0abc03c83a1087202cc44643079b4a0a946c3805b009a19543268d310b9a07442cf8223114a0bec1818129199d027e0a681511b4a0bf48a58d8708e201e40368d450dbe34c4154859f013e0c1c6bd819d0b2d027e0a88d4505fa035404f82ad1ab1165e03c86df1a6216748a58d870b2e299c317c2351ab116768a58d8707fa10c46cd4597a296361c03c805b055a084c52d83fd1b350bf60a882fd01a6341227ec59f16ad0dae15692e285fb05340a88da51b2211b417e8d7b060e35142f5836b083f34c48fe800886d705441b18d59046a28da1b1c05b05624c3c1bb430780da016c02680770dbe0adc698825d06f60aa40e581dd05f63474119821b0e621ee437c80a9060b064c68242fd829a05446d282fd25aa1fcc6a242fd829a05446d2846d00da067402682ab01521bcc404873d1a620bf46a285eb069a074412942fd82a234c40a68da508da01b40ce804d055602a437b87df0ee213fc2828c3f0d3e0c1c6ac82350c5e0d8c1b58b5b060a0bf42f3911e86c718bc036819d05560d2c1b183678b3a165c88f430780ee1bcc40486c70de2201c372815100da013415692e304b20974645825f039600cc0d9cc3d0106107c0a4c149002105460a6805b02a206cc366836709fa034c06580d7060e0aec3b7800889fb06cc0a681510d9a0d9c6bf82a500f24bf40cf806d009a02a437888070dca13f40048d4f0c6235dc8e183068dff098c8c444fd829a4bf4036819f0366054436683671afe0a9402680a90dea1fdc3c386f1100e1e7402d82af14b613f437f805b14b6452c3578b5b25d218b630a850187fa01e4026925c89fb016c1578a5b00da067c15284fd0a02052c1a7862d0dff35dc8dd8d668c5b0abc02680a90de2201c38c914b00b61bfc15783fd0fc216562cd85950c9a1a7c35786150c5a2ed488f8663187230b48dd84f70d311f861fe804d01521bc440387190dea1fdc3c386f90f721f8434f8c8111560fa41be851d039230c21b3c19f00da0d3403c917b06ce01844f543678546090497e804d01521bc437a86f7100e1fdc3ef879d0f0e1dc4692924306ce4a44218922d1aad) (ReplayFast.packedGroup 6 0x13404f924308be01b40ce83730152345c37b87df0f6e4a64932848b0d5e12542ae8c0aa533067422f92919a62148c29f8cf2a4cb027c92e9265182a2e841f686151825499637988090f221c2c0ce845f016602e404f806d22ee1b34214834d087610fc0ab8c8d02ce010c04a525d8de6202438586f1100e1b840ce809f00da0134003800d00ce05640aa8233069a122c357855d25f606f46054d17813e34a45a8834d1a7a09c468b8233143d490e0ce845f018a02e40368481090a360469482a701521bc4379880710121b94385873d0f2248fc2148007084e321669e836b04b2321412f8086a47f0a9c05980b900da10ec21f8c8506d6010c69e932d012d0ea60ce806d009a001c21380671a7a08cc1388d168427027c32a864d07aa084c97085cd0752301e69391b51afd0ea610992e106e6118c036804d033a0ea405443e1a5ea10fc690836b18f90ea6026846307fa0f5497086f50fee1e1c2ca86f310121e44385819d0c9a19542e6809f07520f8403c84390742483c96e43e189161abc2ae846307aa027c03683e125ba486430a842e8753122c357855d013e369468486cd0a7e0ea21f0c09f00da00341d183e102aa33fc0de8c068b2b0f541f283e907420e8c6b192191b29084e1ea809f0caa19341098d7b1a4e067c2ca922d9afe47d62e691b58b3e304a2cac0c508c6027c036804d090235d41d185950f17491491d45958f0a1e1c40487f70f221bd421480a9087e0a84641836b1a75084e1fe846307aa122c036804d033a1e2c1b9848901521bcc404870b236a084c05f809f00b61652109c06d033a013405486f70fbe1edc06280b9013e4cac67c821304e2097426b8cb90396320465d51b58dea1fdc3c386f310121c2c37888070f3a067405c83fd08c6027c036804d07ca0fa41d0800d086e05640aa843b069a125c36681bd0b3e33ca3c5c19d018a02fc05c846300da016c026878b236a02a415182a71a62348426b825d197600a4092478b8902067406280b907fa118c036804d23ea02a415182a705fa34841d1836b04b20f9463e825f0f1610fc9578c3ca3eb013437986f510121fdc385878702920f928dac481018a118c37986f510121fdc38587870292491496e4c79817e165609281d7833a031405c806d0052039c07a825d02b205541a692b88293067404f806d001a0e8c0ac834d05f9027e02d809f03ae052406480d301aa032c06b8cfb19ee31e4158837700e634041c684790b2945d692c8d7e8293027c02d81490a65363e0a28193243633ec6b3c32906f51dbe158876e9ac701e421c4595a2ea031a0a4c1d7013e120c2438d7f029247cc2ca8c318c6235422cac05b018a075c04f8483268605260eb809f090e35fc24184790caa19340a48d770b2a355c0048d2d0b9a167c5c1c2351469165602d80c503ae027c23c81491aee0ddc1c68d668293075c04f84871afe16540a480090dcf18c46a74149813e121c23c859503ae35fc0a482a507fa11fc241845f00da01343cf85eb0dce02a40a78b5a8f3f016c0268d531a56486411a91f48dcf1bd43fb87870dce48ea2cac1d7013e11fc3cf85951aea46ec6b145958b2a075c04f84871afe2e0c0a445958f3e027c23f80c503ae016c2ca8d7506f60ca4926459588be01b40eb809f090e35fc0a482a5009a053c05486f50fee1e1c1a7879f07fa141427f859524751e7e0eb809f029211fc062805b0f3e30c46ba8377071a358a618c09f090e193424186550b9a075c6bf80c500b617ac5ab859f23691e7e0eb809f090e35fc0a482a508fe117c062806d00b601340a780a90dea1fdc3c3872d267e07442cf923b04464cdc6ba4149813e121c0eb81490f3e4b540048d3a8f3f027c24384790292075c6bf847f0906117c32a864d0b9a36240d9814f16b21b9e2cf86311a4506ce0ec81b32669076614f82a91a4505260eb814925aa4a6469d414983ae027c2438d7f08fe120c23c845f00da013432a864d0b9a1b9c0ec879f02920dac69082a91862476436b41498292064c63c479f8d6201ec21f845d16851b9e0eb809f08be0314036805b029e052c3cf86e702920dac69d8377071a34e20a4c1d7013e121c6bf847f08be31fc0a48c7c8f3f075c04f84871afe11fc22f8d3f1a56052615481488dcf00cc21f80850dce20243cf85d083af027c02d81d701a6363c67ed16719f947f618191f98bd62bfa8f9c479090636126c7c1d701a6032c06b8c7900e6035467b91f3069a032402d8d8f23fa47e48c78d00a3fb015c15780c69b1f027c23f8d8ea3f30f5432a864d25c2173467f8d0919e617ac27e51f399ea0dac63c51c399120dac6a04d8f83ae035c06580d5013e11e44528d8d1aae32241b587f31a81075e04f805b234a075a692c079247d075e04f805b03ae117c2994b33857a4c42297c37f16650d9e02d845f0a5e11a42318d8d0a9e33fc09f8d8e83af0d9c04f805b03ae470c3f98d24a387075c04f805b1b47166c2994c39855e189a380c04d0b262c0c11a87008b37120c2438d8a83af027c02d853306ce0a8c036819d009a02a437988090e7a30e43f981d700ae1bd43fb8787069a027c06284791b1a0ff48f9824d04be4cd4128c0b3018a0b720ebcc390c260f541b382a300da067402680a90de620243c8873d0e160d3432a864d0b9a075c0ecd21916b1075e309864d07aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1b40268c8504260abc61c925101524b5404f8d611a320e0261ccc8504264b5404f806d009a473461c928501521bcc40487912376477637988090f22084c96a805b0a660c1e04f806d1b4a35141838d171b214736642821325aa027c036804d1ac24a1405486f310121e4468c91bb9a7635fc68b8d251ae935e647b80c69a331bdc3ef87b704264b5404f8d189ac3321461ccc390425321610982af00b63214660c37b23760ca46604d5f890a358268bc3a325e9047e1f2800d0746047c663436386c63512642cd17190a067464c84831ae5321668b821325aa321404f8d5f070334ec6b98d7f22960e026afc21325aa3214942806d009a02a437b87df0f6e345c04f8d2f259e35142418d3c9a5f4b5468ccb510a460d3429f8cf49a2f084c02d8d19033a066c68b8cc29a33084c96a8c85250a027c036804d0152346437988090f2234bc6bd8d7f08fe35d41d192ae9a5f084c96a8c85250a01b402680a90dee1f7c3b886f50fee1e1c37988090e7a1c2c68c80b3055e015c04f899b069a0564006800b25ba09342c9825f264d266e96a8d4508fe1bdc3ef87710dea1fdc3c392d50d9a266c69f4d19990a084c04f805b1a3234bc68bcd171abd34be9998cc29a3301b402680a90166027c96786f70fbe1edc2458213055e027c293852309a214dc6bc4d1780ae0c7495280290255321610992d5013e121c2428c99190a32866b992cf1a7932660ce819f1af53216240848704264b54036804d193232140548cfb054633d264cc48b04264b5404f806d009a1abc2ae8c850152302c29f8d7b05463512642c213055e1e1692286ed8dea1fdc3c386f310121c2c91d92dd029235d2109c05b04260ac41bb838d19410eae8ee80a887530a848c3421384260ea46bb80e3013e016c1d592e11afe1e146b98059229635d436880c7055a1bb261fc519223d1b4603b86d111e11e166bf8d270caa19341ea91f48757084c1d48d771a4e027c32a864d08ee11ec9168d728753027c02d83a908be14cc1d545d18e5210c46c243ab87564bf46d2847108da473497143ab88be4b821d4c3a90426347404f86550c9a11e42418487114a47cc8fa8d2c8753084c04f805b07520eac69680e316a223cc47b80c7069a4bb21d5c19d00da013410983a925c20dcc05486f70fbe1edc37988090f221bc440386e1013e17441ea8785259e452c1ea8059033a01b402d8c85187e492c15683aa990b366c6a280e3086930fe02c819d25c2027c02d88f70a4614d461f80c7055a350464283f9095d321629a809f00da0e84214843b095930fe0a286b301c6037c8e18d010316299e0b592de87432e8402c804d0caa19341d0800707ee019c2e285d31932305a3c2c19d00da013405486f310121e4439e870b013e367c366917701c60d340e884270852228c0ab824d087602040b3825f013232322e8c09f0caa19342e692e3236a17421d4c19d0426027c036804d017203141d4837301521bc440386e50e461e1468b84771a5a2d441a68d41238609c412e82590066346c00c80290396097c11981ff0106042c0b3811319591e160ce806d009a02a437b87df0f6e027c32a864d07aa17343c28d311a5a244e2938c1309960f7c6978ba1082a34ca3c2c09f236a0674036804d0152174604f92cf0d990ea6062819d0426027c036805b009a120423d84851b1a366c6968d85054e02a437986f510121fdc3858787248a47b463c8cc88427084c1d4845f1a390ea61d48d270426016c299809f00da120c243847f1ae635fc6ba859f074648ec95787850b2b20243c843a98752117c231846708c24b848bb43a98426016c1d48532886b01dc15680c687df01e421a43e1809a0ff42ca43a9833a084c04f806d009a120c243847f06e602a437886f3100e20243ce8791075234a46958d3507460f842e843a980da067402680a90de620243c8873d0de2201c372847f0906031405c809f07520ff42cd8d81247e10b421485eb000e32121d4c06d033a013405486f310121e4439e870b0de2201c370864d090e195424185cd08fe02fc04f83ef1b0248fc1d4842887df01b40ce804d01521bcc404870b013e016c1f7834d02b22d3407380ef0b3e049466943ef80da067402680a90dea1fdc3c386cd187e167c1388a67247608cc68c42138916027c036804d0426490c6a183ef1af6349c6b9819f00b2452c6ba92e106e635fc05486f10de6201c40486e10e161e4495783a1262a244a6a1c46508c233421f7c19d2486084c04f806d009a4b841b980a90dee1f7c3db92e32522452c036819d009a02a404f8d4307de4b3c37b87df0f6e1bcc4048791033a027c036929887df0fe402c83a107dd350e04f925d259e452c37b87df0f6e1bcc4048791033a027c03686cd24ca148c5d0853b1a860ab41d584930851350e2048d42a5c719543268d8b0b9a483c60952b9809a02a437888070dc2019c0028b02a487084c04f806d009a02e4062845f248635ec6b9819f229612146ba83731afe02a437886f3100e20243728791255e001c95c86ed8dda34ea95cc36b04b2320c12f843f010d4abe97a84291a7610fc1b58c829227452c04f806d009a1ac41d08007001a019c0aa823302ce35f468a840b0b1a0124489845d07a54a6624586b124ca148c2478429179a492c1b5845ca4cb36446a2842906d610fc64552438426) (ReplayFast.packedGroup 6 0x3cc00491970b9a18c48da8d2281e703cc02d8c39023e1b9c96a809f042606ca373c213023e03cc04f806d009a0dcc3f080a9033a1b9c6bf47e186e60ff402d86f10dea201c3fb86e10f0e1cb41f08533025218c467c805500b6013469a8cf9046a019c0029313043504a61ea864d0caa173469191b51ab9047e079925901e6462402d8c3901e60ff4109806d00b6013408f931d01521bc437986f5100e20243fb86e10e161cf43c3872d0dda1c0c1a68d27046a4ae48c380670b260bec003862b07ca02f408e812919851bb6036804d04264c7405486f310121c2c120809f00b64b5c44f815901ce03bc6bc411f8426047c37685970536349a376c11f01e60ff4036804d01521e7c93f82b9237e1bb23cfc06d1a4208d493a92b8823f084c6a78d3724fe0ae468640f38426027c07992d5023e002437e879f033a1e0a3cfc09f042603cc96a811f001206ce37e928507fa01b402680a90de21bcc40388090dc21c2c39e81b30e060d343c1c6311afd1c0e04f806d009a0564001800b00ce0b2412646fda5ae2d420d9cd370c62352208fc0f3018a016c243811f1932359c8e9411f8902121c07992d5018a0ff4109809f00b601340d9837b05f60c5c1948703023e0a643c28beb04922d1208fc3fd00da013405486f50fee1e1c37e811f1ade1e0c98647859ab2135c65f470387aa351469f8cbd07462a6c26b870325ce0f920d9c481018a084c036804d1052120407992d5018a084c036804d1a7634dc14e878481e70ff41ea848b0426027c32a864d01e617340ec81b3033a067c6bf86311a9e348c6ac87e10b3e11fc60885eb0f3d1f86062804d1a463444478859f04661b4a0d9c21301e60764062806d00b6013405481b30dea1fdc39687e106f6465c17d923d00d11f8610980f303b206cc1fe82410426076404f878b0fc24b3c69347e180da013405486f310121c2c37888070dc2027c0a282352572019c2cf80031afe4bbc0ac478ba59e353a0ecc37303b2465a0d9c6b10d66084c06280b9091603cc68a825904ba077414a802d07aa01b402680a90de2201c370878b1b1212240d98d35046a1f826c4c453086d34566c48d488f17348c6888d5d039a3202079c0c507fa084c02d804d090e03cc052819f193234c46ac837706f608d41be82fb06c64a9c6a24363818a02e412e82590396097c8d840f3890e0314109806d00b60134079837b05f60d8c6988d59046a0a6c05492391a290d8e109836304821e2c885d1cb0542348a3c5c36300b60314079837b05f60ddc240806d009a02a437a87f70e5a1e0c93c8d2a8f0701b402680a90dea1fdc3c3878a86c70314079848101720ff4109806d009a0d8c12e802903ba3454885829b1a56342c01b823700ce1b8440387830f15442e06280bf0426016c0268d231aa634441d180370466019c37088070f060f9426b8d79824a32fa68ac0c501720ff402d837706fa0d8c12c825f0902013405486f50fee1e1c39688f10c46460c2c98235247634aa478c05b018a0dec17d80b91a46344411991e686c734dc690829b06c50e061a689e281e7120406280b907fa084c036804d11e20e0412e81dd1a1a349c6a78d15053608d401b80f29a1b084c036804d0b2e1e12478c481018a084c036804d10534c743c2c78501510e06062821300da34dc69d8d21053a0d8e11a92452571084e04f805b0426015c96a82af06c6117c1c088f10c4e34346bf846d1af220a2686d2fd013e016c68c8c85a2ce1742478c38108be0abc1ea84691052296c9708728905334946c6438188be118c233846122ee2ccc6928d8086c7084c157805b190a0e0410982af25aa015c04f814500b61acc1b1910b06f60ca46868627232e495c8e680e314b6031c03988f1031617ac4148cff02d6321a686d1cd08ee34328e6cd0102663322885c3630702084c15792d500ae027c02d91bb0c4e442c96791cca21735dc6bf80e314b6442c06351cd9a8235e60718d78a377266c9678d7708ee35ca660c6cd1b3e11dc6c5499b9a8211dc69e46cd88f612146c2436384264b5404f805b0d9a266c970919723764ccc299836293371b34109805b055e0dec19482fb07024b5404f806d009a266c8cb91bb26660d8c23c847f1a8236341528cc0a3771b34109805b055e0dec194838125aa027c036804d199232f452d82a5198e33060548d170b2a1bca4cdc06d08f6363c6a08cc916a203bc26b8beb0492477a366c38104260abc96a809f00da016c026899b0c4e4a1405486f310121e448dd91dd00da013410992d5055e266c31392850d99266e1c0821325aa01b40268cc11b1e4a14054899b1aee11e46bd499b8de620243c883811b1e084c96a809f00da266c183847908fe229468b8d8c9b1f121c23d8d9a99830e0410982af25aa027c036805b009a330494280a90de620243c88d8f237734ec6bb8d7f14b6345c6ba4d8f80da0134366c0a9013e4b3c37b87df0f6e1bcc40487910702084c15792d5013e01b402d869f0d9a350461a852714b62d4460a852309aa134469f834b0bce17841d184291ac3145488f4cc188f635dc9678d408703084c157805b070232160ce8d8e987314cc64c43818702084c02d82af19810e06642821300b630e41c091891ac235ec8b38d72a2171b446ba4d61a5aa027c02d85331a33361c6a28da522960d348858d908703)) (q (ReplayFast.packedGroup 6 0x34fc29383a3085213542688b51182a148c2fd834b0bce35820d9c007029201b40268129042600c496a917901521bcc404873d0e160af40d981d91aee11ec31585b11af9076615e8007013e01b41a688a302b2055c00580eb02ce093412f826304c247bc6568c891a36462402280b3012506ce15e92d51a8211ec31585b11a8d00c60038149025201b4026803106e602a437a87f70e5a06cc0ec83811aee35cc693823523e2164c296441fa46234d21c0c09f259d07660d98007029201b4026803106e602a437b87df0f6e084c04f805b070234d46948d21187634b423b81d91a610e06094809f05fb08d450f41b3829201b4026803106e602a437a87f70e5a04a40d982fd069a349c6bf82350b3e47c217ec09f16a106ce32680310caa0f542e6809f180e027c00380310366193432a83d50b9a0524036804d06e602a437b87df0f6e04a417e8d21070234744898d308703031423a8c7b074634aa17ec09f0426001c01881b30c9a19541ea85cd02920dcc02d82fd070249bc058864d0caa0f542e6809f236a027c00381b300da013405486f310121e442188d951b4e0e8c2088426870346d46a442fd813e001c01881b30c9a19541ea85cd029201b4026837301521bcc4048791025202e4062847908ea0bf412e838104b10bf66a483070b3e493a0d9c64d0caa0f542e68d2d236a367a018c0070292084c03680310d9a0bf498e841f0dce06cc69346e780da013405486f310121cf438580070d9a04a4109809f069a228c0ac81570016059c126825f04c6098408f86e6883f001c0a4806d04260bf498e80310d9a06cc69642fd800e052401886cd05fa46cc69d42fd883e001c0a480310d9a04a414e91b3249634843cf83f900da013405486f310121e4400386cd0426027c313862101621c04255800f232505260ce819319f500c60a4803104264c74094809f00da013405486f310121c2c39e82fd1a4e0d34451815902ae002c0b3824d04be098c13086e798fa483468542fd8dea1fdc396847b009a08d493b40318252001c04f8d2d006235da0a4c129013e01b4026841f08f6476c9108d3b033a02a43cf86f307f2202438587910862052431382fd0162109e214843b0955107e09480071a5a35046bb82a700ee0ae412e8259033a0e060e5825f0e0504a60038213013e016c6ab81290702357420f8d5123c211dc2138d370bd628746ad840f00ca2e7a213c2b724dd107e0048d231aba1acc32a864d0d620f542cf85cd18222d3450d8233083e09042f582471aa62a648c78290883f34dc15b8d10870304a41af80070426355c309847b22e904a600382131aae027c036804d1a9e06741c08d5d055602a437986f710121f7c385873d0f221edc0948d5123c2107c96a93251a6d107e23b8d4f1aba067404f805b1a3a35643c58d3703b3148c93785350162305423b86550c9a12bc30a840f0b8a304a094c2131a9e06741c0809f02524b540ec43818426353c0ce80071aae476c0ecc6ed1a6d001e003846308ce11846a1830522ed03ce1a6830315f100c611a8380800f107c00391970c6200c2034c23500d100c60798213083e001c004919718620764036805b009a348c01880a9033e0e868b38d588063016c02686f30dea20243fb87910e5a00c469b8077056e09741bd8d1103960bec119821a8063452c6a9809f00da17ac21684911ab6102c5cf4007874218c420f800725aa4a14036804d013e03cc1d08783033a02a437988090f221cf438586f1100e1b840a28426800f1f8402d8c39083e0e843c183a10c621bf403b841f06e601b402680a90de2201c37080f307421b9c02c87e122ee34d411a800700ce0fe4955400780da013405486f310121e44385809f0062001c0018005006610a40aa8703191a10ec0b3825f01351bf620f83730dfa0e823f0c3a1083e1f8496a92850f060674036804d01521bdc3ef87b725aa107c079809f0dce120c6978d188fc30e8420f80f30dce120c64c841f07420dcc3c1841f018a02e437e825d04b2072c12f87030c6234d2381c06d009a02a437a87f70e5a027c11a91832642086a37ec06d009a02a437988090f221cf438586f1100e1b8420f80f3013e05143188427a2ee352497784270e06124421446e78c62362a1d0c213083e03cc04f8d4f1aa2357437e914b00ee1b7c6a986e71a3a35640ce806d009a0aac05486f70fbe1edc37988090f221bc440386e1083e027c291849509260e8421446e7842601dc36f8d2304820aac0ce809f00da0134062825d1a22072c119920f1605107e079805b083e0afc1bd86e723120c5c6af46e784261b9c92c805b057e0dec17d806d009a121c2428d291b0e08d414d819f248202a491c8d3c8dcf35442429258883f03cc04f841f25aa46242428ca0883f03cc373805b0fc230e407986e70fc2084c036841f1a4e46cc14d81b31a75107e036804d01e61b9c14e80a90de620243c8873d0e161bc440386e10fc2084c04f8621083e0d343818159001a002c2488701085248a220fc0f30dce1f8431085930c4e0ae4036804d01521bd43fb872d0426107c2d78d468fc3084c036804d018a121c2428c991a5235cc153823501521bd43fb872d248a34a402691f1083d1b9e109806d1a9e35440ce848523662ccc69b8d230b2e06ce0e8811f8e021882079c213013e195432683d5023e) (q (ReplayFast.packedGroup 6 0x11e4452847f19ce36340b285eb005209746a043498c9a076432a83d50b9a0694062800700b60d2452d8d9f19ce34b46cd859f24d633242cdc4d718010d26003812903b20dcc06280b900b60d249358165005203dc293c25d0dc11226326865507aa17342f185268693117c06280b9000e147c6778cd919ca450c038827106d6097466b8c770396032c64041a5818a02fc05c81d9000e016c1a481a50252166c96a92cd0dbe49ac0b2802901ee08a437392d5000e122c28f84890b6e351c6d385eb1b25166e0038349034a04a40ec83730dd9069606280b9000e147c02d859b22ce11fc0d285eb1b011bb606280b900b61b7c9358165005203dc12e86e10dcf452c1b3c36719891b86003851f246a18b42f583068dbf035c22f80c50172001c28f804d19c633bc8a5914319ca09c41b5825900e2335c63b825f015200dc21f9201010d1b5e06b845f00620c1e1838cc6869307641a486d180b64aea20fcccf025e32ba0a6c0c50172016c0b2802904ba03dc93580070a3e19643268339029a11fc20f81a119a6331c26ac5eb1979107e96680070a3e13542f1841f0b3e18b666985e9825e32c226ac3d50c9a19542e680d708be00c469584d5198d053693586590c9a0ce41ea86550b9a031405c805b02ca00a412e92cd01ce00ac1fe80d70916117c003851f009a04a42448437087614040a6933900de02a437888070f3a125c29f8c130c2a3422280c3d50c9a19542e68da51a62333c2cf84d4829b4b341fe80d7000e147c02685010bc601bc05486f10dea201c3fb879d0f0e125c316851d19a6053469a45e39a92167c690450187aa193432a85cd259a035c026852700de1402293cd21197a13561818b2a8693035c22f80b3018a001c28f804d0d3e30bc67782ab0da24b548e08cdb228617a42f1847f025233ac05486f10dea1bdc40387f70fbe1e743c387710f6e18b444685230a4e0d2429b84d509a2447a368c00719de0aac1fe83d501ae117c28f86550c9a173466c859f0da2450c23f86cd18251b46003804d04e20dac66b8c7704664742366c00719de33642cf83d50c9a19542e682ab01ae122c22f804d02521224675890b0a0302a437886f5100e1fdc3ce87870a01174617e8cbc8b3b0a9c69041d983b2001c216d28b19c201d402d83a182ca03dc0978ca2869701d48ce8165003a03dc1a580c683b30acc94a836303b2189a1b1c0d301ae34020ecc007090e04a4242848108be02e40ec82a3252a0acc02d83a106c6339c9358165199203dc213c12f19590e86003805b0703338c9358165198a03dc1b3c12f19490d8e003805b013e33949358165198e03dc183c12f194d076694a81d925aa0c1a1a5c0df031d0c1e0038cdb060b49ac65e807500b6059407b82fd825e3272109d1a30dc1076697083050566001c05c8481090e121410981a503b204a415382fc860b032c06b91c285fb01c422f82b3000e013405486f50fee1e1c04f8ce71b1e491493591ed19910696003805b19c6069469e4213800e016c66c81a51a410766003805b19ca34fc0d2d1e902c904a60d081a5199e49ac675409fa48a00c602680710dae48ea004cd271afe195432685cd1ae6167c6084007813e001c0308a1e800f027c1098031000e04a48cb800902920bf49154129800e00c422f9258800f027c09492cf000d049e1bf8b30800f00c4093800724e235fc8a584710ba1049e0188127057a4922093c03108be016c0ec81270a6635ea0ecc30503b204a4109809f00b61acc357834d060e0e6c598837f19f90c1e183809f02520d340ec8d31046a278a183c03103b2497c11a8129069a027c4f14305860a0764094803108d20c1c2188d74860f00c423784690426027c1a6830711560d9a183c2410d661ac46c8918f0522322c1318a60860b00c4003805b060a36148a58d8d08d64842182c031000e11a42378d8d1156366a0ecc2130062016c0ec8d5123c211ac1d0424da6462dca0ecc031042611a42378d5311563562094c031000e084c04f805b02524bf40a481b308e211b46428cd083671acc3578d7f1a9201dc36f8d350736342411a837f13e505268f18d5c825300c40348129249611ac1828d44825311bc2ce88ab1a8901a622f91b28063084c04f8129006205240048069143d066e026823506c5052601882bf000e016c1bd812902920a640d991ef05f601b46968329231233243668d8f01de066c6b841b38252052414c805b00620afc1bd82fb000e01b40268235230e1cc43dc86f90152067c6c78626829304a40038031057e498c02d837b05f60ddc1be804d1a8201dc36f821104ba34b412f81cb046a0a6c8d840318252001c109809f00da01340a4803125aa45e405486f310121c2c39e87910366076412692cf1aee35fc6b9914b1aea1b442f592f5085a0034007843b02aa093c0b3825f04c6320c0708098849b07640d98007029201b40268129042600c496a917901521bcc40487910de2201c372809f049a35dc6bf8d171aea01e48c784750dfe320a126c38103b3001c01892d5013e350469c81d9237634f46a38057081e16dc1fa41d983b200c496a8d3b0426027c02d86b30d5e0934991839b16e5093696a831d0a664ce20ecc03125aa30d40038d411a7606cc6a4814900da0134094821322f202a437b87df0f6e1bcc4048791013e1a7c23c8475060e) (ReplayFast.packedGroup 6 0x47c02d81a185760dec18b800719bd047e01886590c9a047c0d0926b25624b1c683838d06690686069800719a9047e018805b0cb2193408f829706ee0dec0d0807524d6059419a8029071a09748859256834300c402d829706ee001c66c829b24fa337208fc6d1013e00c41af800719ba339466c811f08be11b48ba411f846a001c67280710062016c02680a924821bd41a48cdb0fee0afc396921506f5027e018800700b6196432682b106ee0dec1c69289066900c6003842d0062027c08f814d80ae053403c805b034a06840b2802b01ee10e423a841f0c5a18c40ec41a1834234920d2c05b24d606846b1802b024906860038cef19ba11d48eb414d8902462208fc09f000e016c08f91a50251047e04f914b00f2001c02d83810062027c8be807900b61964326811f24d6059419c802b0872053423a847f199234b46cd830309ae2c8a08fc59722fa1064003804d19de337466c921308e2035411a916f1a4a001c67784710832484c66c914b0c9a19542e6847508fe047c67386cd11d9027e04f81a125aa0d2403a805b02ca03dc9358307013e068496a834900ea016c0b280f724d6001c28f92d505f906860d2809f0062001c02d837306ce49ac0d981a10252459c66241b38062027c0d2837306ce01d402d816501ee49ac183809f06e600c40d2836724d619643268339000e147c1f0824104420524236842503650886936807500b6059407b92b124d618b420f83a100e2013405486f50fee1cb437888070dca097c003851f046a460c30a9323160608842118005039a0c0c0438cb904ee31d220fccbf025e327a1b3c00700b633bc66e8ce519c63364038846d06ce459c0944367846a0354003851f009a0d9c65983030c2a0eaa1b3c00706ce03d42908c9486cf016c02c8124834b027c0d292d506cd0f86003851f24d60d8c03a805b02ca03dc93343678dc20d2217ec36305fa17ac2f4436389aa334a182cd531a6e17ac6ae41a5813e00c400381a5060a04a41b1814d0dbd0c16018809f034a01d402d816501ee00a493583670a66027c01881a500ea49ac02d816501ee0e8404f803106e60694935842700ea016c0b280e70cb2193419c92b107aa1ca418283e124da097c20f44278c9a0f5432a85cd00e236546638d912432135c470441f846a0f5432686550b9a013428091830b3e2d641b083aa87c3354c8d38cbf0f0a01c48ef4305834a49ac95883d50e52013418284890b36354c03781d124324c2a1b3c0c50a4d06961ea864d0caa17340038cef19b2167c0038b8319b9047e03b8007009a031412e81cb1606087409486d307fa1b7a04fc09f2312027c1b1809f00b614cc018809f034a047c03a805b02ca007401583671a520fdc2d78d3286cf00c404f81a5023e01d4935805b2562059400e80f70c4e0ae401585970ba20d9c1fb830703a201bc380846b083d047e2cb800700b6339466c8533000e46cc66d81d100e2337406a812919d61c3c08f41a5813e462404f81a524d60d8c01892b100ea016c0b280f70c4e0ae4182830686c7001c02d853302510c161d1846900e2165c03a805b02ca03dc935804d01521bcc37a88090fee1b1c396830506c60e8665d812f19350d8e03a805b02ca03dc073926b009a07440088035193e324411a8303230d069604f800719ca4624018800719ba016c299800719b208d431382b919b607442348071053a035402681292585027e018805b017212140d2926b02ca03dc1b38031018a02e402d81a502ca00a412e83a101ee49ac0038487025211ec05f809f0452164c2d8836287434c748bc8d3686c71b5c6ce409f8172016c01881a502ca03dc935847b03b2027c18341d9884e332204fc45f0062165c0038487025211ec1b180c5013d06960038487025211ec1b1848508be031466e8ce519ce338c14e809e8063001c02d803119c24a2c03a83a08063076402d81a500624b54157834b1a4a0d22018c1a5000e016c01883e100f2452c21c8ce3005605921f0c03103b20dcc0d2805b07c20d2c15686e180ea016c0b280f724d6166c183807500b6059407b926b000e147c2f585d08b3701d402d816501ee49ac31643e1800e147c02d804d19c633bc66c8ce5069201c4236827106d6459c66b8c770252073411980cb0c2a2c0a018c1a500b614cc0d28d250c9a076432a83d50b9a0dcc0d280070a3e016c32c872900620f84935834b06720ab4244806f0a0217ac90c8d910b36331a280c07500b60594073926b000e04a46698cf91a6a0c0c8ef80d31a110f86326865507aa1734003805b19ce33bc66c834901c6167c03b82ad1212031a018c1d907aa1ca4003812906e6069428f805b009a196432680d7006201d4935816506960ce407b82ad0912140403780a90dea1fdc3c383e10c5a135c8e7403181ae0f54394800719de3364672859f00610d2e359834a8693001c98241a583b2001c28f805b018a069436f812906924b5496686e11982266c2f586ed1b0211dc6c646e1818a02fc0ec92d50dc249ac05c805b02ca00a407386df08be4a9417d86e714b60d8c6cd8cc91a82135c03791de8dcf001c28f9257233617ac92646e1800e147c02d8ce719de296c8a14349800e069436f80c50172076402d83490dce49ac0b2802901ee097437086eda296296c6c246e799ce11dc67146df818a02e4003851f00b6)))) (q (q (ReplayFast.packedGroup 6 0x241cd80690cb219340a4851b035e0ce40948259034a09dc0d08cf319ee32dc67883030462277a0d0c25f0cb2193419c824d09fe14142cb819d00da1a7c0d0837f01b24a0421281c30bce17840eb8c3319760bfc58241d780a2460c1188b05060632e20e1cd351a3e01441189182834319643268339049a14146918c37234e2c1493d9121160209340a5895901222c5a094c6590c9a0ce435786b30736165c0d081c319e633d46848cb7060604a20e1c24d033a01b41bf80d9250210941b1804f01521bdc3ef8771038617ac69083031609070e0ce8d351a920c0c98c41a1860a4b5c68141498d5e1acc004839b00d2070c6918cf70292356402881a08247048c0d9c00718c1048e00480690246053c0e181b303ae34242998479244d075e2cb81d70a6634d423c923283af03641bf819d00da075c236853300a201dc062847904b2097c13b8631230608c468d41d786fe0674036853300a201dc06288a504b2097c13b917f0462347a0e1c6af0d6600241cd800718a2472494141b3992e069603b86b30d6246a412c41a18b2e0674036850316e6071c0e1852301524a7c3db41238d5e1acc004839b00d2048c0b2c00718da315c62885eb069a14ba091c30525ae2d6a034c009024601dc15c825904ba077412f80690b2e0674036814f000e3154628921f245e01441bf918282474c5c091414f800e3162091c12308f614cc0a741518dee02a20a7c6af0d6600241cd8127800e315c62c8c5123920d340934123800e315c1a68151029d00260038c4f000e31740038c6102ca0dcc35986590c9a002419c812304e20dac0c5806d000e31546268c6d18a2314c6208051060611b401d816b019a255c901842312a5048e32c864d00120ce40b28122801300240d7819b800e1acc8e48c6918a24b3c62b836b0316299c6204165a62e00220a7c6af0aba001c8e48c6918ca314429f8b4a82530d348fc4123800e048c62b40f3800e31b2004c00901a3001c62740098012016e0038c5c801301b402d800900ee0ab412e801f04b2097c1b58271033a03cc09480d0829b185459640d1800e0344630412981c611dc06340d1800e31b42368c5500a20342079c19d00da016c39491f7001201dc156825d003e096412f836b04e204a4079814781c611e4063412980b6193432a85cd000e31546368c5f239246d202dc007189e002497c8485000e3174036805b252a002403b82ad04b2097c1b58271048247dc31780f3800e3184068c00718aa31946298c41054e00ec21f80d100634b6c04340098caa1934018805b023e067464c8d751a4e34ec6bf91670bd617346b980090b3e053c5ab405b80b633848bd812880b745ec64c4031800e00c402d811f01e6051c62e86590c9a0ce41a6814d1a56331c1818b00829b0d341ea86590c9a0ce40a6819b02ca2d3c1b185eb060634d20b2c3d5029a14cc0b2419b89064b3c0b2c5030a720c0c698414d869a2be457f85030bd6368c6d24147800e3174326805b0caa1734079811f0cb200c419c834d028e34ac6638d9524320c0c57e414781e6016c08f86590c9a00c419c8123869a001c62a8c4d23fa31b2079c05b023e19643268031067234ec6908cbd060603cc1ea9167028e2c92079c6550c9a34f42e685e31655016e0038c4f0062028c8bd86590c9a0ce40038c55189a31748e480f28063028c018805b023f4c043ee405b800e19543268c5518ba3184636834d0bd62d3c8e491670b9a13f462f4031a52a016c08f8ce719aa036c01892e0823f4b8494a80a300b6121c018811f029a048c68280db1b1d05366c680db19fd048e1a6850316a1047e6bb80db19f5029e0038c5101b63192051c00718ad027e06380230249016e02d82a30542349a02dc59d1a7500c624291f7090e117c8e080a90de61bd437b88090fee1f7c385872d0ee200c402d80b305660b8202dc487000e016c17d8c4f000e317402a8007024647240eb405b86fa12148fb809f2632016c66c409f890a47dc693805b85660744922822280631bcc404870b1a7634fc66d8d450a0631e2003c05b0062047c00382bb06f60ca404f80a32436068423f834a8147027c0a68006813f00c4003805b05760dec18b83770d661abc1cf809f0062001c02d82bb06f60ca496a834b036606842439196813f00c4003805b05760dec19492d5023e47548d08348800f016c0518079000e0594015843908fe0682003c0a300f2027c08f809d014a00c4003805b19b233740538cdb056e0ddc1bd825d06fa0bec016819b0871029e04f800719ba336411a80a32296338c20c811f014e027405280310a3e013432a864d034a465c2e69213238e26c48f891ab0da6463c1fe8ce6834b00c415f9328814700c402d80a300ea059401491e5014649ac01881a5232e06ce08f80070a3e47642f59246834b016c0a881a1a4d6047c0d08133034634120d0ccb70332333a051c09f023e02740528031000e016c0268cd919ba08d4051807704220adc12e825f06ee0dec0e591b6814708d40038ce5023e00c402d834919b60afc1bd82fb01461cc431386230f7211ec24285930f12339c91d8ce2823f1b4402d811f006206cc0d081a4836700c402d80d301ae1dbc95841a58da2047c04f914b0062001c02686550c9a33646718cdd046a0a6c8be91970b9a11c42cf916f10ba490208fc6d10062) (ReplayFast.packedGroup 6 0x2521f3c0450419084e1f3821300cd189623d86248fb702cc05886268fab0ac416e47d385ba1f4606284aa8f9702bc16e47c9835a04922dec0e305b916e623c8530877316e42de8660876f0ee41db8660851f0a1414747c1a46e086a3dfc0e305c11ee637c87b78052044a3d3c3930d751e8617d882c8f3f143c27e479d85660b723cdc0e309551e6615881b1028d0afe0d882be860f06b402a83068f2f120c0eb42bf857e44c23cac48307e91e461d6878f890644f239dc2650e750ece01980cb07651e3623b913c8f170bcc3aa877707051e26205913c8f0f16343c2c6930bbd1e0e05880af06ed0a1e14482870d750e3e1c786ba8f030eb489e433f85f60cfa3bfc02d07a51dd615f86288ee71c640e44771875a075a3b7c01f040d0a3e22c809685170a3c35c828a8edb17fc280475d857e0dda3a4d1370af91d1e0d6882c8e871634104473d81c2115c04b473b8076073c1d9c0832552093a1d8c3b30762198239bc75f0ea51cc6282862f0a891cb614d82310e53033c01d82670e3d1c9e31685048e4b03d409243378d261772197c32f0ca60cda38fc06b238901a60358068806301ac018471780a22c0a1d5c05107551c5606692028da7014c369470f80de4b2a385c51b11b51c260388d168e0701148a2470188c64b7237fc06b18791bf600391c88df3011410346f7880244fa37ac0072251019e02680668be31a842f845f38d4217ca2f7c6a10bdd17b635085ec8a171a8c28545078d46141a2bfc6650afd054e03681528437014410d408780d6021a127c06f049d0556036815482b301b40ac43e780a60f9a041c06b01050f9602983e487d7014c1f543e980a60fa20abc06d02ad087e028821e84470144111421d80a20872214c071085102160358084811301ac04446f38926441217bc66705ed0bd633382f485f3199c17c42f38cce0bca129c06f04a510be038842e8d03198c34043518d4a0d42286c6a30a190d56352835486a71a941a946858cc61a122c0c6650b0115ee332857a8afb19942be46f18ffe1e9a376c7ff0f191b9e3ff87368dc31ffc3e44501901e140236fc80f0f2d1b5e407874288731fdc21c46d5900e4a4a219c80708651b463c0877e8d9b1e043b646cb8f021d72363c7810e911b0e3c0873a8d5b1e0438b464b8f021c22317c7c10f7d18b63e0879a8c571f0438a45e98fda1f6a2f3c7ed0fa5178e3f687988bc31fb43c745d18fda1f2a244c8190911167640c87d48b3720643e845978eea1f8a29cc7750f4114be3dc87268a4f1f7c3db45218fbe1c7a21bc809086d147e40487248a13205c3564505902a1ab2280c80d0d5913fe40986ac89fb204435644d58fea192a244c7f10c95004636a801088731b2c00844378d8e0042219c6c300210d961a6819d05460d921d4c05107510bfe0c982fe885b015c952442b8cce49ca213c6a30a11109633b916484af01dc12b409b80e6026a04bc073012d089e02b8226883f01e4219441980f210da115c057045508a602b8228845b015c116425d80ee097212ac07704a9096603b825884b701dc12d43f180b20fc2095c055025502560398094812701cc049409980e60262092c0550249057e03a815e82bb01d40ae416380ea058a1f9c05907e50fd602c83f487ef106405343e1876a44ca117c057045d0e860038c68873b001c6334397800e31921c0c00718bd0dce0038c5486d7001c6294367800e31421b1c00718990d2e0038c468693001c6204307857e4982182c60b0d750bfe03680eb02d2054a17ec45709550b363ac82778fda1d1a138c60f06ae0a32126c29d01b20dfc16942219a261cf20ecc0b10c51075e02c83f683871a4c27d41618f721dca0a4c39d0d6e0e5a08fc7750f29029e0d2800905620e3495b8376801300240d2405b80d6033c133803b010500260038c5d00b6029c96a86af0d660e6c004926b000e31646268c5106fe496c0038c5718b21acc358926918820a441318a74814f002493586590c9a0ce435786b300b60e6c19e405b814e016a054c0df05c1029e00480a7028a056c08f92d5000e318462b81490bd631b2053c11f055e4b54004800718c2315c0a48c6d014e038c170846d0546001c9358c4d009e31440cb8071038602a409680cd188e49a462040a7800e4b5462b85eb08da0a8c9358c4d009e31440cb8071055e319405380a90de6202439e87910386058412f824f001e073c2158c53087e482c62041c38dee1f7c3b882a3000e31440cb82fb06fa0da20a4c149033506960038c5a823f016c004926b0cb2193419c811e824f07ec88d411f828a056c9358075000e31546308c51189a01441538071032e0c0c08f8c6d08da17ac62b926d04e20dac12f8c531882033401d803108462c9208fc07100a2001c159929518ca029c23080a90dea1fdc396811f0446072c0e8825d18ad047e15992448013002496a8127023e0af431185b119d9052615785b10c45049e0038c5d0d5e1acc0a4839b00124b540938d5319fe34fc1bf87ea824f00240a486af0d660e6c09341a183b608320b2c0af016614ca093d2d5000e316409391a102c9052602d81b30292002496a800718da1fcc62b41498292002415782cc8337001c6354149800e31740cd81b2825301dc88e400981a2002402d4123857218aa034c267019e460a004c1b30246030405a86af0d66)) (q (ReplayFast.packedGroup 6 0x137c449c84b078a124c4264885826e04fc7c7487f90fe22442458059110a22f420b868919f122168ae86bf0d2a22f465c889290ff224424580590026007c45e887f082e23342ea820d1a3a237243fc88509c621fa466c48b00b2105c2ea88f909260f144664d1d83f602b405e82e100aa347471681371f49347602c8055046a378c68e8e308f170b9c3c54cc5859e0e1a47dc5cf198a125447d4d1f899e3e8268ec4cf1a09346e02c80571c7a3466824823720f9345e02c805707f6100471e4cc58b9e17546624d15846208cc72a4d13921e344662982f29a1b015467fcfab1c6a04cc80248dd8026007c1068d0919fe23742718853110a07ec47c4d0980ae015471f8d079f6204cc8084cff80ae015467f4893917a175446e8013003e083402b805509c6224c429888511f204740fd8fa091bb004c00f820d00ae0154428887f11ba07ec67fce29026e3e8265cc5d31a1233fa45ec8bd11b213b445b48bd89c6139c45e48fb9126085447d489199f632e468380551fbe224446f81332079342e3df90be9a0f32e44488d0711be015409f8f9a9a13138c44988fb042a214a683ccb9112204dc46f4cfd8f7e42e246fc05900aa3a2c6fb84cf1cf1224665c88911d1601546fb81351c45224665c8cfd1a0e016405f80bd00ae342419d88511122019410a88b711be19dc2e98ce09a1323644588d0900aa071c7cd4d09997222c446c81c7026e40f2683c05500ae426472081371f65341616788b099fb32e467d8cfc9a07015402c80bf015a12bc87b8fdd21ca0ffc680c4cf116d33f602a805900ae436c86b90cd1f96422c2678cfd0cee19e467fc8df112208544284cfda1b6016486680551f96133c05e86990d7e22c43df8851059e42ba67dc0bf017614c267cc0bf0176015467c8cfb026e14c47e54cfb817e02ec29890da99f302fc05d85311cc933de73181351bd532e605f80bb0a6232e2679ccf119e6373402a8cf5825a37aa679c0551c3233c6678813302723c32678cf39025e3e4a675cdf3025a375265cc4f719721a4c6758cb71d0d33ae6788cea997313dc65c4cf18266410a676c12f02663d0a673c0551bee339c7114ceb80aa3f92673c12d1bb1338631385ca99bf01648664cdd8462396266bc35b10b9335645e81c71159334e09981391e2920fe19d883e99a3047445b4ccf817a02b41704cc99d12425c1199072907f214408e883e998f08d41199054998b223c10a88c0998708cc7444cc180b2015c2b785c8997f08d48544cbb8026007c1064cb9a1ae32de05f80ad095d32ce14d87168da71b4c10e4cb1855208721f8c48507e132be80f8235202532b615a8ca784ea0b720ecc0b303b1329622983ee9947079c11341598a060562650c04f03464a321dec3bd0cc1327e07c80190225327615082228e0f011c1e984c5082d027e02a809e82f71c1c0bd4c9b8d82450264cc6790bb21a5264bc5650af5325664a85d10afa18f4323868122be0bda64ac75910020bdc31f868099231f9c31c4c8d8d72062c0c4803f012d322e3048081191313fc2f1844a8e4f145439386f2990b18542b585ec9907010c04d4c418cce3102640c67718fb1afc34b4c7b89fa45441794c7989ea1a6263bc2671dcd31d6248863498db0d640c54c6b8a0a151a634c49f0abd319e79c8f2502d63a8a632c7fb0eaa4a1a630c2f518bf1b2c402867e98bb17d435d4c5b8c1a1aea62cc5f71871315e039807705220a2c3068b8298ab15f4629c5d10eb13146173810b05e9313e17382f4989b45442154c479e6605ac74d4c418eae10aa61ec7fb0eaa10aa61dc66f1873198c9514c3786b230d2283c4230a0d1c4633a8710986b01cc03a818a9867169c3304c3189fe30be36c8634982313fc2e8857a980f0a445cfc0b701560b825c1c015004a08322f7c7f30bdd2d16352850090eb17dc301887490171a944054b3396662d1236ec66f0db92cce5998f3b02de3b5a5a2cb451fdd2d2e3658b4a8dbb0c3433f86dd10092d66257845c96af0ba43d54b4f816e02ac16e4b4d8db213fa5a5c8050d012d1679381711d8d2cce0b4816b1d492c0e15a81e304512c061578af895ff010c04b480b8bfa091c405922506a107a60f481eb0cc12bf6037829925192be60ed82289537201c1ad8094953314c405784ac886701440e6843294cf167c1f44a6180e211ac36a4a5b819e03646d749e38a7a150c743499b933643cc29f9034933714ec2a1903688a3114435d4957890a0fd2489c2ad05b9243e2ff8818921343f484d859f21d523c62c088eda2321a02470c5650af91fae3f585ee91b718dc455c6d91001229675681371d291416317850491470aec113489f809200ba446c67b0cc1088614c82d304424af21b8c1a701fa04aa171c1a9056e0dc216dc2e301620b6a3bcd1510ef12176048818e86f70ac41bd4829873e1e642af48198ac615f240bc59b0f89205635f86ba902703dc0ae4811890e18a2407c5f90aca1f842bd880d8dc21f62404c4ff0db218e2403c0e1012d17c62fc87e08b3b17f4405859d0be11da63b49151250d1ffe3dd85448fef124c30084488ae315cc2b8802e870b243c1c247f5859609aa3f9c5e909fd1fc6284863b0cfd1ec62f187b08fdb0ba41aa47e180e201bc3f047eb8ffa1f623f1d2a10cfd1f862b285f28fbf005c1034409875a102489e47dd8086) (q (ReplayFast.packedGroup 6 0xc2443383ff044604cc80d422392060c2443383ff1a120c24433890303a6088c422845704be342a422c309046a074c4228d1a9a53181c0fe82f91a4f314c2c048459a522112111c3f90445346e11a88309a170ffc21d8d0b02663b6a685c29b046a03541ff804b003e00cc04386e9246e04cc6869005039a0f7408c821a8237154c08d800707f221b435d411b87fe0ff400383f900ae015402580210026007c87c90951fb642ec35d8d0d01aa08d42c4906f07a600dc21d860f08b63bf4133811b07b9219e0e9830112060c242a988670abd33f6150920490cf240c02a805910ce3f4c466830890cf0c2402c805510ce40cc0998fd490db02fc0568d2690cf02b41fc80bf09560c040e989030612154c003801f1a1a115435d88671a5221b467e835b10622116165884499fb074c00e8013022521b616082351a35219e00386bb003a004c63e805900aa333c09b8fbc8aa702f402c86c110ce21b4685855319f9342e02c8ccf216a100485b486d8d8202f41fe83ff10da154c66790ba90db342c87b486787f202fc056805700aa012c00f80d510ce0ff41ff886d046a34bc87b8fdf21f634342559075207a10ec22b8037032a0f7477f4d2f80aa154c68e486da132154c84a486780b2015c43390930aa61f12433c23510cd046e08d886c9a5b016472e8e6307f63982695c1351c311d3628f874c87bb0a6c0e6826707b93346056801319a10f76018808707ba1ba491b821c9a5300740098c7c91bf0e4c3df48b1846232ca184c1d30602240c18483f9017e02f40568059003e3a2c73c88df07f63a1c7488d0d0ab61ad435b86c10f7e22c42558e5708ae0b2c14a886c9a4f11542554d17a5fe028a681c0bf0042358c0534903898a074a2a5cc5f250d0c062a5830107f202fc05d890307fa14c46814903817e02ec48185311d1513661ad887089630fe42ef43018962074c02c801f0602122c26287c512061362180c4b103a602fc05683f9095e0c02676c63f05e9240e258800f120623f2652c7fb0eaa313a180c05900ae007c8478e75098a0c02481c4e511b1136673b830189a6343418084d88f8b016402b90911a2e423a26cd06d080241aa269d0e7080243aa0e9c1d3074f01646e880551e2204cc79e43a587f232da180c23310a5074e0e98301061302fc05d8532860301546768f18844702fc05684aa83ab16346e241d39bb20fe40e9800f117a13ec6eb41d380ae371c02a8dbf1b9a02fc0258dc3026a375c2a78dd51bb6118c06d88e507be134c26c81d30446075403580711b5232946e9422380ae371c05e80ad054e0a6c6e792e51b9507560ca928d231a088a0e9cdd71b9a1a4c62280571b8e310c0e681d503a637143e287f90b1a15fc33f89028447047411141d383aa074c244400d8b3e0aa48ff91fb07d600341d383a523be0c24180867f09121fe2691cdd707f63752690c4af1ba912c629a84b098fb0d6408944b1801e31f42584cfb8eb21ce411d44b1801e125425883f9017e02b425784fb1d0933ce2b285f90af9337666e8e4285bb02f405685df0c1a0b7208bc29b00964a348c68117043512c6258854b87f2003c27d44b1892a0fe467d83ff09621a14401862f0a9602fc0568055095e04cc7ed44b199f60ffc67984b1092a0fe400780bf015a015c00f84af212a3434837823310c534767ed8133207134362c683e699f7003c63e849507f202fc05680591a1933ce6798cfa9a1b12bc8714cfb87f2003c63e8059001e13ec8754cf387fe12c424a83f9017e02b426284af21f112c624a83f9017e02b42588cdf895e3dfa2e5c75505f1171e2e5864f0b8d12c624a83f9017e02b402c84b1095e3dba258c49507f20ffc65b84b1001e177a258c0571ea2003c1e6858d1e9208cc431884d0d0a14542584cd59f9204cc8134cd1830a024a660c58d197532e602c80551f2a04bc79e4c7d89d6137c4714c65879a177a449c0bd01760e241bc48918ff6223e3aa82f290ff3194342483f907e370c6d4816b1b8120fe41f8daf02de37f241fc17102d236b2109c1fd0c0e1602007c89110fe003c3498892801f21fc65c800f026604bc2628f44801f223c41f887f18fa02fc05d80550a623e6a002c00f000a084a65cc0bb017e32e42988e229973223c41f887f18fb13dc66a488f8176224405f8531111d23ee02a8df891830f7c73d48bf80aa33ca41fc87f107e1a4c4488893817e02ec27b85311186337c1fe8e64822f046408b86ce907f21fc43d84f7107d21ee33c833b18f920fe43f889110f6224c02a883f07fa37e42628ddb116f04b4712483f80b239ec02c805500ca20fc7ea488f80b2223c8774893912233ec66f888f87fa3a4243dc88f00aa334402b8fb510f60154009801f109608544608677198222fc10681fb1f5921fe448848b00b2015443f8cb91a4245744498417111e33ec45b811d1fbd224e4498d2122ba32e443f889100ae015468e888f1a1a23ec6688fb09a3b1754686c8931a3a21fc009801f041a34241198d0c912732e444988909a43347465c887f1122122c02c88931a42105c66a8cfb2079348605680bd0026007c6848233046a343410685d519aa0b8480d4d1d90fe33ec7454cb990fe224467d8cb899f30b3c72a4cb980b23a2c1fe90e891f3016402a83fd11bb3f4c466c1332061224e449885290ff224443f885310a2) (ReplayFast.packedGroup 6 0x3b602a805f023237cc1fc88bd06c6045c47d8693001623746f480dd08c6015c6f284dd009600f40e6823110c6206c428829b07be0f5c3368cb3043a19fc39587f9100610dc3d186db01da050c0cc84da8233045c02f80550016041c1fe80e999a63e5a02fc00b025a231445e83dd0016045c08c83f901d2041c05f80ad00ae012c0978e151c3e21b417e82dd1b5e385c01c8a5b034612a421d83cd00be08020d1c0571c2a0a6c03583670aaa153c67381a308de135c8ef82fb0606224c70d43dd80160f740978e2487bb04b40054119801604b408c41c3839a22c208cc11707fa0fe446288bd0232070c71242019976384a08cc119022e231445e820100150f662c485de84030fe423183fd015a015c01080131c2a0d9c7128daf0d26237470b80dd05360f641e98097012a15e42c4858d04be0d6c70986bb007a073411885510402388c29784d7103a32821ecc3fd07f238943498c6484371cac10d4119822e231400580e9117a00e41fe83f90042004c1b38e250d260f641e9858902310f661e683fd0962389208cc57900d60ff402b8e151c4a163408c8e131c2e073414d823104ce080439191af08660f6410e4119872a0d1a02fc1cd053608c402f83dd0dd204643e045058a0a15322aac5550d752336036806b00de02f405d801d003e23346d68db304aa0d6c0ae48cd80da01c40568013074e2a6c2278e088e834af43a08afc85bb340c05e86930f7e0b741ca48c5801604bc005813111891df6317877c918b002c0968e20917f194432f8338917b002c08388be85fb02fc05682fc867f073414d87290f8a0df43749237067e086a3e2c26701051dbe1658386822f002c08b876f020e32e23b7c1170272002a1f5c49510550e9e05d801d03060572180c23320ad0b7e009876e823705c40668084822f016400580551bde04b470e40878a3602fc05d8055004200741b18d6322d2135c37e88d680bf099c043400d90021a12005c2df00aa1314005800d022e3c6a006c4c51bb5002e16f83010d260fe400584c502360e9c23784dd017e02b402b80550096017c1fe84ab1e2a3d446558ca90346135c462881d11c61a14031860110020034617405f85be002c26283a7023601546df84d7118a0fe405f80ad095612446ea400b85be1314005403180aa06640d18de08017046c1d3830105be1f1402f80310016376c08bc1331e89002e08d83a705be0c043e2805f0062135c26e8693001610142f088010d0a238a005c2df06021a4c08d83a70f8a017c01884d7034611bc1fc8057022e0fac422845708a63d447ad8f7700e20e8c005484582663a621f5c3f9087600c43498117019600cc0d183f900ae012c2ef858d07d601940998f3507ba3cca1f5c1331e6d045e1a588dc80630d2c21d846f07f202f402a8f1510da115c2aa8e951e0a1aec0cc803111be3c2a018c0551b7e032c0198f1b00ae3c240258013003e08d414d83dd00622334783405f8f8a0e9c1fc811b00aa017c26b8cb71e29017e3e2834b02360e9c237830107f20b7c02b8055108a22f465b8f151ea2068c46c8eab08a6116c7bb83a30f4e3d6c038800b853608d406a804b23fe017c8fd811707d6002c10b91de91b30d2c1fc8cb70d2610ec46c8f5b11bb0b743d3cccf072b0e543d348d9819600cc02b8f510096004c00f823505360f740188f49119b097c2c6820a917b02fc0568cde908b02fc0568d208f8b0f341d383fd0602376c16f85538d2612c21d3c2df098a0e9a184c0bb003a45a2180c2df098a3ce402a8f0d0266373216fc11b0a36015c02a801f05be233442288f90602236423785530f8a39547428df51c7e037414d84d7103a34346508e35231a0734118821b05f60c0c737830919aa155a3e2c8d90aa6146c1fc84cb0f8a22f246cc0590a36015473a8e771bde39ec29d84cd11b21f162ab868f09e2238a180c05900aa0c043e288dd08023f4485a84cd19a1237602c805511b9233616f811b07f202fc05680550096007c4f188cd07fe342c63e8f171f823f8406a82351a1a3eac2558f99006e10ec22b819907ba3af263ec11b18fa2332685c05700aa31f47d848cd93c6016402a88cd1fa604fc7ca48cd93c6016409b88cc9a0b1a048af82f499ab02f405d86c106f1334611a885093c70e9408d805900aa278c73b8df518fb135c47249e382360b7c28d805900aa31f47298def099a278c2ad4c7d899623924f1c6c11a0a2142481c6c10ab523e602c88f912063dc42008f6e92070ffc1fe8f7c91f301646918dd085bf015416f88f91bd634ac73148f980b2015447c90cb026e3f0a47cc05507fe3352422c0591a5a21141ff83fd21a9211686584012191154e0e98e8d07f63a2216fc11b05be0e5466742df8a36156c16f41d387fe074a16fc3f9196e0b7c18088bd061301547108e851bea14fc26b88d8860301541fe83ff1a390b7e1fc8cb700b20b7c45e88f921c50b7e28d805900aa387473b89e31bde133446c41d387fa43e208dc1d30602240c18485530236157c1fc8553000e02f4056801d002621b435d884518fa0b7a08dc30903a60c0448185530236157a433c1d10e2d046e481830910ce0ffc02a811b207e088e0998fe08237074c18089030612219c1ff811b00ae015400f82231f823ec468682351f5621146688ebd04ce20c2422c01d00260d6c08942239206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec3218c609a6b446c3fd8647111d23c60fe860311e2084c699c63f1a2134c601f8092917b22f43424179837a05e2604caaf0c0e30925eac1fd03f626b25e5cbcb0a22143c5ea4bcb981214545e54d2f8cf615dc3304d2d83fa07ec4da481d8cc62072695cd230a1e14545e64d2397ae14446054d21891e151268ec66d17d9346e335866d1801346633187e29a17446433f4d03808e0f4a40ecc9509fa18fc40e4cef83ee2882676ccb719e5070e06c81c299cf14644934ce399c62f5c672c519132d338e28a851712fd337e60c851517b9336e66d8ad70a32252266dc5150a2e250a476c5f911da325a3c5c1fb0f15269e0fe81fb134d336689b8c9699ab1b2c31f82f299a3296408e8a9498f7199c63d4cc183f626da65dc5630cd6446a65cc2e70ce6122265bcc5305f132ce33d83349123224488743bd85ce0bca1ddc3bb07792a262fc8a88996317f42fd8a4099571b2c17b4bd997b2181c3028a8a97b32a943048bd8951317f42fd8a88995312042e64ca580820252650c66d131132760708094992b199c3f1489185ce2242645c6770b992bee94382f505ce2bea642c66d0cde2c8a63ec07918cb0ebc0174c49837a258a5d1c4ef09e22e8a617c35710292d5e07b8112870b0d841c24afd8016230a3d3c66d0f4d2a6e156825c953300a4015825d018a358a47dc0c1018623ea3bec77d070d1ffe3d687fe94cf041c9434a5b828a1fb24f1c5ff0fc1128625080c692971af435d493da5a619fa497c66d17f923f6352866716ad07ae0f581dd0b2123ee12e802d1ac523e6448868491c7140427e87fb22a233b434048cf8b9e15bc46748dd8ac617fc60848d98d26386246bc5650a5d233e33b85c2919b1d4c17948c5823a455245ec5cb0ff51de63bc83869163006c106489385ae0a52439c7ed226a10aa438c3df0b4521b633f88538cda2b9a427c5cd0b8a174c89e482b994a443a1c2c385221d20768a882f490370b3c40447f3892a18e23f0d2a10d091f163378abc8f831a8457a47a789c21f8a38fc5191915033e067871e8e4717fc64a471588f22a62297c5ff0a5d05660cf81588e1f11c4533470985461c3a258c4690e1107960f284b0823700e408d46ff8bee321237bc0e115350a3e070828e8197032c37f462180da01c4672914b19c601bc66d92d519b249fc67786550c9a1882374c163005646740618d6303520022043c0bb00b20e0405f80870a660e82369c1ab05f9057e0d5815e8c67167c002462380da01bc3f646218b3e1734485459d8906102227fc4930a8909ae443826b1221112608382f884db13cc2ab426b8bea09b413584490fc213fa2a8c1db044d13fe43b860d120d11262fa86a10cce1fca135c6a10cce01c4037859d00e201ac037911704d618c427f85e3089109b6136860b11a909b648385f504da154430788cf0fc215943ec86e10a5e213a136c5f500de01ac0fe826d0e8a4544363866705e6190c28445518bea21cc3f085650fb21b84419852f83f615f228fc2c1073d1366157822c89a700a400b820c89630c4c11544a983b608aa223c5ff0af510ce32e85c887d718e4455868487bb038404c41238902048a002c0050da50e9e0e88c9c874b17dc30085ff17b10cfe6788e6286132ecc30a8bb4860319ec2b785c283a7074c74486f71d19074e0e984d285fb04148b442dd8356204a13dc51322c1095e33083b1040315dc01741a383c6095a08ccd19046a0c0208bc0fd231503b60768117125e07ec49e411783ee07e44a540ed923624a40fe891c81d31884062862280bf010c049404b8a2a111a010c59f1961002e02a802100be045c005804b07fe027609c8f98809701546fa803182763782010c05500be045c01880211bc20fe405f80ad095e0ff402a8f968043002c09c800b00be01540108dab02e2012c018810707f202fc056818f07d612bc6f9402180be01546248c4b006213741b188bd00160fe41d28df311f6125434988dd11fa37a4010809d105605cc34287fb0c661402010c8fb00aa015c6f283f90042004c1e9858d1bc608c4429409d80be01541fc88bd00620e946f988fb0d260d8c46e8de9092a024443882c910a5012e018805500be045c00583f9017e02f405680570096007c04e8de51bc204640748df309520bf421d844d1b5637c401c84690612377c38a82a104ba379a074c05f00aa015c6f288bd022e002c23188fb092a036c6608de3007a07340748de9053603b46d583a70346377c1ad8169105503b624a800b02e2099c26c83ea81d31ae402a83630f4d027602a810707fa0e94074403180be22f408b800b01da00c401a854f07f2080409c809d00aa02ec02b801d1f1e3e747cd82fd0d260b74660819f1d6a3e447c68f87046a05740b3833e840300d42a7805507f2015c02581391f1e3e747cd82fd05ba11bc75a8f9100d6032c11a829b25b2485c28f8cc11f1a073413387c5021607fa018c0ed00aa017c1b183f90402155417e88cd1b56015402f80ed022e22f42a78df7006211bc6f0800b07f200e4066817104f637e216fc5031be109ee02a80571bca012c16e8de905364b6490b87c50106378c12f82de84030fe443641a3823202b402a804b00260e9c04b8ddf08a603ac6f88de10746064c3674119817a015400f806f00d6379c6d5827b04a903b602f811900aa23ec0768cc11bc5) (ReplayFast.packedGroup 6 0x157c2ae859d19250bd60b886c10abe13141a584f50aba167417a86bb1927324c0b381ab23393c9666983fd1d8f04cc7884c9382e205ac066807b00d60df47948f2b1e4a014c231839307123c8c599829d032e0544984909306d10bd6360855f098a05c40ba816b188a17d4360855f098a13cc649863d0c7e19b45cd8ae7142a0bd403287591bb617442c4857b17f9324e2fa86c10abe137468c4c8f802e3b1a622cc45192604cc9358c8ea1df3ca479583fd1b8143ae1a4926b1e4943a612a8dc8a1cf06bc4164f0b9e1640f46e54a09941202044d84f599e0604cc6e04221839e09841104f579eb210fc7ab4ec780560f4a4c9c02d00563b1a4b2c993038e2592872c6bd0abd438e4aa8927042a264a3b2c56f0ec90ad60f182b5044d434e850822d0202030409550c9845a030441643b588fa0ed40eb4443888609ba85fd0bf16f606f44b450bf838e06ec4cb4ff785664654896433788260cda2a2c47308ce151230fc4730c3d013e0278051061d3bce77990271ec705c40b58f6305ba3fda69ac2c10c7115d669a863d0ae934d669a8680841f012410747e18cc614643f050b98d7a13e434a50b78b3e433a85ac5f70c02282a857c60f05b542860f3822a906b01dc039828b106907960f281d71b1a00b418f822a87cb11a41d183e4a137101c3c840eb81d6064c0aa4f0b827204cc78549178b36168a482c1331f550c0e84483032189234e02c80551f32135c818454b8cda152a3d3c8d30f4e2392461c67d06851e9e47f800b0f4e230a479c4f715f9234e48b88f3001d1c9e3008726843308642d2435385d20d4a454c4ef18c11e9e45486a5078a0f2446989050a2a18143d3509385f60d0a45bc12f116d424632e864f0669423e71d859f1cb936be2fc8daea1171b042ae4c978bf2325a80fc60d203d1de63bc9286a0fb144427e507b89e6156a836c1331fa541ae13d87138e264a1a630c10b18c1414614a829305aa0972449c08b112541260218047030d23de03c807521a63fdc86d850311ed411e0c380af012d40f609c812d1bd122e627484f1117140de1ac818e8a37146c2ad45c98cf6172281ac4190011407e2b982030b2107ae0f5825c99eb270c21189be84d3091c1344cf1937a13ac4e2434999e2386467a8dcc8587053c16183488fff143c3ff4fef8d6e063a63bd0a118ee41427f2c14f0012345c1b54fdd86c22af27e8c2ad04b13f2e156825486a3091c1a842c384220b0c13180a28fbf00a43ef4c65810e062c0c780751f3603dc929804718ca00227a0c09d1e82375c7e1c1331e2d02767d9809d1be93ece096812f1c413e8615b825c9a2f084468b4f9b805a00a48b4919901863e1e6b180088f930cd43e483309daf398c85682352111357e33d8f090cc1331e76b8e2f198e411a6accd591abd08e60fb82389eef07dc2154f49866a3d0e08086609e130bb47a1473d80861cf276bcf091dad3d0e177802e9e7b002c4254f3b838e3ce628a848f0a993cde84490650466398a784c237046238ea479c8ff11e614744724f079cce42c411a908c9dff4434017810f098d3bf6048845c880712442014ee78272394276bd07b198e3942763c2f1076103ee07c80fb0cc13ad62488e74915b002c45682cf109539d630088089cdf120c20b4e5789d213c453c4e419a4e0bca711cadd0a222ba270dc1fd155d21ae005886a9bfb42b486a863121bd0de605880af06f136be2b285ec9b5b04747e44da78cf61712438c61510e1369633b86bd09f2458a634c6bd09f231a2251c4a30936031a699cbfd0f4f198c3d345759a6615f2100c5750401367e3038d9e801b00342be4127982a2fb42b2866d024e287a688cd1119e5368e16591090a820e1a6cfc66503fa367627e86e122a2366e17986470af9278e164823e8de7108c379400d8ba200323a0c2990e811e9633289e289b70bd43d284da9b2b28142888a16998307f46604d93828a0622660ccc11495364624985049b1f14043bb876e91c307ec4704cd98c2a2bca604c5f7181130363508cd891c30ef462988e08e0b1a8c3508c0c8ce71d5438244a18ad619cc30a82150b49126624c84a097b3108c2224a8995122f626c6c3b703ad362e16783ea9b13040497b46f18de2441a4f9c2cb059227ca6c3c47f07dd361616486389b030b2431b4d7d88ea0fba6bdc2c907d531ae0e38c6a97931a8c3508bc89af312d428e914e8fcb0b2c31b459b8b361f926bbca6d059e26b26a0c2cb059227d2658c2e70f552b6e0e38386948f32c456d8a46911b15bc44647f18d4235023f1c7f10d960bcc321863f0fc52a8655085fb0bfa2a1a550cbd30c122a826bac64305e51fae3f5868086170b9c337830a96b301cc03c80ab01722d626b9c493092a2b1a270c4e1159135c6574851d15cd35be3e08d678cc61f8256dc60915b5358608e8fd69abf13a42788b9689ff145427f47ab8cce1eaa3f8c8050fe1357607084ae9ab719b43378b1a8e63124c28a87309ab313842758b9a8fff14743ff9106955b17dc5564d578b9e1a6a3d7c5f70f5d354e32884c10d2935460fb82f29a9f1fa43fe86809a9317242e28d47890a44f26a1c66f0d0135063518c149a7b07dc1de4c958cde3252556c60315591e963aa87a495170ebc20c47af8c02180c54546f18de21eba69dc66f165934e614f91829a6f1384601481d903a)) (q (ReplayFast.packedGroup 6 0x4e4001c0cd00d21b041be8535000615742af84f30b3a03bc0448033022a072438d9217010a1b042ae855f0b3a01ec81b8033022a03341be853503921c6c90b808300ca03c42468f6f07b6249208ac193032a43bc9358f111e2903c612f843b009a1b042ae855f0b3a0334035837d0a6a072438d8719235a1b5414b8f2524d64bc4877802901ce054c12a82451b0e3d5a044c06900061b042af84f301de157429a808901e236fa044cdd50b3a37446ed846300a60334035837d24d64bc48778029002e00ac073819303921c6c38c91ad242e1b540a981150112020c21d803b03aa0f4a08ac29704be091487440f180d2000c360855f09e614d41be80cd032a072438d9217022a376c1a48785069616242c683951b8a016c6e540ef80f640dc4bb400380f640dc03486c1000603bc078815703260664779926b1e5d055e36080cd00d201ec81b800301de00cc078855b09e613d44ba84dd06fa122c29a81c90e3a1c6c371921700ce021404186091af503c6099854f0b7a04fc78b40ef81e2156c6ec84f3255a25b46e884d71b7e49ac6e08431166e25ba001c0cd00f640dc03486c106fa14d4001926b02be13d42a780ef1de607240ab87191b7e37643da846f09ae14920abc0ef0066014c93583f906960334035837d03921c6c38c92170106097c0998f1908de32b436a8f0f05ea3c6a077d26b07f24ab47638dd080070fe495680cd00d20df429a815d0326072438c87b5000637440778f7308623db4235832c81df153c09f8f7080070df406680690a6a05740c981c90e36485c2ca91ad01de0d7c0f1800301e3153c2de8dce8007310c6ec843108de374c1d18503085e05540ab8429000603c4220880b0105078e077837d019a01a429a815d0326072438c87b50e3646b41fc834b03c610c40998c93065206b452e812501ce0552649c1931e323c4c237832c83c70ffc2a785bd1f8503be1be80cd00d214d40ae819303921c6c8d683f9192603bc0f1854f1b9e0ffc7e14dcf9bae372609a8dbe81df3c6c0778155086229742a78ddb07fe3e02649c06902ba0fe403d90370b7a078c2188a5d131d2cde2818dd294bb3e0c2818f7a8b7b153c0d784c7097e04920f1c05306fa033403485350326072438d92170e320d2c03586c10ab613d421881e31bb23da47bc803308d2020c36a825f05e9078e029837d019a064c0e48719069601ac23786d5052e16f46e782a705560a8c6e38ddd1b92078c2d882288b7b10c41be80cd0326072438c87b50e36485c019808304be0bd47b3832d8a06148a17ac297053a0a9c15182f5166e3d340d18f5485eb16f40a4415d87f24ab41a580cd00d60df429a8dc11e52013401983ff1e5a3cc42a78f2f033211bc0e4871b0e32485c36a808304be3d641948f27054e0a8c78f81a31e4101a664982f502ba0fe452e806902ce05ac37481711c1a3cc419481331e050ca602a81ad0e8e049418c8329064a0cb41b68023002e00ac7a484a30b060f4a779c199032a3c62706c167195b06a48ce4c9385ea057452e806902ce05ac37481710d8237040af84f521d60e242aa83f91e552b46131829905a529fe02383d30c2200b41f3828a94bb1b0417a815d02ce05ac03484c50ab60b7453f838921362974701420f8b1a083a52ec16b14ba0ffc7f94a7f8d8213142ad816705ba0bd40ae83f902d61ba403484790aa60e7c975854a8aa70e2c53f406982ba0bd436080690aa613142ad8167098a011c1fc92ad0226059c16e816b00f603d45688167026a3bca2a9c06902e205ac875415f8ab6057c26343d588ea12aa034c6c107aa156c17a815d09ea13141fc92ad00d249ac0b381710aa6376c40ec1331e35154e40e85528bb70d0c2ed8c4586260c7c599c5ab0cc120761e683f9220a4672034c16702d61ba41fc817100f60df47978dc116663ca40cc846f009a3cc4032881d166e3c8c03487871e392cde1ec8394903b0a7415382a31e463c7c79080e3195a0e521eac15d07f20bd40b8816b02ce153c1ea84c7255a057c7948dc107fe3cb21eac16705ba059c0b5815d05ea153c1fc83d5008e2cdc09a813f10392cde3c88ff887ab011c1ea811301ea2cda5d6c3d30056044a59bcad1026604d47064ad19bbe3e2c1ff8f8895930e4c53f46e98dd2034253fc6bb08aa1e6a40ed1491bbd05760ae84c5008e059c5ab881c94fb0a9c36a481d808e207253cc407255920760b58167022603d42a5c81d0a9529760b38f62903b04fc09a8dde8a9738340998f8a82bb05c40ba816b069643cc26384dd09e613d40ae8c9b0a960f3440e8a7f15a22eb46228d9e903b297440e91170cda2b2252ec6030bfe29f22a5c17114f2424c52e8b370a962b1a52ec08114ba152c51f415d85ea43cc26384f309ba05c40b58c932216446422a817102d6059c7ac910502b929e65c3808114f1446622a85f502e20d2c0ba816b002e00ac1e985851eb2040c3308669222f311468c510b88aa49ac8828125002e00ac1e985891e61441605780c3095543ce0b8816b02ce1b04260855b02be370409f8f2c992705c40b581670d822edc27a915d0ab6131c873815f1eb10bd6360855f09e613d417a8c93176d424e53f80811721324e360855f0aba167426284f309ea324c0b5817121de49ac7928f2b87b2376a649c17106961b0464986ba9e230ff47884c938d82) (q (ReplayFast.packedGroup 6 0x232c28788c88ea3144428a88e88e9f19f41a3474d89e6131a394c6b708491c8613282631e8d1c763079126819f00cc067471b988e3c720b7ced11fd205bc799452b817202d427a852a8e33183464d46f582de3b4a319c07300ee18cc37a8db104c236d237ac26304ca38b2219c65308651bbe05c80b50a6118ce6d98e2b04ce39122edc2e10515167605c80b70c4d0bde67d82f68b2b1a842fd85190a01154e2fc88e08a97342c64b45398d560a92292c98f0a2e302a283c293092f037c04a448d8d4217dc68c446b911e191c2bf421f839a08cc10f44518cde2d2c1de444f938a2bac0fc8a4488832f546778a9e887f46f450844398c8e0bca20dc5ff0b021f3c3658d7522710f5622780e107a90da68c8857a865b105c196836588ae1f721aac56318210cd62fc8c0c865b038420b43298cf60ce218fc2e9048e0d5217fc56b0c2a1faa11ccce904710bd61988335035a3d2409242dd83ce0b7216fc0190efd0b7615d8323044d0b4e01f809a857f00fc017810f01350a960fd8574853b18342c842998532337471b4299853208d4119905c8533413c11b908284ab1acc358828d1fc907fe15282a1053242120e7c0d50532073c01b8261046e0b4c3a681fe848b1ae40c5424383b60f9a107c041100d078e7c383af001105ae25a8506814b121c92c406982d601a4052416b82e202920b0c17102d23b02078c4710c6503be23b83f481d7419c85882312119033674e8f1f02d63cd2052ced502d23b12034c16f1fd9017651789cb03fa26d202dc1f703f22bba01dcd4f0c7100e601c8abb03ee295201cc1fb03f228ea001c2351dc90006360837d0a6a03340348003098a130c2af855b00724a6c0a980ef06b21aec078800102be00ec1c6815d00b61cb40b086eb046e14840e481951bf2379420885890bb20c5c15d8ca30cee176a01dc0cd0006131401c806901de4a6c36083590d76156c078800102be00ec2af845502a611e41be853507362b241e4841100ba184412f80830dd614840e48197032a37b202ec13303c5000636083590b1e00041cd8281041100062c781530d82157c066837d0a6a0e348cf815d00ba097c13c8001039202940ca80eb006604fc0678157846a3ec2075c45500f637e42088a7e800309e412f815d019a1c6c90b800101060a6414d80331c7101762c784550c21000639087510e36485c38c815d0b1e1154066807b00d6097c13c808305a6000402e8a7f0822101c07581351bf103be00184c500724a6c034837d0a6a03bc12f8c9b0c1a055c381815e83ab0724290874e82af033401d80830dd614840e481910326204c2a540ef8006131401c80ef03aa057a0a9c15719ed03be07780390d82000c262855b0abe01a429a81530822083a0a9c37d0076054c132929b08f2011c564811300523f2c0ab8e46841f14d41be806900061314360855f0ab600e4077803b02a60994071820f026604d44898e4a841f078c4898de683c704fc7f04153819a208441180830f321bac29081c9032e06546f6813f1f9d03be07780390d82000c262855f00d20df429a815d02a607540af826702c224cc11b84111bf1075600180470f71054e0668003098a00e4023806906fa14d40ca81c90e36485c02d87b902bd03be00184c500721b042af855b00d214d41fc8153255a03ba0aec15d027e04cc7e0415d83aa37a20a9c3f9253611e402380cd06fa2b242a9811305ba00a4073854b0326072438d91ad02a6055c7e58e47069a396a077c0ef0d82156c29a815c82bf057c09f890482c3033402d87290dd6029429081c882bb011c066837d05ba044c2a580290326072438d8721242e1d4402d816104b62b440ae40ef81de04cc0eac1351ca905760ae813f02663ee20b0c0650fbe057e71a81351bc50576715820f1c9d055e09f81331f91046e1168229063e079a08acd2705ed03be7e08de907fe3ef2013c02707a503ae6fa8e771cfe065423486d4811303ec089408583be0f9a01cc0030d821314981855a80071b04001813b0072157c2ad85bd1e8100e600180cd00d200e429a837d025a022403580eb0a9e1674077926b21ce4bc401481150326072438d8721242e058404280830876097c6c3811b1cc210fc72f411b85f60c6418e8157023639b20abc43f1cd6046e1b28369052e0a9c12a8e38822b381c7018e0b00a6118c18c831d1c0a37fc0cb82a7230103be066807b0d820df429a8df306c637bc1a4846301de065c0c98ded1bbe0e241c6807501ca40f40788df1087e046c3778539092e002c31882bf1bf503c62288d8681df00e406681c90e36485c042843b087e361c6f840eb89e6000c066806900f640dc29a837d025a022403586c10aba4ab40778df706c637bc1a4819900a611bc0e4871b0e3246b436a80eb1bbe32b46f682ab053a37ec785847b159103ae6fb80eb08620b7a077c4f30d82157495684c10006033403480390a6a0df4044806b086203bc0c981c90e361c648d6921701d60bfc0428083022a055c02986d501e2397c2818e6482af39e42818e72822b106c740846f1ce503c612f86f5052e09140788e4d0a063922078c255005207a419092f681df03349358003011200e403d903700d201ac1be85351c1e381c704819900a60e8c0e4871d0e361c6490b8a6101060a5c12f80ef0872072c12182551c0103be084894c8113) (ReplayFast.packedGroup 6 0x3a7402880fd1d2e0acc75080d501ae03140368297005648dc1da91fe80c30084759810101fe31cc1dc402181ae028407e8e9700da040407f829718e6047c75082af02aa00846d48eb100c216cc75340619d3a0144238819125b100860aa872b0142047c75082af1d3a014407e8e97055a3a7c0e880d700da0a5c21092d902b23a9c01080611b51056605080c50056075a0aac0fd1d2e028408f8ea105623a941568e9f069a0abc74e81d1018a0a5c015920704a617ac0ce411f823e3a74751831d06fd05462da8b32823f03c4015811f08ce11c47558ea702da3ac208fc0d51b52035c07e8e9700da0a5c05080c50056001408f8ea70b3e1e841d5411f83ae44f42c983f92571035e07e819f1d2d028606b80a11d5203260158d6281430564753811f1d6611b40a88023003a001406b80c70192028475282ab1d3a03f474b82970056075c2c981550a663aba0acc11f1d660aac74e859f02a2008c00e800501ae031c06480a11d4a0aac74e80fd1d2e0a5c2348159033f064c74c415980da0eac17d874682ab01b40cf933707550546011801d000a035c06380a11d4a0aac74e80f11d423a8c18c838d06f1047e06b8eb1020203fc63985ad0c51035e0508ea505563a7406b80f11d424a3c75140d7849a3a7c07e8e9701ae3a9c241847d090a3abc754886f1d65035e1838eab05563a74105824d1d3e074422f805101fa3a5c036829701ce31bc63880d71d66121c2408eaf1d52067c28188e9074605448ff86fb0e2e1c348fd811f0b3216840ac815507ca10bc214834f09a2179461f40d783a2117c07e8e97052e00842cf873310ce4b9c0cf80d71d5e0e8c23f8ea8860f082c1268e9f08be02cc0508ea505563a7407e8e97052e008c23b830708f23a9c7598eaf0b3e067c433420b9b5206460698e9881af1c046d440a181fa3a5c07380290142035c3868191090e12047578ea902b20d3410541918142040407f8c7303220ee62d68eb0876b11a40cecd631d51064631480a0828f202c75340d78142035c07e8e97033a0aac74e805100da040407f829718e605440a3846308c23a9c75483b90769051e01580ff0202028407e8e97033a01b414b82ab1d3a014406b815100460074002845f03223abc39780291d56051c7508da9046a18a42c98cfd04150646639846508de3a9c1dc891307e1035e00e8023000a032406b80c708f63aaa050c0fd1d2e0674073801d004600a40028eb30322032406b80c71d5611dc23c84751d4e3abc754850301421e4c258820b84ba3a7a050c0d71d5611e475784751d52140c050870d0a4e055429181bf1d310646759820b01fa3a5c0368297033a0aac74e805108424a348c6802b0932167c0c88ea689330aac74e8029000a097474f87a1074d1086238846d1265082e002820b0cf620b2105c5931d6603f474b819d05563a74028810101fe0a5c00b802918e619842b7825d1d3e07441a684210e12094c12f85eb1d521264433820b1d3607e45aa449980560074011800508be119c238841f1d563a9c24c878c884301b414b920725b211c42368ea722963aa2155c8e105550fa62dd85c10cc10dfe002882c855700a4113429786fe0a5c014822706fe0fa475982ab11950fa61bf8297005224821bfce9d05423a7c14b824d805209720d3c1251d2906461f9840b1d6105b6207878c800b3ac40028ea701860eb43c440d781ae36a2002c9751d2a06bc7578191000a132c75684131d6100162108e9d12ea3a540d68ea5054e05b47558e9901b636a41fe846306fe00142cf81a71d65001600282331d363a8c3c38eb0834f030c06091be8323108474e89751d2a06b475282a70322069c74b806d02da3aac74c80db00a236a41fe846323fe47ec06180c104990dfe0b68eab12ea3a5474c81af1d5e14fc756855907f6132c5cb424d87d21c3c2c9890482db36a40b68a3b1d4905b64228e951d32034c0d38e9700da06bc75784211d3a0a9c758848b00a2064406180af18e631bc63888a514aa3acc20a8ea3095e14d42048ea708de054436a85210e9615547508235049a0dfc30181c902da30c22aac415220a030c05784af0182237c3ce860f0aa928ee0d68a3a94c307a412e4a5d881a03ba06ac0d51b51232e4658ea4884336a445284211d65248649082288843108475848a5914a2956756813f1d31229674c88a51d6204cc74a8ea30d26034c0c8804d035a3a9415581a71d2e01b40a88527035e104c7578e970322030c27d85350a46140c6928ea8914b11cc52a8eaf035e229252ac47108ce11b47538eab1d5210341f04a3b908a3a52095c1ad025527d607f8f4292eb3a640998da892673aa41da8ea6924316c475849139d56103c758489f8762227a482c6291d65019e06b806691d30ff46d448e1863a3a8a465c3171d45219e037886681e308d46d440dd81ba0aa411a83fd01e11da63b4835283ab09341bf819703a916b62d68c328a87150c29d900680d301a463348c996522dfc1b08b54911f409c70c81371f25208e8878b28904304dc09e813f1e09204e409826504c23aea409ceb704c63e92405c48503ad000e77780031b791fae6578e248f731ee40e381bd12411ee64fa81bb124d1ed65a48b2306c22dba3bec9bb134e27da2a3c1c70efa151a13dc1c104f51e6628a8d908f0b1a9435088a68eff124c2a647518ea2)))) (q (q (ReplayFast.packedGroup 6 0x1663608359073d002e0058afc80af41d474582332131002e00587a680ab3864732853f1cc1007e360801d89e610442af400b801602fc05d84f30a66240a009c66f0075003e08e82e709b5002e4b0874f256a002c02a800f002638d43358ccf1ca9004e009800f046a333c425401380aa3422005c01f0016004c106874f003a258202ac00b0e9e258402a801f00ae01643d4844680af333c007805700aa021e159815d027e04d40af82311bc901661f3801d8baa0d1a005c7a7199e003c00588b300b2015400e8087059e37a46808e52810f003c00e8cf911650076056800f12c2021c00e801f017a055c09788ad10963d7498f83e712ce0d1a0abc05700aa055c7e040bd801e22cc1678137027e01547c840ad801e22cc05e80ad00aa0b6443582c7109b057470b8f91026e406a425c00f00ae212c09b905b04664202425c05700aa3e94418c2331f5d207e8048e250466404a3a7c057001e02f405682e112c222cc02a82cf068e1fac479815c8c6b18542fe46278c1a449a007c00b10961e9c3a7800f09f2218a007c6270016003c42d874f10c6174c42546278c4e18d238dc11d1f31189e05e805900ae171c05f86268c6b216c007c00f017a164c05f862900ae015448486350e363ed42cf8fe68e37133c472463580b2015473d81371fa9003e3a7800f10c5111e02a88211bc204c46e1400f9e7a26544b088b3010e1a3c42a8563088e20c431a871d103e31a40dd88ff001e214427188d2888f02f405682e112ea1ddc3e384468c6b21344ca885510be17fc33286a10c2a22943f3863511ba10f438d499587923cf24bac8b300aa0b2c0ae876e8e9f1d3c4b0466b80ae08dc1188e3e88eb19ac23a44398f8e1d5421c852e88eb17dc30a847492d31a8c83e496786b618344a5496195fa01540a384f30f4d0c0e1818fc89213016402b8908820b17dc0824933846e38fa490cd551011244e82a869320b520363008c748b4303ec26185a08e6f1cdc187471b992e20346d7444f8882113a0b7c71b02de05c40b48ebe920b35c457648e99dea05c4814426184c23b72471c06b00e23b2a470c06f00d601c477444d589aa406246fd0a9099e3eea46dc9b5059627ea465c7bf018a204a1d1c66703f632ac1d148a58f8e325a17fc66b05fd227e020820c91271454673487f89d221fa150c6a516b9093e0e882a1049d12c605984b0911f39643188e8890df04dc8204867826e4042427c0af018612ba3a5c74b12c1211661e867e905333044e6881983f207ec5254721a1c242dc84640058e4200120d0c0490341204e07184ae901735642718ba88fef33a411f447f9ab22e642768bf4819306ac23f80c922d11c4e1a785cc84f7042c13d45458cca17fc5a243358cca0cd213dc71304f50a7e14f854523051e2e167878a8fcb124c31c47e38cc6238a013c015004d1ea6410813b1b910dd635b847706e91e862fb8af48f27008c089478d8bf20a923c4c5ff07711e1e0fd837e8e971d2c4b4477f9fba2afa36ec12d0db91de651c82cf17091d2e1b089588e673d1445b8f9c8e5f0ba40fd8d108e1f17fc503470d8cde2c5a2bfc57f16f206ec4ca46598ca6196432f8a60825703fc09545fd8c061f92134c5fd04d105ae288816a86cb0d6444942c3a3560b0a070c0e106c91c261ab90508e03199c3f146fb8cee213a339c6b318c9192e0988fb28bcb14543fb45c185da34ba2dac3e1255a11722d0c04522b50e4602183af08a60f4a1c5c38b07221aea100c4f50d7a155a088c111021e08022ccc2bb045915fe0de81c712cd156628a877e8aab122c31c452786c2120a0d3c11d034d148e16080d681cb022c07244d58c6240aa268c771082d12c60578530893340ec3499024855b18041564487844a07b223ec48b08f9120e175871088fb13d4872447b89ea131a080c4f5024a03d408084c682a71b041ac882902a511d646d868088e3041c6c9446f80ca1012234c4e91b59119e32587a888cb173c43d445f88f612ba217c57704b910a60378aaa86f30de44098eb88573047415c4421996e20621f8ccb7121d0f962c485d884771cd411d43b983f6199c6ce43b78c0e07f43e387551b350ed60fd89aa8757145469043a9882a129a1d1c5630ce213521bfc2e91c810de603d88131f46099c7db426380f6098c63b434f876e44f201fc18b007e06221a6c4fd0c8215ea19fc6050bf63092199c03f19390c1e01f80948573042c0a08673189d079e0fd81e705f10ace15982b91c2e08cc80542b9846e08c470a42b39ffa384c11a8ffa855b124c31a42aba13e41e41198e92852f0a5c80490770a7e41ca14bc297055608cc809853f21390aae712853f1d210a5e661909684a7190488d424d8376042c3bc420b86b606220f3cc530afd069e34281410db6200a0cfc5ff054906760328e66832300ac00d811282db3f1c7b0812f1cc1056619f81591e1a04f46f54159826e04c46e641558ca2197c19941538d820d641cc40d580ae03520a3c153111d047e1738c60820b185431a4103846e101207ec60f1df903c632e864f0661035e1ac839a81ab076c44f40a18c2a28da010c1e7045100166d48e990042001409981a6804300844ba8e9480c3040c08283e8804300ac0108eb300c2051c05080211d660af474e80d505723a7c1598ea101e20ea417d837e81ab02840108eb3057a) (ReplayFast.packedGroup 6 0x19bc34087fd009e0f341e484f109d2198c5ca896b170d013e01a84f109d219f448483c50cde1a043fe866311da2ef44b58be6806b00d4596804f006a19bc33f87fb0eaa071457a404f8cde19fc3fd875506c200d457a804f079a0f8c40286d10ffa19f41a286630f5e0e0c50589691439013e1f1866f0cfe1fec3aa803515ea013c5168d3d15490f8e01a8af50cde19fc3fd87550cfa0d14627810706b626421b0c03513f219bc33f88010bc20f8c1e683c916ce0d845b143e393f219bc33f87fb0eaa2df457a82eb83f60ef201ac5f705d600d41f183cd162d0f8e17583e3006a277c6c5849107922c32175c035087a2af41758b28887b1a143fd87c7192e27621f1c03516090bae2b285f903f6003201ac03505d619bc33f88050da21fec1f182cf0dc10f8e3aa892d18a227321c2c1bd14d900f61648a6a806b19f41a2866f0cfe1fec3aa88050da200d4175803d070617dc6c583c915a612441e68adc87070b3c6278cc5020e04b409c838305b639421c1c3e3041500f64e686630cde19fc01a83cd079220042f088691402283c50a840300790bae01a866f0cfe1fe440085e705d617841e683c916ca2da41b0c06509221012175c66f108e26ec1e489ed13e202f44154035806a10f4337867f100a1b443fd875505d60b3c464838285d727944e382eb06c20e1436e928687c70dc46f54035806a10f44fb867d068a2db423483e288eb0a4c54d8294887b19bc2a543878826177a01ac67d068a00d42ef84fb21b90bfe2a08cc4806b00d417f866f0cfe201436887fb0f8e0b3c1c381c7192e306201ac2ff07f22294337867f0cc6215c50989c7006a00f21f1c8630bbe067217fc2ff0cde19fc3fd87c707c61fe43d188a516da35e45b843e396ea235c56042ff8cde19fc3fd87c7192e27da168d2f70691086628b8d66842f269c3be81f914790716628899c837312545434143892a041205dc6ff087a0412033c1c5230500d608e910f0ff21d7c29388030db6200436c85e70cde15ac10c83e30c6a0bfc30a8475020a16941688051042e1d0495e81b90e7e02ec0a186e3006a019a30dc1bb12910f8e2b5861b07c6168a10cc56b0c3a0862415c6631056224201ec7fb0eaa1fe41de803d189d20ae01e882a92c7258c0dd8c4916e91656333859484a718ec12942ff8bee0bfa471c6c10abd05762bb815c864b01b4471412b864a04aa2f7c6a10bdd0d36332834c84a71a9c129411f8cde047a131c2c104c5075606c81d4857f01cc15f46a58cce32e210ec6a5188102f633880bc809f1a143fc875f11e2295c538403d807a1d7c173804f0d42087252bca571526149c531499183120dc41a4496392c6071c4c84949838e2522452c685114a1fea56ac51315a92d86261866096bf1d446b346e1870e1b841c1474b9332144c60746e183761d2a292c5250a1e144c4cb408d811a063a2bdc4ef1ab513f633184fd18721b8431e866d0cde15ec58e471182ca422a2b6d03701ee31b225bc4f30686054a234c4f3168a11a210ec10904390c3e28c8998843b1d7c08e8711061e0734153821d0e5610dc2b684b709112d2e35a86b705192d1697b9297097e131a57ec747073125f64be851915f91bd628c8513140505862748b1c819b03340b086f51fd52d0e5a9851516852ce659c85170a322c4a449c893140a145c4914b39929e14544aa4b378d422cb2599cba50a2a2e32588c3430349262e28c8513162125f64c5851112f92bf62898bc68ebb20ac59445878b0e1d72577c6a50d42298a022c041008a063a55dc3c315752bae360912295a303140eb4ac98d4228da55fc0b10fb90e3e05880c509590e261c4838e957715bc1e889b495570f34253445f8fb6117a161c2c300112a7e05984d094ff06ec4b2475d898219820d4c1a90eb9299e28e8c1a82370abc08d4a5594ce2d5251dc3bf101505560aa80208587029c16149fb8a2a2bb24fac995005d26d63a7880c885f0adc217489f8cb604442634291851a227c1484995808e131a4bac4f1173525c60d880c692d718044b445c9844a17223ccc6010f3123961b780c691bb239446e896e92cf0b0401d4961868643724adc35b0122062a484cbb710c72ebc56985ff054a280242ec85d10c523fe36080d682a730dc0a9890291e72cec1b08b0c84b707a412d450d8cca30420bdc17b0a190ae60de84e305712396289851917112376288896a91a7256c28b8b38916722cc28c8517171523365af849316c122ce4b8851512d51f4605887d082bf057c4559005026e3e32456c1f703f22b32455c15f1c251f563ea839890e318c4734486b9f763e9c11b8dea90c7131c25e83d30086063a42fd16918d9152628e854890b7143c5c4485589d22e1a007c675001d21465d2850f173911fe1ad847e909749ac0c4471386e206222d0c65b0cbe1c4a04cc0df0131002e00585a08223002c08841538016054a406c00b1abd15c60058570857f002c15f480b80163bfa251c00b09451ea60058f088f4f002c63e42578016095a21ac00b0869031e00580c6805f002c017474f80164432335cfd71fb21a4c7e245fda20a157229fc60f185d136e0fd856305ce32e4466447f8c1e024414944478d422ed216cc7e70bf9069e405847e82bb08946d341578cfe22ac40640bf93ea049205ec56b10e102ee27481a6815b432c844859f21bd)) (q (ReplayFast.packedGroup 6 0x2ae4559911109d6123c3fd86df0c1a06fe30081be84330fdc270866f0d0220042f083f702ae08644a0899108dd08661fb82190cde1a04401862f19b635cc0de854c853f259c0db42198cde1a041fb8cdb002600d41ab8ad70ff61b7c306896f148e06fe1f582c1036f0a5403d844a82af004c0ab821904be0fdc01a837d0b2a13ac4528685053e200440189d31082247c41e86d90c5e180479c83ab055a18e40db81bf08e634e22cac893088e27fc3008934853f19bc34088010db2055c10c829f058242d42ca87f313fd1656337868110021b643f2429f8cde055c17383f700260864306803506ae0a5403d90b5053e22a4491429f8cde1a043fd86df11262b54452844a84330fdc49389d7140a19bc34087fb0b2a28920abc3f71126004c12f803506fa33c44e28837107226f448e89b9137e1a1433788030c5e3ce40db81bf0d0a200c317848f0c020fac14f815680270fdc10c89210582198c00984eb088e22cc3548b070dfe39d2354c4eb1166111c3998c3a80270fdc253888f0432248404c82c100261aa45298b1312aa2c2c0fb849101023b82354c66f0d021fec3aa8d3d154224ea009ca4f12de2ae4523801284330fdc3d789ed111e274425386a9043127b64e8888f07ee180c4f64a418cde317c69e49d187ee27424f6c68522be2902490c88f07ee27b43d789210432291449dc93b09d6111c4598c3b149924ee49d8a53150e146461d86a3152d291633e82c903ee0d0c82a4219894e1a143fd87551482291456a84951b3208646b34a459276294c53d8a870a3232542488d989243129c3318cdb13a2293c5238921059228fc2758a44948f12446b98aca93db0fdc253888f09ba1a143fd875513da1ebc52086a9948e137434287fb0eaa290456a849515461aa410ccb390cde0862551c4dd0cfa359c1a18d64948f0fdc5514a4183ee34f459c870093db13744e8ca4719b635ba4c6c4911af525be3008ad6926b359c61d89d709d62742447c3f713da224c33e8343126a223c2238c3b13a124d64f684a71126359c56a88a51ac91cfe39f8ef48f834194731823721590fde1e4867d068600d436083f706ae069462d43f787ee1ebc3f8896f14810fde01a87c106ae183464d8a8b001245cc3ee81b307ee0a523e0c7c1126a1a143fe8663131a359c2a083e3112207dc56047c1926a1f041a08d66958f17dc3008b8f09d62f4a4c6c6a30c76190c3508c61131929065208c3b158e13945834ac798762c3a4b7c7f112de30ec58684e5158d25be28c851112dd2b1e61d8b22949f2b5c2758ac694831b6c27288dc92df25bc2728980929f2f244a78500926b18043018a41126a047c5274a77975612445eb47338c02180c3998a7689c32b7c27584e095bf2b7c2728aca95ab111c4598d66818f06ac0634ac1941e25a450f4abf8e122afc12e4415920610548454a6b925a144c50f4a5f8c06180452f45a38312063c02085a291b729ac46d4aa5954a19822edc07700e602ac05b85da954b07b43a74a9b871e1efa127d209049d0f761ee855e9527046471e82311ca529ae1678a6a94e70ad47d84a7189b2035a536c601179d295e52b8d9494d70b24539470f8c021c3a531c5650ad628aa136c9a704d9086610c8d190a2a24d2530d0091f5a04cc71b4a578a1e145450149a5859626924fcc4e917e527b63018601135125fe0c7897f031112262b28488934f39bc2684991892a12444bd498b99a633aa199c3330abd037681c90312022406c06e8e2092f3071c4bc47498c7a1d224bfc0430b4525e60dd893a8e6713ac54343558cca0d520b7c73302de376a4afce71205a04e47b5437586ea0fd22d1c18f012e02bc8b4457d8ac6168c40b857c927324e460d45078a0e0a32431d10110c5257630085ff17b5254e35e8698929f144c28b8bc48e9319943a44949a592303a4a3c6151845250e733902902663f3249ccc130a3a3002499c4e909de2eea484ca61051523662ef819a9027094440946ff8dfe2c1a46bc36701a223fc0a792550d8903460c9819501a249ac1b148c98abe156c41fc0e308f212aa066c0cd107d22de67f82331a0d20762818e828e671ccc09c881c914b12542488a04911f13c42768a2690c72e442498ba882df22dc6fc40cd82de08cc06646ff89262c2a0d3c1a71ab21bfa415c59f1d1d088e81f82231d19201621688a307351fae3f58d151c6a08d482d47eba10224cc82647e188f2156a3e9c7eb0002000a3e5c0e30fa51e8e4478e928e8343fc85285eb21e91cfe00090288dff13b42738bf48dc7031491146e1844a0bd21bdc39f07320dec15887ca8dbb389446c8e208d4b1a945e6851312fd1b6e5dc851312f11a962888519131d187628a8ce48b4b13a45fe454b89d22daa1a0c3410a322b522a0c5410a32144449c4541926a144c54245278a4e1464288895e8a4f2cf4289895c89fb19b468e85130a2225e2234c5130a2225ea21ec60116290f8e4c5894f0a22254a1a6c6810ff61ff43e3834c870701dc0398c0686c3145461c43458bf61f821a0c9430a22251a0e2c4b50d4905862fb8500809f1a8462c4035806a013c0b084e91641058601a804f0cde137433e8b450d021fec3aa84dd06822bd4627810702b1013e01a804f09d213c40b083c91611058601a804f09d213c43508161161217e41e28b0f09fa144458c404f806a) (q (ReplayFast.packedGroup 6 0x3612055c4f110d9027e4e688190b0101de0028a8915e228c455481f700ee306466f80aa80ef00145448aa915e228c403b84f311c6122c164803b0c7218fc04f87e680ef2f745548a8900ee2eba055c4ef0e01027e3aa8d5080ef13c44c6403f859209ba009c1fd1361001633e8013007e02ec00285db07a20f0c3d4867b0ade0d1c0d286e1157500161e481d30176004c33e803f068e0b6c094807700e602ac05a80b70172027c29988f7098a21e43198c7706f204bc00241eb859e269205dc3c90cc6346c34087fb10021ff43eb85e10bce1b640e98273091a02ec0f5427398062ed4614840317c102ee05d896b182509663f0855e83d72f0c5ef80bd1725074e2748974813303143b1408f82322a4c718403f8792023c26e803f1ab2238c41f8902807f023c04c803f1ab218341ac828d06ca0c4201fc08f002619f46ac803f06350266009867d013218341ab828d052a0cdc2b784868133023c6ac808f002622e4094808f09ba395c14f821901021fc436083dd0cfa198c07485dd1dde3c04318871e811f02641ac808f002619f40e9837b07a20f0c0f5807304e60964014836e84b30eac017829d04b217720f5c60d05aa0a4c18585dd03d50dee33e809903a6023c1bd80df15fd0dee9988b4f18da45a4014801700560dbe27d880a83a7023c0e9860d19362a2c12dc009071a06920e9c08f04a21f2c845816503a506fe57a81bf1399026604780130132096c16b87dd061718341ab829300ee19ec1e883c30f524b5454580a70615096e00980990ade023c7e8825904b62d3c0d28aba84b70e345a7825103c62aea0e9d32f0a650266047867d013218341ab82d705aa17743ee901f04ba0a4a04cc67d0132129c3d78ad50bba10f204cc1d3011e026433e85dd0e7d074e360808f0cfa0e341c98b4f04a21f2c2ee81e30abe0e2c33e85dd00260f441e184c5098216143d48661064205ba047c01303a615bc1bd835904b618341468365052a315c04783c325aa1ea45458311094e19ec2c9838906de0bd21c4c14f06d606cc1b38373072e01c4068846103850dbe33d838916c20ca4935820a8623326c47f83bd1f4213147cd820a84b70dec00981d3007e04a43d7846e825315bc5458fe5157604a412c403f86b219ec2b78059186e23fc188836f062e084412d86b1154a223417e803e86f7004c0e9856f06f618341ab828d052a121e3ee83c325aa19ec05987db227a1732237c78516bd112e35c839e86f71fc43d78d670682149c2a084fd108a07dc535425b8d821aec5458fe484b30bb424341298cf6068c12c812904b603142d041d38cfa0dec1ac81d30c1a0a3414a808f00ee0f0c30683590bba407c1c5880b0d8213ea0e9c37b0cfa004c18d84a70bba03a41e184fb07e643f40e9830886370d643608059186e23fc188831b062e08442ee838b0d620f442c28aa486f719f41bd83378c1a0d5c19b828c887b13ec1fbd16d03a50dee3d7837a8717164432a86ba86f7346c3f886a518710d865458008866f177480f8abe861b15b442f430b87160e54198429f89e213a44b6421989e221520dbc6c106b20dea0cac60d1622326a009c0130cc6321458b86810ffa25ac592404f8a2a2022009c04f002619bc33186810ff6295c85a8ac90a01040e2fb82188027004c08184dd006a230c0a94103802619bc33f87f90ebe040c30680351516326c1b2865500120a741af92551afe06dc1de82e7061606940d9836b06ce0c341c6833700e211b40ca814f0b26070a081c66f009e1ebc33f87fd0cc62b02027c43d009e0f24563866f0fe20fda027c43d002600d41ac804f0cde19fc3fd86df06c218343f88103053e11bc1fbcd2b1871040e009804f087a0d841e4844b0c1a00d41ac867d051a4b5408143618cde19fc3fe8a410cc61ebc57783f706c22a142878c3888df17dc5f0429f8c02124c28a829e88970b045eb860114ee0faa21ec013006a0d6402782e70cde19f436083430732054c1af84dd034a19fc52086270ff21d7c668830c87ef2a5c4b48a86877b2bac48188e308f212ac208819a875718342b98571011e1c2210cc601167d013e56e866f002600d402781b715ea0d641e486810ff61b7c30685f7148e27ec14f404f8cde086456e89fb009d0866009803515ea19f425b834302a613740dfc5f715ba292c4c68ad2836f183457a8aeb15162ba40d9842315b9013e0278af482af17dc21e40138792004a081c343198d004e1fb81032206040c1fb86630cde1a043fd8013158e055c2758447116614020abc66f0d021fec331894f12f5004e00983f70c02187433786810ff61b7c306803506ae0a7c24884471871040e009860d006a0d5c1e88507056a0fdc25381570d0a20042f08103036e2c4c58383bd0bee2c520dbc1030d0a20042f080130c1a00d41ab83d10a0e0ad41fb84a70432055c0db81bf07560ef624a840507d608dc11a904a837f06fc2fb8b8e837f1a143fd8755077a20042f0860d094e12542028007046e08cc843839520fd06de337810307ee2f4c671848c82071a143fd86df0026183401a835707ee040c59c81bf0c022b5434288010db21fec36f848f1a6a06da0dfcb0b092206fa081c60104320fdc08183ab888e22cc64a410384321a143fd8601100217843aa81570cde0ef424881030075086601a801306ae0fdc66d8219156a) (ReplayFast.packedGroup 6 0x172c10b83b505960b3c1c384130ff61f1c64b836e88271a0433689aa876b104c1c385cb03f223c41da44138b960b6c2f085d705b60d1c20990b08baf0b6c2ef85d68bc30d1c27490ac83f327040fc8a42870f0b6c2018387068e40621c3c38708060b6c1a3813f1ca1175e1a390b0870f100c16d834721620e1c85645cb85b6082446d805b0b430d1c82a459ba1863a4c11b907886a71ae435a87d506a5165e8068e3b027e422409c84c51e9d09a61348c4d0e8906360c6824114b50b1e0fb82c70fce1fa43f787550dce1b4417c823f02724aca2cac7770fce368a2c2c6770d2915ee2fb85ee8ae712543ff446d91f645a201fc6031a7a07dc3ac8277007d10a62fb8601171d095684a90bb046a3a1208cc1190fd5074623c8970814f0bec08e80a70d2603cc05192971cee40c409c8f7081e70fe48b640a787f245b4051929720663dd409c8e7a81473f543498fd280bb00643db405b80ba028c02d8d2d1491028e517805b154d006e00d802b005a028c92a85728147006c015802d01461e9c05340a38af60dcc07982a900a200b40a78585001206cc7d0846d014609541b3921f03a217ac8b580d104be10a22c2c01b005600b43d3457b803600ac01688a30ae71e9c004456d8cc615b22b8c6771aad15b62848cd5187115a64718903220a2cd22b3c8c911fd15662b785cf0cee35242a880c5057a44f4467454d86120aaa2a2c10b037a41aa11cc2c9042a08e469e42d9876e0b62166c2c903ee09a41668f7689af132c26b8fe08807100c2a245498cca199c566454593ee0b2453740d5897a194432d83c90b9e352425f865f0cae1a5435a80d50ec9150e6c384310aad1506569842b167508161028203005d141e19e8679068d085e10b877d158607dc53740d78d7e035a03bc96500ee06f45bb44ff8b9e0a7227ec4c7097e25fa22ec07300f21172275ce5f1cca140c70144e192922ff2107c135026e3892020c0410dee083c144912a89b706bc05f44698b5e255a118c1ef000b0f34002411988d2046426d82311526133c6f244db9c62133c6f14119823208dc11a8d1e80633d0441084b70c9600c225bc8211b92370a234c469099e3e944188de8810f021c3f5448d9b12131a01ec03d13560b2c4f8403d859e00f2243c0c5232911c615a84d9051511be4eb811d142111a6549905688c33cfc70f812f1f2d114633c895280a701340298e5c88971e0486541b9892206e205dc3cd017509b6279826c85eb194417a443d8bae066a201c2cf059626ba1f5d26b04890ef61ef80811df50eae27b915c87271a8c2a443798cf20de21c5c6a30a3a04a21c4c603169a36021bdc667138d0c46188836a86f31af463c436f9c362bd2176c65f05da0bbc4ca84c71476044a0aac67902aa0cba1b4c72510950d96271812886a71ad4225434d834e13ec87b42f58cb6197c17a433f87820f3c40541438ac6043205ec1430b3602f2198c54320e1085e2bc8216861f08943e442c59f424b5419841b7817244f2055c7550ece0b12006c0ab0cfa15e400681b70c1e0c3c1e28292861f003405581b7061e1fec3e38cd7020e325c3aa8af50b9607ec94389e68637115422b867315d50a4e46c8aea836f19f414980ab068606da188cd17029d0a4e18787fb0f8e325c1498af4861f1a142bd8680853f193435d400d801a07bc14f830f062217fc386911a86231814642911a861f18f4323921c853f00340f785ff0f8a0a7a185c02d11610b16943847106a5045e9758117031109ce0d585fc815702ac01a415b893e13cc2af40ab815617e418588ed0cde34742898958815702ac139860f133a34ec5ad815b183a1a0428b82c482b7326c0ad814b182909ce1398af4852723c4557427384e63304228427391e22962055c2930bfe02ac55a866f04e607bc14fd11b0aca2bd2055c27303de18142ba860504e607bc18d80aa84e70a7c002827317b90a7e1398005061e0014139860113322bc4085829e84e70c442ff827315b90cde085887e86230c4428c899d194223b218dc51912990c46302830b8cc60d3431e863b1821094e2ff8252858b15143fd42ad81023af214fc7e30c76190c68242538c022b620cfc4c7132a2eb20ccc50f08d105ee35785290abe127c6be8009093a1b22094c6010e610436332836882130d6c42e409f8a2605ea03bc37d14fd019e33384da802317fc3c3400d825201dc12f8005033e094c0068a0f0f1a2f82006c33f06fa00344348865145228dc27784930d0a0fac40088030db218bc15684ff0ab2186430b819900cd00360fd800d0aca33cc88d87cd0cda18b468e86f317ed00360fd8cbb0a723074486891109261c8c04f8685001a0fac084810d100218f42b38569058a1b643de8011055a165c30f425397ba1c1460c8cdf067e34ca0cfc253033e28dc50a866d11d9067e094819f04a50a4e2ff82a5141e24b451b85190669094e0948077000a19f41498b5517fa1a0c3fd87550ece094a149c00517ba0cfc382897d125e30e2139c2a5141d094e3608357250e041c81b8189028a0d4c1af88ff050a449c32b874d11b104a60028af1016f2bd442988ec813f34dc4fc4077800a01dc04f8a8911e20a944db409f800a01dc54489cd15ba206404f8aed0a2a02ae12987491871027e52589cd000a01dc544809f0ba21f1c40087e701562b4c27988e30916))))) (q (q (q (ReplayFast.packedGroup 6 0x375c1a58ddb09da1a2458d82151b8e434c018417395ce2e6c03281b3037245740b98951042a0b9c17b81fb03ee260c102893682e72e6c032915d02e6084c36b8a50842706e48ae8b21047a0be43ac85d119e6084a11ec1b922ba07ec109cb1d040b0f34199871882e745742778b9b00ca06cc10a82e718a205cc17b875903ee1ce411e82c10d7e0e6c1ab8a9483672e6c57181b9130a45741028065021606cc2638dd71b1212da0d9cae30372457458f8bbf0cda2fe403286bf0322011c089821306ae316c30c84190365084e5df8ae3130a0b4c54887df03ee02046d842058372457458f8ae3130a31443ac85d102160814571898502160f345fc870303f634a41b5853f15210816571834b079a14fc5fc8213152106e610281b90942174c60044a183721afc34a8677180108160dc86bf22ba2e6c10286950cee2b8c58f856905ce01943528a90840b2e6c8ae84a109d2159c307860b041201942c584ed1c6a07e610281f915c108160fd82048b172bb458d8bf30aa62fba2b3c359102a0e7429483a1079a241427084ed0bfe07ec1bf8b5289d3128418dc31b11c5128635f84a11206096446486c901ad12860dc84a10b9e129c5cd835922ba1784032856715da2fbc5dd84911d0a37cc09884e91635159e27684951d0912862538b9b177e2fc403284910db506e62c984a1173606e42b485670bb115a635f86950c9a1c741fb8569094d159e0dc86bf0c1a169489141b98942164c1ac86bf22ba159c32886571b121a542ec83050372252c46486cf0b16021a0dcc5670cae0d6435f84a10b26194434a85d9060a2e6c8ae8ae700ca129c3708a8d03721b6a370c1f70dc2085467d8d3c8dc3199c5878b1b05921a9428a86431d69159e26384a1173645742778ae700ca164c08386d714a20b9c10a817305ee07ec54783cd0d7e159c5cd8a8309222a3425386db89da3a1236bc1f705f21d6439c89e28d9f166453844a189422b9c8ae8a9504722c8a322c2990b32035a250c6450baa2b9c8ae84a08c8b2b9c8ae86450c1a12865918bfd1806158c29788170941191635f86950c9a448a2d2c35922ba0e742f0929c8a970d648ae818906e200c2079c11d07be139c0798fd3252e3dc228cc455094d13be272814689d30b9c08a44e5a2ba2d1225ed2c10515110e67a8af486f719941bd420583ee2a3a0e9c1d30b4a110c1028334888713a460141d38792074a102c443040a14442748bc288870f140e94205840a347447684e917d50816277851909ca08142748be6840b347434088010db21fec36b83c9000a081410cc58d0335081645c821909ba00140f78205132a0f0c2c7858d10162bac80f84431cad081645c821909ba00140f784bd097e081472b84431206238c57586d300820912221c6ab0a9627cc221910889cb0f141e68baf09ca2f9a28cc4e90a32144c5f645198a32251429c89248a33191428c8981130614441e686da8a3314642898bb9079a2f9a322c4e50c8a23741e4897c8c8b0f343a545758d5615d2277cd5909de13a45f28511078a24ca316c51d131d01ee0c7807b191118ae11b90608c3b26a416589ee870b0b241c246079a8226b21c3c3871f1d180e713886f1f3d0e164bc8385126117ee33b91628aa319943b642eb8ac60bac0fd8c548903183c617865503360dac2ec830b0bda17ec0048f87229603142408551191517ee92a86e322e21bea2f6c33b034917260bb8764877314541dc446b8f8e07ec2354543879a176207dc0470322044c681858301f50cce27a86bd0cae11ec2a18333058515de5078511143d156633c914c8a17173c8a640a79376272419d83df014e26e2238c4a908e1092e288824a89ff13b479d44bb81fe187225cc5770b9111ce2b784fe84df235c02c424b8bf62f62124c6030fe9040627a86bd0ab6157c3ca91051cee40c4080906c82a7240c8ae90e700624a6c1ac894b02a61a24471915d0d820c6c00e85890c5905e6085851702f105f600d903482ef0f0c2ac404f8926013a0bac359102905ce2cc8e151c7e04ec09a8dc725d6379203fc5ff14d901f621185fb029641ac3b49287032e1d643a9875b0bd2454c912862b2226142c3f6817d0c8a12e425d8249049601fc03e85ed08e61b3a0b8c1730c0e07f4165826f0cce05d417c817102ee363a0bac6cb0eaa14243bb81750edd05ce0fe86070cce1d14363827722a21dec17c82f30ede190c0b98508863305bc18c895e8d53121c3cd46a5859207dc3fb8d50822b17fc0fd81148c83079c32087888d073d843498f7c8cff07ec167823f08721cd2336c60503f6349c175464b8eaa0baa319caf50c66325c578463395ea1f1c3f38cd90c6d0a3e4718aeb051e23fa317c6f11af118b64c98d0289fb0d6427e45858b9e161230fc74707350096012801518ae081a30ec31525ed18665ff8be908462efa30bcee31dca08cc6de45fda16641a411b8e688bf300e44dc89a303fa27622f7c82914622aa40fb8af08bcf0f044fa432b865600822f0d2970e25148e1af85228baf3d2c7a982331bb106361ad8091031a11fa2e5c14d1655168673482352165104e8478e68876b17fc0fd83b90c86344a1c3c8671c290dbe205916c842f0b6c10485cb070e085c1b788f10b420b2c16489ba86df172c1c385ff042e0dbc10482db068e4154167857514790dbe2ba89a0842f) (ReplayFast.packedGroup 6 0x3c2738a01084a020c1e4837b00660274173892d0216313c3ac87530ba2004c5158a1b14661a8c25a84888027006400784e714020f2435f8425012a28645168a630025025600c85630026325c50e40138d460712007c03300321afc8ae801306ae018c08392970322026c04a84b30cae316c20c80a30156277c28d800e814726e42218d60812b018c00986bf06ae026c01981910032457494b80951372047422184190cd5025603180a307921afc04a801306ae026c37a915d020e1c3c5648cb113bd02ae04a837b00c6004c35f83570136041c00c915d015627544e989d70d4606f43cc40a380c6004c35f83570136041c04a801922ba028c05589d7137227544e9851d0cce1a8c09440ab81560ae451440ab823a270c57681bd1af2119c0a040a3873a1afc0098357013600cc38c819e81370e7488a4063a2ba0132009d15d0026013624680308027025401984ef00321afc8ae837d020e4a5c02e81910df202ac05e8675023a3eac0098a01009a37d42c980630146268441989af05ce0ae4627844103ea026a051c6bf06fa45742778019012a4a5c019805d03221be405580bd023a3eac0838013140201346fa80630b2619d47cc81bd0146113c4e3885705ce313c0f8809b81361cda051c0951f3206f4500806322ba0df40fe81f310722bb404d8fb1056a10b47dc81cf1f81026e2778a01012a006435f8f9904b206d489e80a307b61c5c0e182a71f820e347e7401380ba1be494b811d1f56064405584250136004c4e4409ba52e047402e842504563ec437c8fab032202ac083809b019e268415c801d0881033e02e86f9023a3eac06782b9088207f46348a0707ba0ab2067c191084a017437c8fab019e028c2cf8fe303b234c43ce8ebd04ce3f02067c797081e3f7c2ab8904817b45744dc810700661afc00c8095252e01740c880ab0bf20be43ac85d113b233cc4ee40ab820e16141e483cd14020fcc15f80ab13a6268c1de89da815704740798a091d79025649680338a96041c04a915d00320d642f0803309ce280435f842509c60d8c89185f5015627244ed8a2305ce31a42bb80cf0f5502ae04e86bf012a457400c83590bc20d8c891803309ce280421280830792138c0558aed019e02f425a8a16817b28842fa80bc819f32d409f8c4a817b0b9c0a140ab86b202548ae85e10066054c053cdf9027e3e7204ac0190066138c8ae8137026a11bc0a98e248067006435f915d012a00cc2c283c914020e74891862709fa041c053811d13b627741ef80bd0202275a053c58901373f8494b8f80810719c433a89da806745745a2809d012a00cc4df82e7140e006433a80cf19961c3c5058565021a12d4501404d81e6029c009c013145500ce8ae8b45013a033c1ac816709de00648ae837d1f3200cc1af838d1f820364026809b1f56020c6fa814b04fa3ee411081cf090602ac3b0409b86fa457427780cf071a3f0412f816722e23ec46fa814b05360a2404d40839d7a3f040f7872d14e60a2a026c0cf041217bc7d54033819e035c01993310106025412880e304123eac018814b009a26da041c2091f56238c7ed8493089d013621a8c8d1f7205fc1328ebc8067033c66680d702623eac019825f1f323f3c0cb8ccb06f6059c1be8df5009a034c0a5828504ea3af47dc806b01060a8c39d86e50dd61b54290841d0e4e07220a5c0cf199a05d2098c6bf0502448a019cdf5006e00cc7d5827f1d79033e00c811d013b45744ef409b819e3af204ac6bf01260e7438e820906b220548ae80190bc2027404a809b023a3eac7dc8131134226bc4d98c4f0eb2174464b413184ca116c75e409b841227744e789a30bf2091c829409584223f4406b409386b21afc1ce83048033285400c86bf0cee1a542e98b9b00ca2b9c04a809300321afc33b86950b9e457404d820903f638d46e2848d0262378a04dcae7012a07ec00c86bf0cee1a542e785d3090245740dc8ae7012a026c2b28553040a079a04dcb210cda2f0204ac09315ce006435f86770d2a174c5cd85cf037245744c18b1d00ca042c62882e70eb21a942f18a8f0d7e19dc34a85cf0ba62e6c1a58bfb0a7e2ef4248824b17cd024e57380190d7e19dc34a85d31736173c0dc915d0322340c032809313062c7417386a5151e14fc5f386e902962d1a049d15d00321afc33b86950b9e2b9c2e98b9b03720194381929703f622aa00cd15d037202540d9915d00322c7c571809517f2154c5ff401982e6041c04a809322ba2b9c00c8b0f163a18140fd8420803308548ae81b902e60174115801901360e1c109c2131c7e04d46f24213910a22da0b9c1b900324574018809b86e24a5c97b8029045603344c44095879205ca049c3c502e500660b981b90d7e4574109809b045e08ac254822d09b20064058809504e2024a109c5d50d2a0cb432783c719060a742038a9f1949026e0dc915d013606ce38184d30425026e0b983c503721afc8ae823d25ee06cc00b8357013508f60dc8043092e021a0d9d2f70c3e005c24b405180a229f20b9cb9b036606e48ae806502e6081410a810722ba04ec115802904274bdc018413b9c7e04ec70a4205956e042c4a84173973601940d981b909de45740b9820500ba08ac109821512a22c6c27681bd1c41084e02e8b9b1c8638fc1b986891a1a13b407d8e2915da0f3421f420580ca)) (q (ReplayFast.packedGroup 6 0x1884935807100de32f469f870b0192351200bc6bd00e201ac03780170c4249b463f8d3f231e03242ae40178096024c05180170792184200bc0a3012613e435e894b21ca156c00b81810356461401840178d7a13e42ad8da5014e0614403801725e200c2053c90b00da01ac0378ec3064a068c0918ec11d9e167c764840f1d99028e6348093910e13d40518877129617d40498895014e1b1c3f786bd059603362aa855e814f01ac0378248814721dc04980a3113a139c44b40a38d7a024c44a80a30cee161434a81eb05b6210c10481f71225028e44b889d00da01ac485837507be3bec0c18ff8812701b4035806f0c4621cc3b581f704ee0924423404b80962464031c4f50005015e54c846c8097240448c804b00ae143c135807100c6441c473406380da1ecc35686cd02f2188c44e80710c5e222c35f88250bda448a02bc00309ba01c427b88810ae621f2025c883000613dc45d88a10c461dac2f185e900960f3447785f111d5012e038806b118e123c0254015802a1e4a027c36d11c9013628f804e80830eb4681403993161182019c0490419009e0178c350225006e576861b037a24fa00cc223041e029a009c5090f561b2c17482f913d207dc532400fa5a20e7a001c04d22ba00641ac85e10d7e00cc00185850b120dbc04d91228007457400186bf009a003c2fd86ce801f457400186bf003601341ac82df1009000e026801300361afc2c285fb004e227c27780330d12000c8ae801906b21784020800f0072448c29480628073323c16f82f10d62057c5b081090071004e0198003009a457400c83590bc2010400786bf06de026c08c9123058217d42c4815f01d218cc0fd8c1909c6004c45b8e771c7e20ac59340398072113c27180128067006c02086bf0d2a19dc0198057094e0fda019d15d001e013400186bf0d2a19dc6a984c7021e26541df80330c8a013435f8d53132a0d6434a829f0c9e194c00180410036457406980e3186a12b4128880b04ea07b2019c04d0d7e0d6434a829f0cee193c329864d0006003c277915d09a2105c06280b3227600cc0f68ca70531015e8ae800f0036010402680030d7e1a5433b805706b2178416f8baf0456057c40f81fb04262b3c10a8ab280af0f2425380e907ee0c240514003809a0d6435f80030b1e163414f8694800713bc5c1830b041201348ae801906b2178400d86bf009208341e981e100061a24205809b00160a1c0c740038d7e0c2c00d804907a617ec10681db03ba072c026820904be07bc8ae801906b217840b38041001e1a546a9864d0cd20a7c263828718ba0a0400180570e2a269a02bc0e9020e106402b8741214a3a440ff83b280af24e426b890509c204542be82e702990136026915d00ae16340d94057809a1afc34a8d530c9a131c02e87030df2163c617404d8082006c277809319c6003c00c86bf22ba033c06980d7009a0f241e58497019a018c06c8107072a17d43f8815f01e62bb448284e300ad03ce33381fb0eae2bea06cd15d0d7e006c06780d3001e01341e584970032024c06b8041006203361b89297019a0364316899681b3015c2eb84e3027a438c09d404da2ba01348ae801b09de033c1c6817d01ae1afc0698041001e064468183950b12146407483f70a99035e8ae86bf09de006c067838d0cee17ec34a8b4502fa0362069c4d9085a16142fd82de819f13bc049801b00321afc27280cf00c6034c34480d70bf6036607d803081af457400c80632142130c01840d38d7e457434a8d530cee08ac02e84c6806700cc33b85b70d29033e007915d168a021a05ec53d066102ae22781bd01d9024e29480418d7e156c35f855f0082096400d81650955010635f855b0abe0f24049820902f630bc1408da522ba12a400d8041001e007c3e940938d7e007404986bf0abe129400c855b02f64574277809d1b4a006c00786950ca2131c1e580bd023202ac1c6828f060d02f6367805d045502ae40f80010c2d028e15584d90b35024e35f8a790abd00ce11680c503c9006e00d8093260e1afc1e6915d00320274019800f078a057c01c88c5115a28fa049c3cd22ba024c873801b041217bc0af4093803600640198aed09c6028c049820922ba0d642f0800f02be00e408e89051fbd028e00c803315da006c007915d01464a5c02e86f9079a138c0af80ed007206f438d40a3803200cc57684e30036003c8ae803125ee20b401487df01822414113805680370064019801b15da138c29f89050a52368200dc60f06ae006435f915d1296027400d403380321afc8ae8033013a028c29f801b817a127c04d806300361e3a051c6bf0066056c01986bf04b200cc35f855b019e02ac00c915d0d7e13bc019809d0136028c983800f08aa0e5408c85330182089c02e8030819f00cc05ec6bf0abd02ae01986bf0abe00cc24d878081470c6c019409da1ce156a04dc39d06c6133c1c04095856a1364146406387420e74266836280670f3401980630032457494b83c5001e1c0c94d853f02be07dc01c88c51501020e05892f280671afc1ac8033098e063c22d9124806700cc173915d00320d642f083cd078a003c4628107001e04545d74033820e1afc1ac83cd078a003c00c915d0066026c1048c09007238d417c87590ba201942c08bae8067139c2718b0a8027047445b8df4801f27348ae80190d7e) (q (ReplayFast.packedGroup 6 0x56e0498667088e14041e68b3282a7024c2fb8bb082132eac3338447140204241e682cf02a62b6c3bb85010a2a216a084c10914022eac2238baf024717fc16784390f121ddc3f382ff0c71042601f814103de1d9408440d58b0e035204dcad3161a0b9c5d584470246026c63d850f01a5026e5698123013604260848bae81372c341738bab013600fc0a084470eca07bc63d8515079a2e4a091c5f7176902766628a0081372ecc049cbb50ad6027404d8593007e111c569866714020c242fb80930af614243f382410d9618dc16082cf16ca0d5c14681ef0a8102765698a010136164c5408667088e0c241c4409b8136050400180d30282143c0ad409b8b2600fc0a0812301a61444289850f172625dc5d584f501220d6c1e686bd0b6a252c5cd8c99013a026a091cb6515a628045408bb5058e18d201fc03f15a502064b580d2807f1ae4358803f175e1ad462d8160807f0204540803f16ca05042238123076e2eac3f3847d221102063078447172628043c4804d8a22034a01fcbb502ca182c35c86b50d62316c500804d02822b4c5868a81172600fc11c81f701022ecc4bb85cf0bc205dc5304165940201345d78ad30aa62c32026ca0102c218342a48baf0d720504307833b0d6a17d4223816502ce2e3c0268ba682cf2cec3978ad282cb018c0a0416194022ed45698b3b059a2a020adc4f5175505366b98aec82832edc3318447029a05045db814d02b6054c5d7415b888e012c2a887fa829b2b4c5db815b029a2eba0adcbb700961fec3aa82310a81054e1e68428829b14e450040d78d82035c313414b85b64152033c0670d4e0baa064cc77019209847754143868222441f14141a542012a09dc67d12c104c626282d082532c0c6a64127849e0e9a091c3b70b2a367a08ac6a30f3d040e34786911d19033e98b80be804b033c002802502060f3402587fb0eaa07bc2158a5f0229040e067804b0ff61d5400281ef0856009408183cd0f0a229c44d882703a60d12081c005040600940f780cf15761a7c1e6804b0ff61d542158527020615b2012c3c902460d6c1e680050406033c02587fb0eaa07bc21588010db2040c01282191575009644c889b004a124469a4123879a074c067804b0ff61d5400281ef085619f4091837d11f20be431f81eb05b60d1c773893c8247012c3fd8755019e00140f7842b14be1ff409184490fbe168a091c66306b22cbc4b48b30822b149c08a40cf8792012c3fd83cd15ea1e8456980cf15ba108c2488e230dbe111208ec04b0ff6198c28086a3019d04562b6863b0c864872028c1150435005e00b805080fb005c03e4115802e10da086d2bf14ea0b3c4db410983f62802080c65503c632a400440f3879e1d3a071c099001103663c080c302490256254809481af0f341b040d3943e034c5d083c9181e2ba40678b2505ce07ec6888c14819f033c60b80d31742035c1d58b7281af2ba40678c1701a62e8406c8c1301ae303c2b184f7143e0ed42ff852f059e1f1c3f383c50c7234ac24590e481b3034c5d080d90792303a06cc0d31742033c60b8da51816071c5748a1f198a11ac3bb40cf95d2033c60780d781a60f245d040d381a6287c06b8c170d0a1fec3e380d9181e2ba40fd8cf31829036657480d7182e034c34287fb0eaa038c06b8005182d035e06c8a1f00ca035c079846515d22c9417381010c1a1a9454e410187f203cc06c80d708ca1722079cb7301ae03642e78a1f0cee0f348a68bcd181613fc0e387bb0f861d5436892b3153a11cc57480e383de10ac5a840d9943e019460780e3181e287c03283f900062ba40fd80d909ea302c24a80f3131e1494085864081e7000c27a8359034a39847178815094e183c10440d995d2287c001806501ae19dc349833b164a0b9c3528a9d06ae45345f68c0b057204744c785e11bf1035e50f806501ae303c50f8c1307f2176406c8c0f10f6038e5b9867f15d103665928ae9042a192c0fd823a81af036406b80030d26287c0328c1301d2305430a8e6881b32ba406c8491079a2f3206cc0d316e6287c167806501b21aac31c87e90dda101206ccb73143e0b3c33380d90fe2202206cc5f71829035e50f806518260fe45f6916d1181034e2738bec819f17fc09340c998ee098c1329054818f0d5c35f887b15fa250a053c479018d028e360907a813f1b04636807184e60c32037c091206d01ae083818c80af180c09a813f1bf5005e02b87fb00d6244400b806f0fb21ff4025406f802e01c403785f7120e17cc31e86470d021fec3aa888704620bca049c6a102c101b693592d504ba19640149199067101ae2ff87d70be2005c57a82a510c1015e00b804b83a61a1200bc017105e012c45a88f500da01c403588e7096a06ec04f40179232005c02b83cd1222203c483405792022354036807100d623d447385e50f62109a00bc04b00e201bc00b835b00ae252c049827d0146405c27a90a3027e3922051c6bd00ae1c746c386bd0ab6157427c83d481271af402b871d0146024c47040a389ea1af42ad806b00e2028c192835b00ae252c13c8edf04ea3bb412f853502ce029c77b80c903aa3b62064c07100d608dc6dc40a78da60adc17186791211028e02b86bd0e3a024e6c38d7d0401015e038806b00de18840498c7f00ae321a049c6211f3602440498fa104ba002406283ee8127) (ReplayFast.packedGroup 6 0x173418b831300122232021c6c1000215740318343097649ac19080d30366041c93586c10aba006403180a301a613042188661006a005c011c0650275005e748881d1c210006360810700c6028c00c837d0a6a153c00092f124d647ac8738029004600ac190831d0f1e010c09c804f002e39ea027c5df0bba040455d401782720c740838e891c220c6472180db08c605a40c980170ee5010e1b384db006a00e681d9033033e389201ac5830bbd000608380190f221b04051854f007205bc000803506ce04b41b1403580c61b041ec91228003018c083801902de1b040518035019a00041b38043025e38740c681730bbe15bc1e683d1029e013a021cde1033e3e52000c063020e00d400c816f0d82028c09c812d000237bc1b18dab031a01cc0218173037e15bc02741bf80c600642ef404f8786013a051c55f0ab616f40184019820e1b04279874d097e028c00e92f10031042e025810b013d06f677890ab04ce418a0ddcf7f1ebe18c47c241b9a1ae140c7fa41b58156258c00d8ced0afd06ce21886fc835700140fd804a82670f24555405780ae180c7f181331d1d035e0cf90d881a3034428e80d6807f0f5c01f41a387f600fa0cfc3fd007d06761ff803e80cb019401f4197892a00fa0cac401007d0646273803e831b0f7c01f418b89be00fa080c64d0201060e0c18598830b143c1c9418385760caa0bfc66700250296052809e82fb1cbc040417b9252271c510854513c905e61fb803e82ef13141a4417583be00ca002c005184d00d60028034802700140094173800a30aa02dc00500b505ae0028bca82cf00144314165800a25720b0c0050541056e00288da82af00143bc4153800a2ab20a7c00511a10516002891482870014513413b800a28e208ec0051709045e0028be281cb00145ae40d7800a3012068c005183d02ee0028b40816f00144f4409f800a267a04dc0051419024e00289ca810300146164059800a2ac2025c00515ed009604d8092801b0b3c5824005801a001401280bb0019001600683c90009003604f800d15e2027c4cc8bfd066e2d52006c04b013e309402c800f016e00345948d430ff61eb41e2809f01022f7205bc09f001e3064069850f184a17dc08e4059813e309402c8b54810304ec5fe404b8cfa085c040804b0ff61d9c3aa809f15e201145aa408180961ff404f866301022f7204fc09f00961fec3e38c9715ea07ec51b40a7820e1d32052c51301a5027e05b81d30fe215d43d2408b9706176a038c65705e901665788aa9059a28c2027c4c1101a0d0a00fc99b21e1003e0078719079a007c04f80d706ce0344027827f00b2053c13786c506da029a037c00300db1a4c0d2404f801e1c6430686c101ae0d6414f81a5071a045c137828d25360db403684c50311007e1e4800f80e2007c03788ff028601c404580a506b2016408b8c37028a03940a9804f01160164360835907da171c007834282a701c4360826c828b153c00c414380e201bc04588ff00b230dc84584a5093a013e0278342814f02948f7908a80df01c4045806f05aa029c3268655087a050c0a2908b082a10348f785c2828b361c12d414382f6240a053c2d505ae30dc1ac8c9b050a062c0a188e3014e240a0a1c4f300e1022e27c800280e3018c1ac80710286022c61b86c10686051447f8117009e09642ef814d898a05ba0a2c071050a0a4a0a1c059034a0a1464d407186b201bc3608071031504ee06984e102d5047e41a883b10920b6442c40918762340a035c01501f6128c2af404588564a1c0f7806a8077401c7f48503200100d6572810b130d00160488045000a00d43d781ef0fe2074c64281431a3100d633e8343006a02440228005001a06542c684a7007e399c86c84010075025e2da84771ab900ee00281ef029a1a143fd8755112200ec59b8b3902ae30e2022c005001a19f401a8045032a074c1a184fb0b1a4372022c091007e011427881be808b024401f8005006a07bc33e8097020e13f402284fa812f13c445e404586b2011481b8097100e1c42048c3cd00190016002800c807718fc33782f31579003601a803f09e200ec0a9800d16aa2aa441180910eba1fec1ac81070ece06240a2831f18490246594811f133100ee01d800d0cfa2e8c2ef84fb027501be36083570c1e01bc38e809112b6011c7cd820d08e900ee0ad8153001a00fc594866f0d021fec3aa803b17ba2954037403b801a2ca43378c250bee124401d82c1118601620adc153001a2ca44cc82e70cde042c6824153801a271c33e85df007e19f41a1819c828319e434b412388d60b3c648410983f6048a06ac4ed007d0336248803e813b08745a9409b8c2a3092049c947184100fe0498bb3013a00fc0a085c902822b4c04e8a0101362ebc58684f500062d94479878a813b027404d8379028102760498bb302820cec5008ad301361af404e8baf16ca07ec06a86930bfe0b3c21c87e7019903560a08559013502760a0809b0cf2142a04dcad301262ecc04d814101aa17b404e40d581aa027604e8b6481ab2eac0a08a01013a03545d7803f088e1afc89187890a2e234c397897281ab050404d8679007e11943b2856f115e01241e683c30f52129c466839701aa203204ec153175e024c0848447013a21442a8409d8eee2eac0e3809c82a704245d58a01059e054c0ad877715b5)))) (q (q (ReplayFast.packedGroup 6 0xa41e68d228053000c02d8b7b15da199c1e6802917ad016e3508c1c805300a451440598c02206a02ac19101aa2fda026c003158900ce0c690ec805318040194019848a116425340038002015400180190d261a2c19d84f7009a4bdc41680290182030c113878119c101360008003009a006202ac0010006006419d805506ae1afc27b86930336445462d8c8f25ee053202ac0552662000400184f700320154349916d0182016406184c50c5200e43d1813903750166000800309ee018c42740558002006419d8003105a0136349814c803300040018055009a016c64183cd01c213dc02c80190bb1016e02d800080ab000402a805b86ae000c0d28815003213dc1f280c680ab015400cc0010032320202ac0010006015402684f700c604cc2ec8209205202ac83340558002000c26084f7034a0164343801906de17642c183c307a2198402a87a900ea01e4069852b03110156000800309ee016400c85d90b1a0f3434381a5098a130403190a100b6331c02a8a05135a03340de405b8002000c27b81a500b21a1c00c85d90b061314998806a80b3000400184f7190245b401d4055800213740cb90d90d0605b4873849902720152026c00106b2000c026881500da00041ac804d03362052026c0010006013443d83590bc20532026c0010032000c27b83e48097396c82f8237214d00ee06b90ce806b00045448003007a100c3328001000600ec1c2800100060b241678d77006a29a201dc7b90c3a181c01ac493030900ce066881a803f1a8c286825300fe1c3c0fd801e80470f24253401f807602f400f90750a063fc2009c0010d7a13d400980230986028a011c001079a11ec02e8033000211ec02e84f500c6439435e80db01c2030412e84bc8027000427a800580021af4872910501b50006025800101ca001404f811d02ae0932002c005079a045c072804d000a004c1e480cd0c02012c333816106b623f4083807a802700141e4800102b60b6c09d8001068e019472840058096001407280110275003e0cb80348003034c0118013001e0294040804b0002051404f813b01ca1cbc03e81690009004e02c801300d202040258073079a016a039c0230d82000417c8753244a0394174807304d101a604580bb00d2026a009c023014a1a8c000804b0cce054c009408b8a2218243518023000205fc0254023811a008c0d5813a8047023401181650126026c0a185150115024e046800501262bb40be8b528127012c046802302ca024c0b5821c812702340118165000a05841dc80ba811b008c1e484a702ce034c06885290699008e1e683c50bbe13ec0d380231d19022e049821d016d021e060915880e7148c1a8406981020b34025405f922e0412028c4930087061406940358316141200cc0630ba600640218003075214fc40986bf0d2619dc2e78209073e0d640a4884f098a130422b806f0422467466380c900d2246a00cc0030d261afc262801906b200d200cc003098a01442e985cf00861a4c33b808706ae017c00c85a900e6102200cc20902ee49ac03480ed0031021e00184c1098a01442e985cf00861a4c35f8677073220540378353222a323c04387c90261021e0958348806b00d40c74073818601ae05f834880a3000c26280af0ba6173c02180030d260144035812502d901be16e815080d7018c64784d30a7e01ac83180ab20490146001869300a200ac0bb80b30ba61e04001869300c649ac25880d31ac605ea035c35901190146057812502ed010e03781a50ba6010c1f080e30f01010e349839d0caa174c33b838103460e5c21880092372498c2e640378876173c2e986770a7e00bc2d985ad0cc2054435b835b0ac200cc01b8693098e03d419e8339085e014414584570326021c02b884d0f7218c406e804300a706748174051867a0bec2e981070d260d6c35b825f0b9e19dc2c9828325820ac43df806b02be01443dc83870086087c39592170196042c76d405180ca010c00d81e712c5010e36e8e1f0346387201bc6770d6e1a642628037069100be1e083cf0a7e183c33b86bb07061a3c3468043098e014401780f5028d014601481e903be095c23f8c9e8087183c35d868d0d1e14fc1c180f3098612fc32f8677061e4bdc0ac403f8522076c5a540378d6e19dc34c84c10b9e1acc1e7803f006600da01fc0290b824bda01bc6b70cee1a64935835b07820d5c27a85cf01161acc2e9825f005e039c07f85b30b5a05442cb8037105a439c06192c1109e034c6b18cc700e61ee426a403789ea173c2e986770b260bec1628037007e006c3dc81fb008500fe70c902b204240540cf8127093217ac2269022806f014c4b18fff1c3240ac8108037039a01941548051007e284a0c9c4570abd0626039817b89d6067c8668ff30a06431a04bc097094d05ce5338c0081af035c7334169879a045a0a7c65d0ca617142428432825f39f42818e86825b065472e410b821636dc0ca8ef88217068c0ce8dba8203258c159817a81bf0f042f387a904ae08947f283112296040206dc55b04b214ca039c1b921a1013e0bb8146806b069401a404380ca38ba00cd0611c5e067c8314001820e018c0008019021500d61cf86bb01be0a141a9401986b20624935834880031b04000855d020e018c05180190686010c2608a7902de177c2ee8035079a19ec21887d123de) (ReplayFast.packedGroup 6 0x4dc094805900a6112a026cd6b009a436c25880870112028c86f8dfd0962021c37785b903a206bc08e822d0606172a026c05100b604dc026805f00b20f1408d405f8916017c04684d080bf00cc6b48c1b0a6e2bcc3c48c22809b04dc094804d00b1016e019805b1dae1f0486e8af9010a02c406284af00b1016e074803300be1f0486e84a9011a02dc03d86b500b5017e76b803280a303a404790cb015a437c86e8d6b0066014402d85f50d6a01ec0128651016e060c2e590c505d600da02dc03321be35ac02d807b0ca202dc0c184a9218a009483281fb006d0146046818d00a1016e35b8b0300b6017c580803e811f437c86e808f016e01ec35a86b701420fd40eb8091011a0c2c02f805a811f437c86e808f0122028609b84771bf902461fa81d7011a0c2c79b80a0811f08ac116802d15a102260438810810b014c1b7812d2195014e0d1819f1cc5014630a8c02809b011c731819f07ea432a023c19503460fd472e404180b2065472840378efe0132013c19503463972006c005094d001e28e80288003003c02c8007072e04ec07a800d025e01cc08c80c70286011c26180850b823114000861308d216b42d380f9062a02243d380270bce03f40a2808f023d009e003811901ea0142000c059001e001c1cb812f00e604ec07a800d0232031c2618c450b82011c0a18041078200042d48781017226d2000c11900b2003c0038397027604bc03980f5001a050c02083c10986170402380c700a6039432e80270226000401b4027821e044401386b908b9010604880410cba0c4c072413586260fa2097c00f00b2001c09d80f5001a0464063839722da04bc09a85d880a7387c0299038826b031c2618073008e16242c183cd07861aec330808906b60b943d4875110ea1eac4444119898a003a07ac06301d9023e12a8119011e07e407a40858b1a0212097cc631b3206746c140f5833a38ca006c00d000e016405e80651d1100360038059017a002c87c80d503222842003c007001e0f1407a8df3001a387a07ac39700b24a5c07a83150e4a49ac978813b0186382c069812f0776107a006c0af026a3a12001c003001900de00181b4800300dc000402f805e0002080c0030201047e001811e828305040004077800601da081c103000102660018098828f000c0d4403d800600f20a2c003173d050e2c280008037000c00d410d8006043209ec0030d5104ee0018506826f000c243413380064b02098c379000104ae2b880008253000c465412788a2000208ec1550001046e0018a9a822f000c3da41158006258a085c003258904160018ff681ff453400040f3800642fa076d0e50001039e001878281cb322c00040e39932000206ec4250001035e001915681a3451c00040cda25e0002065c00306b9032634e8000818f1a5400040bd8d1e000205dc6bd000102de33c8000816719dc00040af89ee0002055c00316d102a60018b2e814b000c1bb40a380060b8204fc5cf0001026e2e980008127000c16d408d8baa0002045c6930001020634d800080f71a64000407980062dfa03ac003170101ae0018b7a80171a440004007801e001c03c807b0016332400180590a0e0f242618084801700040058079001e01ac27b8001000619e485c8007082e011c26183ad173e121c03a87a90cc204446c6400b801601e485e407b80f2002c003800f00b242f4045807b0e52000203dc079001e002c85e806b00b2001c189800100060abc05482db044a19e402384c30762009c44683e909a61c1c857847480f30004005800f00b21a4c2e9807b00d601e418e8081000e022e261811a810342ec09b8fbe80f3000402c869300f101ee005800f006608cc03d407d8616075a03dc0010baa01ec00182db0412416203dc00100b217543478693000e01ec1438703224e0a041f5884c80f741bc09f90028017002c11a80328017003c03d80010792016412183e703c20c2c5c18007212e1a24005407b801e00cc11b9073209600042e980590d1213dc83780070986428418e81371f5101e684a813f201d01d600187b9229240e409b8f9680e7000c19e400f9baa000400784f700d23df2007c0011efe1a0c0078f6f033a3752007d16d00063dfc6ea85b71ea2034c3c084871eb608d4007406b800601aa036c00316dd01ae19e805880d304fc09e8f3e80bf000c0944059a04a398409f813921aa13147b0405180aa00a425385290006065c0198d991b2e43dc069851d0a1e2dbc02c8bc2808b000c086814a8067034c007c003142a00cc514851d0a1e003c4fe84e3021a151a007c003159228dc50a89fd139a199c0198a290bee011449685170382014400783c5141d011606989eb146e17dc5648a15139a199c0198a290a1e147408a84b50a1244848a886cd008a283a028c1c100a1016e00182090bde043416d905a8067017c518803300b5017e1e480010066283c35e80630b0a28d40668a150ce2063451b80a10ad6017a031c4f5000100ce00084f500021af40318585146a0f1407480a1146a28548b681910065018e4e68a31078a018c034892d0026000c4fe8579041226dc414810d05b6343c0b840698002018c27a8a1503220e7435e85ff0e3a27ac414837e80c700a42ff8197000627f40e38a150087199c021405b8aee0cd451b402980062dec5768029183228a4032867e8053)) (q (ReplayFast.packedGroup 6 0x1154882401781fe00a2004c00301ea00a2003c029000714d4011802f01a614a400180070012410a003c535000e01b45a48ae704f62622004c53501e5000e00184310006008c29a802f002e49ac0b7810f0011005e00585350006034c29486fd001e0d6c00b873d030d005e2628022801f006435d4009909e45a2001c023098a003c01e801b004614d4294802f075a0fcc89e8d4702ba030c04c8009002e082c82482070982000c14b8032802f49ac8b4806105de0ca2007c023005e131401c803d0a6a034c00780370a5204e400b403d804600bc2628037075e13140c38453083100de935816e8047035406985350a5200cc0328e211d16071c003806c802303dc0c081628017006c00583c50176015401980650079002e01f8023006e02ec005801100d602ac271849321f21c54069851d21f5004601980370176002c167801115ba2bb4271849321f2046c8604011806602ec0fd80111686106a01fc02300da17fc05d803317ee2f0c57384930245008e011804117f9008e35780370176002c1e483c3004600fc6a381790972167455d404181762f7460c807915e20e9424981c7008500fe35780370176002c1e483c3004605e40ae8301036e2aea001c135000500f6081800280770c740014037817a000a017c08b0005002e0058002801f003c6ed819f1ee900b65a3878913c100ae04e8aec804f40e40348e1e804321343188056803701cc001c02b0262000c057804f0056069401080b7004e006c32d80bf0186213c01d4027807e006e013802d0056069405b803300ca386408a801b03f605d4717402d805a00ac0d28021006e00bc0278045109e00f402085ab02821adc1b44045805602dc02280c3024200ec07880d90b9900ee001802b034a02dc193834f007613040a84045834a00f402085ab0b7600ea020c02b016e02fa01ec02b016e00f201bc003006e02bc22f4037805600b405b803701e20cbc0d280ce806f008400185b1006d00f607880be806f16fc057803a805b000c057803d005606940108003005a050401d86b7006e01040228cb3029e1022022c1ad06d1010619183e8806f00ac016803b034a02dc32f8099069d00b600184c1004200b401580b7034a01bc04c809f0006035c204803724d6051c84880e4807f01c4015403d8106213c0524021800602bc8b68021007a15e42ec803a8043000c01e8579005602dc52e84a7010618940d284c508ae13042ec812902ea00840a08f6511d203ac3908fef125500f601e8003015e009e1e68026807b000c05780790052071c01980651c3100de0c380d307220622015c04f105a000c017802b00c6213a015c04f25ee00ac41680c3005e44f487383711ac6062406940278052129c013402f815e000a016c4c5000700dc0168003005e041409b803d0102034405b84d9007e1dc4390403f9836138c600403d806e000c0168137026600bc019808d007a14c401f8af300ea308c60d85ff0212048c29d8d6c807f00b401e803700060b040198041007e2bb41e2804909262b72020c03d005a023460c83c50092124c5ee403f83f617fc48787cf0f8e1b4436187e7047e18e402f813f198900f6016808d000600bc01980bb024e01ec26c86510b2e00f410a8abd165207ec05383f0806f00b486e808d005e00cc0268127006e00f66118b2b1852154c5794037800600b4017804d024e136408290df026e0244056402d800600dc01680d1007a01642a1813c807b00b40688037010900b6014802d000500de00180b300f602ec014802d8252009e0cb80588007000c05980cd013601ec05d8026800700cc0018075005a0b3c8568037008242a201bc19d1ca100b6016800315e601d4019808d18460b3c2ff8d4b0246042424580ed183500b6001807515e600cc0688c1b004e0b3c6a581090792308a001c03d018a000c06480810d6a193c05b802d0b221dc425480e90e4100b60018081016e032435b86b50066011404a8f06800700b4019800301d20142016c02d011a00cc001803d018a01f4663402d80b6000e01e82bb018a00fc00190a7215a08ac01681d72192237c08b4003807a0aec062803f045600b47c384a9160600cc0868003169611c4023808d219212a401e82bb057a00cc3e085fd009621ac0128117006e13240334047818a00cc2ec86270f82011c0708058807f2c0c05b812700f6009c35b86b5011a00fc022403d80a600f41168af9016e049c040810d20aa17bc046802680bf01ac24983c50155016e0198597042a009c0938b23000606348b690a880a703a40198ed71e0e165c2d0805100a6102c020c0ef0081014e318852d00b101462cb805b0b41012601980590236129c1c7802f0c4a0124022803d0b2e014420785a100a6016e209859f197d014e5ef8af3184601d4300812280a3046c253802f071e00cc0248045007a3c1a024c02f011a020405b822d1e0d011610485ef008900f6581822d15f202dc5a5807a805f026c0664027804e00bc02c808502f100be02680ef094e0f342ec90cf033a399a013c0b300f61ad4066804d004e16bc04b8059008206544384027816601ec35b86b5019a04ac0d2804d005e009c02c884f0b7200cc2538457052a00f472e862b215100f60ce8e651ca2132c01e402f861601241e9802f04110136026812b00a200cc76b81a10f81014602680cd0136) (q (ReplayFast.packedGroup 4 0x199c351807f12d228145dd8bd107462f3a002c003015e0f1426383cb097e00c493581250416411a000c01b0006002c05783c501ba0f24002800101a6131c3518529033212fc018803b024a030406181330c52001c00483a506a90026294817300ee411480e8631004d001e0cc81150202009c0f783a5004a00ac820853b20890006002801b0006002c05b80af078a03741e48107002a1c0c00082ed09860f2c5ab9149000e0ce4073809901ae034c3ba87dd03320fbc00482c3026619840808561003d00260858020800f000c1e59149001602bc1e4870300ba0f1406e8229160602c415787dd0516034c01a884c800b002c00d80b7000602bc20880c68007000c00d80b7002e034c0048003005e00440028007002600a2003c00b06b6256c88280db0b7206cc0074005805e001400484c70862004400d800b01261cf43a18fe5000e043c1228093005e00340178743132a02dc00583cd01c6037c05a80db16b1001e05b802301f5001600380090cae00bc00580190a52001400980238196115435d4019805e000c005855b0051001e00d8009005e002c00c855b000d006625f800b0a5211e429981b125e2001405a88bf067e08941e680e2802300bc004800b00221b4c17e855b109d0046017800b098e2654008926901ee2d5c33991690d76) (ReplayFast.packedGroup 2 0x10016006c05b8003015e0074063400180060f140048d2b0016000c1e483c500020e9400287f1020e037406987ab0c92001a004c00307921fc41e2890515e22bb43328ae706ca2b72003c009000e2d4a004c50f11fa199c351802d0a3a138c635838b0151001e943915105d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36518 : (runProg 6 (evenMask 217) (s36518,get4 s36518 0) p36518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h93 h98 h106 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s36518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R Z7405 u80 80),(R u1 Z3 1)⟩,⟨Z887,(R (R (R Z5137 u63 63) u84 84) u127 127),Z887,Z887⟩,⟨Z1836,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1836,Z1836⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6767 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z267,(R (R Z4279 u90 90) u107 107),Z7584,Z267⟩,⟨Z1115,(R (R Z5257 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z6060,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6871 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4671 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1355,Z1355⟩,⟨Z2308,(R Z6332 u80 80),Z2308,Z2308⟩,⟨Z3428,(R Z7036 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z684,(R (R Z5021 u107 107) u109 109),Z684,Z684⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5646 u63 63) u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2586 u34 34) u52 52),Z6632,(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3620,(R Z7168 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4054,(R (R Z7446 u28 28) u80 80),(R u65 Z27 65)⟩,⟨Z942,(R Z5172 u84 84),Z942,Z942⟩,⟨Z1877,(R Z5853 u117 117),Z1877,Z1877⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6789 u68 68) u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4391 u93 93) u109 109),(R Z7633 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5294 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,(R Z6132 u28 28),Z2069,Z2069⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6890,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z531,(R Z4908 u84 84),Z531,Z531⟩,⟨Z1377,(R (R Z5477 u107 107) u117 117),Z1377,Z1377⟩,⟨Z2412,Z6404,Z2412,Z2412⟩,⟨Z3473,Z7056,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5057 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1659,Z1659⟩,⟨Z2633,Z6692,Z2633,Z2633⟩,⟨Z3696,Z7202,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4131 u84 84),(R Z7485 u80 80),(R u65 Z67 65)⟩,⟨Z1023,(R Z5197 u90 90),Z1023,Z1023⟩,⟨Z1933,(R Z5956 u68 68),Z1933,Z1933⟩,⟨(R u57 Z2942 57),(R Z6815 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4494,(R Z7728 u52 52),(R u71 Z330 71)⟩,⟨Z1182,(R Z5345 u90 90),Z1182,Z1182⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z6196 u28 28),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u126 Z3306 126),Z6919,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4940 u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5540 u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2469,Z6476,Z2469,Z2469⟩,⟨Z3524,(R Z7078 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z774,(R (R (R Z5079 u84 84) u90 90) u107 107),Z774,Z774⟩,⟨(R u106 (R u98 Z1743 98) 106),(R (R Z5721 u107 107) u117 117),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨Z2659,(R Z6732 u68 68),Z2659,Z2659⟩,⟨Z3763,Z7244,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4175 u84 84) u117 117),(R Z7524 u28 28),(R u12 Z158 12)⟩,⟨Z1077,(R (R Z5227 u93 93) u109 109),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z6008 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6843 u28 28) u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4603 u107 107),(R (R Z7768 u28 28) u52 52),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5384 u90 90) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2248,Z6260,Z2248,Z2248⟩,⟨Z3351,Z6954,Z3351,Z3351⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1554,Z5591,Z1554,Z1554⟩,⟨Z2507,(R Z6544 u28 28),Z2507,Z2507⟩,⟨Z3574,(R Z7132 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1779,Z1779⟩,⟨Z2722,(R (R Z6749 u68 68) u80 80),Z2722,Z2722⟩,⟨Z3824,(R Z7288 u52 52),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R (R Z7409 u52 52) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5143 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1846 98),(R Z5821 u109 109),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u62 Z2792 62),(R Z6773 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z271,(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7593 u28 28),Z271⟩,⟨Z1121,Z5262,Z1121,Z1121⟩,⟨Z2024,Z6084,Z2024,Z2024⟩,⟨Z3106,(R (R Z6876 u52 52) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4706 u63 63) u127 127),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1361,(R Z5445 u107 107),Z1361,Z1361⟩,⟨Z2318,(R Z6348 u80 80),Z2318,Z2318⟩,⟨Z3439,Z7040,Z3439,Z3439⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1633,(R Z5655 u109 109),Z1633,Z1633⟩,⟨(R u98 Z2598 98),(R Z6648 u52 52),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3649,Z7181,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4092 u109 109),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1893,Z1893⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6793 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7690 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,Z6149,Z2078,Z2078⟩,⟨(R u62 Z3182 62),Z6895,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4915 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1384,(R (R Z5498 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6424,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3498,Z7061,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R Z5062 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1677 1),Z5691,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2642,(R Z6713 u68 68),Z2642,Z2642⟩,⟨Z3724,Z7210,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4140 u84 84),Z7494,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1038,(R Z5206 u90 90),Z1038,Z1038⟩,⟨Z1948,(R Z5961 u68 68),Z1948,Z1948⟩,⟨(R u57 Z2947 57),(R Z6823 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4524 u109 109),(R Z7749 u28 28),Z334⟩,⟨(R u56 Z1195 56),(R (R Z5354 u90 90) u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2193,Z6216,Z2193,Z2193⟩,⟨Z3320,Z6925,Z3320,Z3320⟩⟩,⟨⟨Z606,(R Z4945 u90 90),Z606,Z606⟩,⟨Z1458,(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),Z1458,Z1458⟩,⟨(R Z2478 u64 64),Z6492,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3534,Z7090,Z3534,Z3534⟩⟩,⟨⟨Z782,(R (R Z5083 u84 84) u90 90),Z782,Z782⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R Z5728 u109 109) u117 117),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2663,(R Z6736 u68 68),Z2663,Z2663⟩,⟨Z3778,(R Z7253 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7530 u28 28),Z194⟩,⟨(R Z1098 u30 30),Z5236,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R Z6020 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R (R Z6847 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4624 u109 109),Z7827,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2252 12),Z6280,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩,⟨⟨Z653,(R (R Z4990 u63 63) u127 127),Z653,Z653⟩,⟨(R Z1578 u63 63),(R (R Z5607 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2516 57),(R Z6555 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3593,Z7142,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5113 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R (R Z5791 u107 107) u109 109),Z1790,Z1790⟩,⟨Z2732,(R Z6753 u68 68),Z2732,Z2732⟩,⟨Z3828,(R Z7293 u80 80),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7419 u80 80),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5158 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1856 98),(R (R Z5828 u109 109) u117 117),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6777 u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z293,(R Z4334 u107 107),Z7614,Z293⟩,⟨Z1126,(R Z5280 u107 107),Z1126,Z1126⟩,⟨(R u56 Z2042 56),Z6104,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3116,(R (R Z6881 u52 52) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1368,(R Z5456 u109 109),Z1368,Z1368⟩,⟨(R u62 Z2356 62),Z6360,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,Z7046,Z3451,Z3451⟩⟩,⟨⟨Z705,Z5036,Z705,Z705⟩,⟨Z1641,Z5661,Z1641,Z1641⟩,⟨(R Z2608 u122 122),Z6664,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3663,(R Z7191 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4122 u84 84),(R Z7470 u80 80),Z35⟩,⟨Z971,(R (R (R Z5182 u63 63) u84 84) u127 127),Z971,Z971⟩,⟨(R Z1919 u109 109),(R Z5894 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u56 Z2888 56),(R Z6799 u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4434 u107 107),(R (R Z7695 u28 28) u52 52),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),Z6168,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3197 126),(R Z6899 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z550 12),Z4924,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1389,(R (R Z5513 u93 93) u109 109),Z1389,Z1389⟩,⟨(R (R Z2452 u107 107) u127 127),Z6440,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3505,(R Z7066 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),(R Z5068 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5698 u117 117),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2646,(R Z6717 u68 68),Z2646,Z2646⟩,⟨Z3738,Z7223,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4154 u84 84) u107 107),(R Z7502 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R Z5213 u107 107),Z1047,Z1047⟩,⟨(R u98 Z1956 98),(R (R Z5972 u68 68) u80 80),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u121 Z2956 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4548,(R Z7754 u28 28),(R u7 Z338 7)⟩,⟨(R u56 Z1202 56),(R Z5361 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2200,(R Z6228 u52 52),Z2200,Z2200⟩,⟨Z3325,(R Z6932 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z4957 u107 107),Z618,Z618⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2486,Z6508,Z2486,Z2486⟩,⟨Z3550,Z7102,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R Z5090 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5733,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2695,(R Z6741 u68 68),Z2695,Z2695⟩,⟨Z3784,Z7273,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4226,Z7558,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5243 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6031,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R (R Z6854 u52 52) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4636 u109 109) u117 117),Z7833,(R u1 Z404 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2262 12),(R Z6296 u80 80),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3382,(R Z6996 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z663,Z4995,Z663,Z663⟩,⟨(R Z1600 u93 93),(R Z5626 u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2541 121),(R Z6568 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z7154,Z3610,Z3610⟩⟩,⟨⟨Z869,(R (R Z5118 u84 84) u107 107),Z869,Z869⟩,⟨Z1814,(R Z5797 u107 107),Z1814,Z1814⟩,⟨Z2743,(R Z6758 u68 68),Z2743,Z2743⟩,⟨Z3833,Z7316,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R (R Z7434 u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z935,(R (R Z5166 u84 84) u109 109),Z935,Z935⟩,⟨Z1871,(R (R Z5842 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u56 Z2829 56),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z297,(R Z4376 u93 93),Z7627,Z297⟩,⟨(R u7 Z1132 7),(R Z5287 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,Z6116,Z2057,Z2057⟩,⟨(R Z3120 u122 122),(R Z6886 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4731 u63 63) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1373,(R (R Z5473 u107 107) u109 109),Z1373,Z1373⟩,⟨(R u62 Z2368 62),Z6380,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3469,Z7050,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5046 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u80 80),(R Z5678 u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2629,Z6675,Z2629,Z2629⟩,⟨Z3675,(R Z7198 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4127 u84 84) u90 90),(R Z7479 u80 80),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5918,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6806 u68 68),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4480 u107 107),Z7715,(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5320 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),Z6180,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),Z6905,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4929 u109 109),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1393,(R Z5525 u93 93),Z1393,Z1393⟩,⟨Z2458,(R Z6456 u28 28),Z2458,Z2458⟩,⟨Z3512,(R (R Z7072 u28 28) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5073 u84 84) u90 90),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1701 65),(R (R Z5717 u107 107) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z6725 u68 68),Z2651,Z2651⟩,⟨Z3756,Z7234,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4168 u84 84),Z7517,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5221 u63 63) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1966,(R Z5988 u68 68),Z1966,Z1966⟩,⟨(R u121 Z2960 121),(R (R Z6837 u52 52) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4594 u107 107),(R (R Z7761 u28 28) u52 52),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5367 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨Z3335,(R Z6940 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z625,(R (R Z4965 u63 63) u127 127),Z625,Z625⟩,⟨(R u126 Z1542 126),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6524,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3568,Z7113,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z830 1),(R Z5096 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1768,(R Z5739 u117 117),Z1768,Z1768⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6745 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3805,(R Z7281 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4252 u63 63) u127 127),(R Z7566 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R Z5249 u107 107),Z1109,Z1109⟩,⟨(R u71 Z2012 71),(R Z6044 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R Z6866 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4650,(R Z7844 u52 52),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5423 u93 93) u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2285,(R (R Z6312 u28 28) u80 80),Z2285,Z2285⟩,⟨Z3388,Z7017,Z3388,Z3388⟩⟩,⟨⟨(R Z675 u30 30),(R Z5003 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1604 u127 127),(R Z5634 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2560,Z6588,Z2560,Z2560⟩,⟨Z3616,Z7160,Z3616,Z3616⟩⟩,⟨⟨Z877,(R (R Z5123 u84 84) u117 117),Z877,Z877⟩,⟨Z1818,(R Z5802 u107 107),Z1818,Z1818⟩,⟨(R u62 Z2777 62),(R (R Z6762 u52 52) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3858,Z7379,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z7406 u80 80),(R u1 Z5 1)⟩,⟨Z897,(R (R Z5140 u84 84) u109 109),Z897,Z897⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6769 u28 28) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z268,(R (R Z4283 u90 90) u109 109),(R Z7586 u52 52),Z268⟩,⟨Z1116,(R Z5259 u107 107),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z6068,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6872 u52 52) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4686,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5439 u117 117),Z1358,Z1358⟩,⟨Z2310,(R Z6336 u80 80),Z2310,Z2310⟩,⟨Z3430,Z7037,Z3430,Z3430⟩⟩,⟨⟨Z686,(R Z5023 u107 107),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2589 98),Z6635,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3642,(R Z7170 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4056,(R (R Z7447 u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z943,(R Z5173 u84 84),Z943,Z943⟩,⟨Z1879,(R (R Z5856 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6790 u68 68) u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4392 u93 93) u109 109),Z7674,(R u7 Z311 7)⟩,⟨(R u7 Z1143 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,Z6136,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4910 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1378,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1378,Z1378⟩,⟨(R Z2425 u63 63),Z6408,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3488,Z7057,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),(R Z5058 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5687,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z6700,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,Z7203,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4135 u84 84) u93 93),(R (R Z7486 u52 52) u80 80),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1024,(R (R Z5199 u90 90) u107 107),Z1024,Z1024⟩,⟨Z1939,(R Z5957 u68 68),Z1939,Z1939⟩,⟨(R u57 Z2944 57),(R (R Z6816 u52 52) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4510 u63 63) u127 127),(R Z7732 u52 52),(R u71 Z331 71)⟩,⟨Z1187,(R Z5346 u90 90),Z1187,Z1187⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6200,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4941 u90 90),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2472,Z6480,Z2472,Z2472⟩,⟨Z3528,(R Z7079 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨Z2660,(R (R Z6733 u68 68) u80 80),Z2660,Z2660⟩,⟨Z3764,(R Z7250 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4182 u84 84),(R Z7526 u28 28),(R u12 Z159 12)⟩,⟨Z1079,(R (R Z5231 u93 93) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6011 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6844 u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4614 u107 107),Z7823,(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5385 u90 90) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2249 12),Z6268,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3353,(R Z6957 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4985,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1564,(R Z5594 u117 117),Z1564,Z1564⟩,⟨(R u57 Z2509 57),(R Z6548 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z7133 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R (R Z5752 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2723,(R Z6750 u68 68),Z2723,Z2723⟩,⟨Z3825,Z7289,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R Z7412 u80 80),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R (R Z5144 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1847 98),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u126 Z2815 126),(R Z6774 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,(R Z4315 u93 93),(R Z7594 u28 28),Z287⟩,⟨Z1123,(R Z5264 u117 117),Z1123,Z1123⟩,⟨Z2030,Z6092,Z2030,Z2030⟩,⟨Z3107,(R Z6878 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4707 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1363 u28 28),Z5447,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2319,Z6352,Z2319,Z2319⟩,⟨Z3443,Z7042,Z3443,Z3443⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5030 u109 109),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1634,Z5656,Z1634,Z1634⟩,⟨Z2599,Z6652,Z2599,Z2599⟩,⟨Z3651,Z7184,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4094,(R (R Z7452 u28 28) u80 80),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z5178 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,(R (R Z5868 u63 63) u127 127),Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6794 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7692 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),Z6151,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3191 62),Z6896,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4916 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1385,(R (R Z5502 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R Z2449 u107 107) u109 109),Z6428,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3500,Z7063,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5064 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1678 1),(R (R Z5692 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2643,(R Z6714 u68 68),Z2643,Z2643⟩,⟨Z3733,Z7211,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4142 u84 84),Z7496,Z88⟩,⟨Z1041,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1041,Z1041⟩,⟨(R Z1950 u34 34),(R Z5963 u68 68),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u57 Z2948 57),(R Z6825 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4528,(R Z7750 u28 28),(R u7 Z335 7)⟩,⟨(R u56 Z1197 56),(R Z5356 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2194,Z6219,Z2194,Z2194⟩,⟨Z3321,Z6926,Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4946 u90 90),Z609,Z609⟩,⟨Z1459,(R (R Z5559 u93 93) u109 109),Z1459,Z1459⟩,⟨(R Z2479 u64 64),(R Z6495 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3545,Z7092,Z3545,Z3545⟩⟩,⟨⟨Z811,(R (R Z5086 u84 84) u90 90),Z811,Z811⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z5730 u109 109),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2664,(R Z6737 u68 68),Z2664,Z2664⟩,⟨Z3780,(R Z7254 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4206,Z7547,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5238 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1992 7),(R (R Z6024 u52 52) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6850 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4627 u109 109),(R Z7828 u52 52),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5397 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z6284,Z2259,Z2259⟩,⟨Z3376,(R Z6982 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z654,Z4991,Z654,Z654⟩,⟨(R Z1579 u63 63),(R (R Z5617 u107 107) u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2518 57),(R Z6556 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z7143 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1791,Z1791⟩,⟨Z2735,(R (R Z6754 u28 28) u68 68),Z2735,Z2735⟩,⟨Z3829,(R Z7294 u80 80),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R (R Z7421 u52 52) u80 80),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5159 u84 84) u107 107),Z917,Z917⟩,⟨(R u98 Z1858 98),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2825,(R (R Z6779 u68 68) u80 80),Z2825,Z2825⟩⟩,⟨⟨Z294,Z4342,Z7615,Z294⟩,⟨Z1127,(R (R Z5281 u107 107) u117 117),Z1127,Z1127⟩,⟨(R u56 Z2044 56),Z6107,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3117,(R (R Z6883 u52 52) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨(R u62 Z2358 62),(R Z6364 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3454,Z7047,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z707 7),Z5037,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,(R (R Z5662 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2613,(R Z6668 u52 52),Z2613,Z2613⟩,⟨Z3666,(R (R Z7192 u28 28) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4123 u84 84),(R (R Z7472 u52 52) u80 80),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5183 u84 84) u117 117),Z973,Z973⟩,⟨(R Z1920 u117 117),Z5902,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2894 56),(R Z6801 u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4466 u63 63) u127 127),(R Z7696 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5315 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨(R u126 Z3199 126),Z6900,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4925,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1390,(R (R Z5517 u93 93) u117 117),Z1390,Z1390⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6444 u52 52),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3506,(R Z7068 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5069 u84 84) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5701 u63 63) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2647,(R Z6719 u68 68),Z2647,Z2647⟩,⟨Z3741,Z7224,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4162 u84 84),Z7508,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5215,Z1049,Z1049⟩,⟨(R u98 Z1957 98),(R Z5976 u68 68),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2957 121),(R Z6832 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4550 u63 63) u127 127),(R Z7755 u28 28),(R u7 Z339 7)⟩,⟨Z1203,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1203,Z1203⟩,⟨Z2204,Z6232,Z2204,Z2204⟩,⟨Z3326,(R Z6933 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z620,(R Z4958 u109 109),Z620,Z620⟩,⟨(R Z1470 u30 30),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2488,Z6512,Z2488,Z2488⟩,⟨Z3563,Z7104,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),(R Z5091 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1761 98),(R Z5734 u117 117),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2700,(R Z6742 u68 68),Z2700,Z2700⟩,⟨Z3789,Z7274,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4239 u117 117),(R Z7559 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6032,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z6863 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7837,(R u1 Z405 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 Z2279 106),(R Z6300 u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3384,(R Z6997 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z665,(R Z4998 u117 117),Z665,Z665⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6576,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7155,Z3611,Z3611⟩⟩,⟨⟨Z871,(R (R Z5119 u84 84) u109 109),Z871,Z871⟩,⟨(R Z1815 u107 107),(R (R Z5798 u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2744,(R Z6759 u68 68),Z2744,Z2744⟩,⟨Z3835,(R Z7355 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3903 u84 84),(R Z7440 u80 80),(R u65 Z23 65)⟩,⟨Z938,(R (R Z5167 u84 84) u109 109),Z938,Z938⟩,⟨Z1873,(R (R Z5846 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2837,(R (R Z6784 u68 68) u80 80),Z2837,Z2837⟩⟩,⟨⟨Z298,(R Z4380 u93 93),(R Z7628 u52 52),Z298⟩,⟨(R u7 Z1135 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,Z6120,Z2058,Z2058⟩,⟨(R Z3121 u122 122),Z6887,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4904 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1374,(R Z5474 u107 107),Z1374,Z1374⟩,⟨Z2401,Z6384,Z2401,Z2401⟩,⟨Z3470,(R Z7051 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5050 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u80 80),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2630,Z6680,Z2630,Z2630⟩,⟨Z3677,(R Z7199 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4128 u84 84) u90 90),(R (R Z7481 u52 52) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5193 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1924,Z5926,Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4483 u109 109),Z7723,(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5321 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z6184,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6906,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u12 Z559 12),Z4930,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1427,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1427,Z1427⟩,⟨Z2459,Z6460,Z2459,Z2459⟩,⟨Z3515,(R Z7073 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5075 u84 84) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1703 65),(R Z5718 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z6726 u68 68),Z2655,Z2655⟩,⟨Z3759,(R Z7238 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4170 u84 84),Z7518,(R u12 Z152 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5222 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u98 Z1969 98),(R (R Z5992 u28 28) u68 68),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2961 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4595 u107 107),(R Z7763 u28 28),(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5369 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2212,Z6248,Z2212,Z2212⟩,⟨Z3337,(R Z6942 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z626,(R Z4967 u93 93),Z626,Z626⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6528 u52 52),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3569,Z7123,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5741,Z1770,Z1770⟩,⟨(R Z2716 u84 84),(R (R Z6746 u52 52) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3806,Z7283,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z247,(R Z4266 u90 90),(R Z7578 u28 28),Z247⟩,⟨Z1110,Z5251,Z1110,Z1110⟩,⟨(R u71 Z2013 71),Z6048,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),(R (R Z6867 u52 52) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4654,(R Z7849 u52 52),(R u65 Z422 65)⟩,⟨Z1341,(R Z5425 u93 93),Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6316 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3390,Z7018,Z3390,Z3390⟩⟩,⟨⟨(R Z676 u30 30),Z5005,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5637 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2581 u34 34) u52 52),Z6592,(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3617,(R Z7161 u52 52),Z3617,Z3617⟩⟩,⟨⟨Z879,(R Z5125 u84 84),Z879,Z879⟩,⟨Z1823,(R (R Z5803 u107 107) u117 117),Z1823,Z1823⟩,⟨(R u62 Z2780 62),(R Z6763 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3859,(R Z7398 u80 80),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7407 u80 80),(R u1 Z6 1)⟩,⟨Z909,(R Z5141 u84 84),Z909,Z909⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u62 Z2789 62),(R Z6770 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,(R Z4286 u90 90),Z7587,Z269⟩,⟨Z1118,(R Z5260 u109 109),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z6076,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6874 u68 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4690 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,(R (R Z5442 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2313,(R Z6340 u80 80),Z2313,Z2313⟩,⟨Z3433,(R Z7038 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z695,(R Z5024 u107 107),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5652 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2592 98),Z6636,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3644,(R Z7172 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4067 u93 93),(R (R Z7448 u28 28) u80 80),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5174 u84 84) u117 117),Z958,Z958⟩,⟨Z1885,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1885,Z1885⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R (R Z6791 u52 52) u68 68) u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4402 u93 93),(R Z7685 u52 52),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5299 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,Z6144,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6892,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4912 u84 84) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1379,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1379,Z1379⟩,⟨(R Z2426 u63 63),(R Z6412 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3489,(R Z7058 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5059 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),Z5688,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),Z6708,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3718,Z7204,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4138 u84 84),(R Z7487 u80 80),(R u65 Z69 65)⟩,⟨Z1025,(R Z5201 u90 90),Z1025,Z1025⟩,⟨(R Z1945 u34 34),(R Z5959 u68 68),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z2945 57),(R Z6818 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4518 u107 107),(R Z7737 u28 28),(R u71 Z332 71)⟩,⟨(R u56 Z1189 56),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6208,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3318,(R Z6922 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z599,(R (R Z4943 u90 90) u107 107),Z599,Z599⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5551 u93 93) u107 107) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2475 u64 64),Z6484,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3530,(R (R Z7080 u52 52) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5081 u84 84) u90 90),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5725 u109 109),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2661,(R Z6734 u68 68),Z2661,Z2661⟩,⟨Z3775,(R Z7251 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7527 u28 28),(R u12 Z161 12)⟩,⟨Z1082,(R Z5233 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z6012 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6845 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z4618 u63 63) u107 107) u127 127),Z7824,(R (R Z386 u68 68) u80 80)⟩,⟨Z1235,(R (R Z5388 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2250,Z6272,Z2250,Z2250⟩,⟨Z3372,(R Z6969 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4986,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1574,(R (R Z5597 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2512 57),(R Z6551 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R (R Z7135 u28 28) u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5109 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R (R Z5789 u107 107) u109 109),Z1787,Z1787⟩,⟨Z2729,(R Z6751 u68 68),Z2729,Z2729⟩,⟨Z3826,(R Z7290 u52 52),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R (R Z7413 u28 28) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5146 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1849,(R (R Z5824 u109 109) u117 117),Z1849,Z1849⟩,⟨(R u126 Z2816 126),(R Z6775 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,Z4319,(R (R Z7595 u28 28) u52 52),Z288⟩,⟨Z1124,(R Z5278 u107 107),Z1124,Z1124⟩,⟨Z2031,Z6100,Z2031,Z2031⟩,⟨Z3114,(R (R Z6879 u52 52) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u12 Z454 12),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1364 u28 28),(R (R Z5453 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,Z6356,Z2320,Z2320⟩,⟨Z3446,(R Z7043 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5032 u109 109) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1637,Z5658,Z1637,Z1637⟩,⟨(R u98 Z2602 98),Z6656,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3654,(R Z7188 u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4105 u117 117),(R (R Z7459 u52 52) u80 80),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R Z5179 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1895,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1895,Z1895⟩,⟨(R u56 Z2881 56),(R Z6795 u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4422,(R Z7693 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5308 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z6152,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6897,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1386,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1386,Z1386⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6432,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3501,Z7064,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),(R Z5066 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5696,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2644,(R Z6715 u68 68),Z2644,Z2644⟩,⟨Z3735,(R Z7213 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4146 u84 84),Z7497,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5210,Z1044,Z1044⟩,⟨(R u98 Z1951 98),(R Z5964 u68 68),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2954 121),(R Z6826 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4530,(R Z7751 u28 28),(R u7 Z336 7)⟩,⟨Z1199,(R Z5357 u90 90),Z1199,Z1199⟩,⟨Z2196,Z6220,Z2196,Z2196⟩,⟨Z3322,(R Z6930 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z612,(R (R (R Z4951 u63 63) u90 90) u127 127),Z612,Z612⟩,⟨Z1461,(R (R Z5561 u93 93) u109 109),Z1461,Z1461⟩,⟨(R Z2480 u64 64),(R Z6496 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3546,Z7096,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2665,(R (R Z6738 u28 28) u68 68),Z2665,Z2665⟩,⟨Z3782,(R (R Z7255 u28 28) u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4218 u107 107),Z7548,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),Z5240,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6028 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z6851 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4631 u109 109),Z7829,(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2260 12),(R Z6288 u52 52),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3378,Z6986,Z3378,Z3378⟩⟩,⟨⟨Z656,(R Z4993 u107 107),Z656,Z656⟩,⟨Z1584,(R Z5619 u107 107),Z1584,Z1584⟩,⟨(R u57 Z2524 57),(R Z6559 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3596,Z7152,Z3596,Z3596⟩⟩,⟨⟨Z859,(R Z5115 u84 84),Z859,Z859⟩,⟨Z1797,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1797,Z1797⟩,⟨Z2740,(R Z6755 u68 68),Z2740,Z2740⟩,⟨Z3830,(R (R Z7297 u28 28) u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R (R Z7424 u28 28) u80 80),(R u65 Z20 65)⟩,⟨Z926,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z926,Z926⟩,⟨Z1861,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1861,Z1861⟩,⟨(R u56 Z2826 56),(R (R Z6780 u68 68) u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z295,(R Z4371 u93 93),Z7623,Z295⟩,⟨Z1128,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1128,Z1128⟩,⟨(R u56 Z2047 56),Z6108,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3118 u122 122),Z6884,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z493,(R (R Z4729 u63 63) u127 127),Z493,Z493⟩,⟨Z1370,(R Z5460 u117 117),Z1370,Z1370⟩,⟨(R u62 Z2362 62),Z6368,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3456,Z7048,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),(R Z5038 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,(R (R Z5672 u107 107) u109 109),Z1650,Z1650⟩,⟨Z2625,Z6672,Z2625,Z2625⟩,⟨Z3670,(R Z7195 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),(R Z7475 u80 80),(R u1 Z37 1)⟩,⟨Z976,(R (R (R Z5186 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨(R (R Z1921 u109 109) u117 117),Z5906,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6802 u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4467 u63 63) u127 127),Z7713,(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5316 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z6175 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),(R Z6902 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z553 12),Z4926,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1391,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1391,Z1391⟩,⟨Z2454,Z6448,Z2454,Z2454⟩,⟨Z3509,(R Z7069 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z759 12),(R Z5071 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1698 65),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6720 u68 68),Z2648,Z2648⟩,⟨Z3750,(R Z7225 u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4166 u84 84),(R Z7512 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),Z5216,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u98 Z1962 98),(R Z5980 u68 68),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2958 121),(R Z6835 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4551 u63 63) u127 127),(R Z7759 u28 28),(R u7 Z340 7)⟩,⟨Z1210,(R (R Z5365 u90 90) u109 109),Z1210,Z1210⟩,⟨Z2206,(R Z6236 u80 80),Z2206,Z2206⟩,⟨Z3327,(R (R Z6936 u28 28) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z621,Z4959,Z621,Z621⟩,⟨(R Z1472 u30 30),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2497,Z6515,Z2497,Z2497⟩,⟨Z3564,Z7107,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5094 u84 84) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨Z2706,(R Z6743 u68 68),Z2706,Z2706⟩,⟨Z3801,(R Z7276 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u117 117),Z7561,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R (R Z5246 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u71 Z2007 71),Z6036,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),(R Z6864 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7840 u52 52),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 Z2280 106),(R Z6304 u80 80),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3385,(R (R Z6999 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨Z667,Z5000,Z667,Z667⟩,⟨(R (R Z1602 u93 93) u127 127),Z5632,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6580,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7156 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z873,(R Z5120 u84 84),Z873,Z873⟩,⟨(R Z1816 u107 107),(R Z5800 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2772,(R Z6760 u68 68),Z2772,Z2772⟩,⟨Z3841,(R Z7357 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3939 u107 107),(R Z7441 u80 80),(R u65 Z25 65)⟩,⟨Z940,(R (R (R Z5168 u84 84) u109 109) u117 117),Z940,Z940⟩,⟨Z1874,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1874,Z1874⟩,⟨Z2838,(R (R Z6786 u68 68) u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4387 u93 93) u107 107),(R Z7630 u52 52),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,Z6124,Z2061,Z2061⟩,⟨(R Z3123 u122 122),Z6888,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4905 u84 84) u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1375,(R Z5475 u107 107),Z1375,Z1375⟩,⟨Z2402,Z6392,Z2402,Z2402⟩,⟨Z3471,Z7054,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u80 80),(R Z5682 u109 109),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2631,(R Z6684 u52 52),Z2631,Z2631⟩,⟨Z3689,(R (R Z7200 u52 52) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4129 u84 84),(R Z7483 u80 80),(R u1 Z43 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5195 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1926,Z5930,Z1926,Z1926⟩,⟨(R u57 Z2939 57),(R Z6811 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4486,(R Z7725 u52 52),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6188,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3302 126),Z6913,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z561 12),Z4931,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5534 u93 93) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2461,Z6468,Z2461,Z2461⟩,⟨Z3519,(R Z7075 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5076 u84 84) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1704 65),(R Z5719 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R (R Z6729 u52 52) u68 68),Z2656,Z2656⟩,⟨Z3760,Z7241,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4171 u84 84),(R Z7520 u52 52),(R u12 Z155 12)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5223 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1974 u110 110),(R Z5996 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4598 u107 107),(R (R Z7764 u28 28) u52 52),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2242,Z6252,Z2242,Z2242⟩,⟨Z3339,(R Z6949 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z646 u93 93),(R Z4968 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6532,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3570,Z7124,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5098 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R (R Z5742 u63 63) u127 127),Z1771,Z1771⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6747 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3820,Z7284,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z262,(R Z4267 u90 90),Z7581,Z262⟩,⟨Z1112,Z5252,Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z6052,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R Z6869 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R Z7851 u52 52),(R u65 Z424 65)⟩,⟨Z1352,(R Z5426 u93 93),Z1352,Z1352⟩,⟨Z2299,(R Z6324 u80 80),Z2299,Z2299⟩,⟨Z3425,Z7027,Z3425,Z3425⟩⟩,⟨⟨(R Z677 u30 30),Z5006,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1606,(R Z5639 u117 117),Z1606,Z1606⟩,⟨(R Z2582 u52 52),(R Z6596 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3618,Z7163,Z3618,Z3618⟩⟩,⟨⟨Z882,(R (R (R Z5126 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨Z1825,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1825,Z1825⟩,⟨(R u62 Z2781 62),(R (R Z6764 u68 68) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3860,(R Z7400 u80 80),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R Z7408 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5142 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1845 98),(R Z5818 u109 109),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u62 Z2790 62),(R Z6772 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7592 u28 28),Z270⟩,⟨Z1119,Z5261,Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z6080,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3105,(R Z6875 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z440,(R (R Z4691 u63 63) u127 127),Z440,Z440⟩,⟨Z1360,Z5443,Z1360,Z1360⟩,⟨Z2316,(R (R Z6344 u52 52) u80 80),Z2316,Z2316⟩,⟨Z3437,Z7039,Z3437,Z3437⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5027 u107 107),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5654 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2596 98),Z6644,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3645,(R Z7173 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u93 93),(R (R Z7449 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z5176 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,(R (R Z5862 u63 63) u127 127),Z1888,Z1888⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6792 u68 68) u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4408 u93 93) u117 117),(R Z7688 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),Z6148,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3181 62),Z6894,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4914 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨(R Z2427 u63 63),Z6416,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3495,Z7059,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z742 71),(R Z5060 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z5689 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2640,(R Z6712 u52 52),Z2640,Z2640⟩,⟨Z3719,(R Z7205 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4139 u84 84),(R Z7491 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1032,(R (R Z5204 u90 90) u117 117),Z1032,Z1032⟩,⟨(R Z1946 u34 34),(R Z5960 u68 68),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u57 Z2946 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4523 u109 109),(R Z7748 u28 28),(R u71 Z333 71)⟩,⟨Z1193,(R Z5352 u90 90),Z1193,Z1193⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6212,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨Z605,(R (R Z4944 u90 90) u109 109),Z605,Z605⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5553 u93 93) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2477 u64 64),(R Z6488 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3531,Z7084,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5082 u84 84) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u98 Z1750 98),(R Z5726 u109 109),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2662,(R Z6735 u68 68),Z2662,Z2662⟩,⟨Z3776,(R Z7252 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7529 u28 28) u52 52),Z164⟩,⟨Z1088,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z6016 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z387,(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7825 u52 52),Z387⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2251 12),Z6276,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3373,(R Z6972 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z652,(R Z4987 u117 117),Z652,Z652⟩,⟨(R Z1577 u63 63),(R Z5604 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2515 57),(R Z6552 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,Z7139,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R (R Z5790 u107 107) u109 109),Z1788,Z1788⟩,⟨Z2731,(R Z6752 u68 68),Z2731,Z2731⟩,⟨Z3827,(R Z7292 u52 52),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R Z7418 u80 80),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1850,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1850,Z1850⟩,⟨(R u126 Z2818 126),(R Z6776 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,Z4322,Z7613,Z290⟩,⟨Z1125,(R Z5279 u107 107),Z1125,Z1125⟩,⟨Z2041,Z6103,Z2041,Z2041⟩,⟨Z3115,(R Z6880 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1365 u28 28),(R Z5455 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),Z6359,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3447,Z7044,Z3447,Z3447⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1639,(R Z5659 u117 117),Z1639,Z1639⟩,⟨(R u98 Z2605 98),Z6660,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3656,(R Z7189 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4119 u63 63) u127 127),(R Z7469 u80 80),(R u65 Z34 65)⟩,⟨Z969,(R Z5181 u84 84),Z969,Z969⟩,⟨Z1897,Z5890,Z1897,Z1897⟩,⟨(R u56 Z2882 56),(R (R Z6796 u28 28) u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4424,(R Z7694 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u120 120),Z6160,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3195 126),Z6898,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4921 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1388,(R Z5510 u93 93),Z1388,Z1388⟩,⟨(R (R Z2451 u109 109) u127 127),Z6436,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3503,Z7065,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),(R Z5067 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5697 u63 63) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2645,(R (R Z6716 u68 68) u80 80),Z2645,Z2645⟩,⟨Z3737,Z7216,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4147 u84 84),(R Z7499 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5211,Z1046,Z1046⟩,⟨Z1954,(R Z5968 u68 68),Z1954,Z1954⟩,⟨(R u121 Z2955 121),(R (R Z6827 u52 52) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4539 u117 117),(R (R Z7752 u28 28) u52 52),(R u7 Z337 7)⟩,⟨(R u56 Z1200 56),(R Z5358 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2198,Z6224,Z2198,Z2198⟩,⟨Z3324,Z6931,Z3324,Z3324⟩⟩,⟨⟨Z615,Z4955,Z615,Z615⟩,⟨Z1464,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1464,Z1464⟩,⟨Z2485,Z6500,Z2485,Z2485⟩,⟨Z3548,(R Z7097 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5088 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5732,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2694,(R Z6739 u68 68),Z2694,Z2694⟩,⟨Z3783,Z7261,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4221 u109 109),Z7557,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z5241,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),Z6029,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z6852 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4635 u109 109) u117 117),(R Z7830 u52 52),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5406 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2261 12),Z6292,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3380,(R Z6990 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z657,(R Z4994 u109 109),Z657,Z657⟩,⟨Z1585,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1585,Z1585⟩,⟨(R u121 Z2535 121),(R Z6560 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z7153,Z3609,Z3609⟩⟩,⟨⟨Z864,(R Z5116 u84 84),Z864,Z864⟩,⟨(R Z1813 u107 107),(R Z5796 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2741,(R Z6757 u68 68),Z2741,Z2741⟩,⟨Z3832,(R Z7298 u80 80),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R Z7428 u80 80),(R u65 Z21 65)⟩,⟨Z932,(R (R Z5165 u84 84) u109 109),Z932,Z932⟩,⟨(R Z1869 u68 68),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u56 Z2828 56),(R (R Z6782 u68 68) u80 80),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z296,(R Z4375 u93 93),(R Z7625 u52 52),Z296⟩,⟨Z1129,(R Z5285 u109 109),Z1129,Z1129⟩,⟨Z2052,(R Z6112 u80 80),Z2052,Z2052⟩,⟨(R Z3119 u122 122),Z6885,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4730 u63 63) u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1372,(R (R Z5463 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u62 Z2364 62),Z6376,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3458,Z7049,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5041 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1653 u80 80),(R Z5673 u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2626,Z6673,Z2626,Z2626⟩,⟨Z3672,(R Z7197 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4125 u84 84) u90 90),(R Z7476 u80 80),(R u1 Z38 1)⟩,⟨Z982,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z982,Z982⟩,⟨(R (R Z1922 u109 109) u117 117),Z5910,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z6804 u52 52) u68 68),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4478 u107 107),Z7714,(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R Z6176 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),Z6903,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4928 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1392,(R Z5521 u93 93),Z1392,Z1392⟩,⟨Z2456,Z6452,Z2456,Z2456⟩,⟨Z3510,(R Z7071 u80 80),Z3510,Z3510⟩⟩,⟨⟨Z762,(R (R (R Z5072 u63 63) u84 84) u127 127),Z762,Z762⟩,⟨(R u65 Z1700 65),(R (R Z5707 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z6724 u68 68),Z2649,Z2649⟩,⟨Z3754,Z7227,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4167 u84 84),Z7515,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5218 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u98 Z1963 98),(R Z5984 u68 68),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2959 121),(R Z6836 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4590 u107 107) u109 109),(R Z7760 u28 28),(R u7 Z341 7)⟩,⟨Z1222,(R Z5366 u90 90),Z1222,Z1222⟩,⟨Z2207,Z6240,Z2207,Z2207⟩,⟨Z3328,(R Z6937 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z623,(R Z4962 u117 117),Z623,Z623⟩,⟨(R u126 Z1541 126),(R (R Z5577 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2501 u110 110),Z6516,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3566,Z7112,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z828 1),(R Z5095 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1767,(R (R Z5737 u63 63) u127 127),Z1767,Z1767⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6744 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,Z7279,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4251 u63 63) u127 127),(R Z7564 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z6040,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),(R Z6865 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7843,(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u106 Z2282 106),(R Z6308 u80 80),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3386,Z7003,Z3386,Z3386⟩⟩,⟨⟨Z670,(R (R Z5001 u63 63) u127 127),Z670,Z670⟩,⟨(R (R Z1603 u93 93) u127 127),Z5633,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6584,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7158,Z3615,Z3615⟩⟩,⟨⟨Z875,(R Z5121 u84 84),Z875,Z875⟩,⟨(R Z1817 u107 107),(R (R (R Z5801 u63 63) u107 107) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6761 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3854,(R Z7358 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4050 u84 84),(R (R Z7442 u52 52) u80 80),(R u65 Z26 65)⟩,⟨Z941,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z941,Z941⟩,⟨Z1876,(R (R Z5852 u63 63) u127 127),Z1876,Z1876⟩,⟨(R Z2851 u63 63),(R (R Z6788 u68 68) u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4390 u93 93) u109 109),(R Z7632 u52 52),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5292,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2067,Z6128,Z2067,Z2067⟩,⟨Z3124,Z6889,Z3124,Z3124⟩⟩,⟨⟨Z519,(R Z4906 u84 84),Z519,Z519⟩,⟨Z1376,(R Z5476 u107 107),Z1376,Z1376⟩,⟨Z2403,Z6400,Z2403,Z2403⟩,⟨Z3472,Z7055,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5056 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u80 80),(R (R Z5683 u109 109) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2632,Z6688,Z2632,Z2632⟩,⟨Z3690,(R Z7201 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4130 u84 84),(R (R Z7484 u52 52) u80 80),(R u65 Z66 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5196 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1928,Z5942,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z6814 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4490,Z7727,(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6192,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3303 126),Z6918,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4939 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5538 u93 93) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2463,Z6472,Z2463,Z2463⟩,⟨Z3521,(R Z7077 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z773,(R (R Z5077 u84 84) u90 90),Z773,Z773⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z5720 u107 107),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨Z2658,(R Z6731 u68 68),Z2658,Z2658⟩,⟨Z3762,Z7243,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4174 u84 84) u117 117),(R Z7522 u28 28),(R u12 Z156 12)⟩,⟨Z1076,(R Z5224 u93 93),Z1076,Z1076⟩,⟨Z1977,(R Z6004 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4602 u107 107),(R Z7765 u28 28),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),(R (R Z5383 u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2247,(R Z6256 u28 28),Z2247,Z2247⟩,⟨Z3341,Z6953,Z3341,Z3341⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4971 u93 93) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6536 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3572,(R Z7126 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R (R Z5746 u63 63) u127 127),Z1773,Z1773⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6748 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3823,Z7287,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4278 u90 90) u107 107),Z7583,Z265⟩,⟨Z1114,Z5256,Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6056,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6870 u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4670 u63 63) u127 127),(R Z7852 u52 52),(R u65 Z427 65)⟩,⟨Z1353,(R (R Z5427 u93 93) u117 117),Z1353,Z1353⟩,⟨Z2304,(R Z6328 u80 80),Z2304,Z2304⟩,⟨Z3427,Z7031,Z3427,Z3427⟩⟩,⟨⟨Z683,(R (R Z5011 u63 63) u127 127),Z683,Z683⟩,⟨Z1614,(R (R Z5642 u63 63) u127 127),Z1614,Z1614⟩,⟨(R (R Z2584 u34 34) u52 52),Z6600,(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,⟨Z3619,(R Z7165 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z885,(R Z5127 u84 84),Z885,Z885⟩,⟨Z1827,(R (R Z5807 u107 107) u117 117),Z1827,Z1827⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6766 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3861,(R (R Z7401 u28 28) u80 80),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36518 ok36518)
