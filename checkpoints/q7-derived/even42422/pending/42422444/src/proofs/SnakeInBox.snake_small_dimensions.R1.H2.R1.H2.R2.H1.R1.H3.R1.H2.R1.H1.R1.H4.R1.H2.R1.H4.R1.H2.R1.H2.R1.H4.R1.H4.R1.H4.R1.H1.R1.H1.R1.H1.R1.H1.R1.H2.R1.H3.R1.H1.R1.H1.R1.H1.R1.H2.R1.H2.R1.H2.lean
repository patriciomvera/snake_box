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
private def s22996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527136358968959959068) (lf 57349) (lf 57349)) (node (lf 11745452195) (lf 112163608428616) (lf 11745452195) (lf 11745452195)) (node (lf 6107619411) (lf 8191048004439824875540) (lf 6107619411) (lf 6107619411)) (lf 3522845)) (node (node (lf 6346382602072256233604) (lf 918839882200645672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 1026943867457142880) (lf 12282388643) (lf 12282388643)) (node (lf 12986944727638820388896) (lf 936849887629803542) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3440993)) (node (node (lf 100615985488019) (lf 900814489246040108) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 855766396733407240) (lf 12819292335) (lf 12819292335)) (node (lf 136355080093896) (lf 1044926384021225508) (lf 136355080093896) (lf 136355080093896)) (lf 3489988619)) (node (node (lf 53328528777233) (lf 1117015860944044084) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638012103) (lf 972891874627551240) (lf 15638012103) (lf 15638012103)) (node (lf 7986667575) (lf 127557845844056) (lf 7986667575) (lf 7986667575)) (lf 1117004867103031372))) (node (node (node (lf 1335443) (lf 85767947468828) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 13422641224) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 8191102047635353419796) (lf 1777753) (lf 1777753)) (lf 3522857)) (node (node (lf 1433735) (lf 13690830888) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 81372115009544) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181459523) (lf 1071984264730230806) (lf 7181459523) (lf 7181459523)) (lf 3441003)) (node (node (lf 1261056276323024916) (lf 11543429164) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1153027620231151792) (lf 90162369658888) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693613) (lf 1071984265669754916) (lf 7315693613) (lf 7315693613)) (lf 9060565032)) (node (node (lf 15235080355) (lf 8265060179407863906358) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140365) (lf 7969669056758351577100) (lf 51132727140365) (lf 51132727140365)) (node (lf 141303956054201) (lf 8191327260602071187536) (lf 141303956054201) (lf 141303956054201)) (lf 1026943869403299936))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 1026932872340865100) (lf 7449468971) (lf 7449468971)) (node (lf 52233044189259) (lf 1044949472692011028) (lf 52233044189259) (lf 52233044189259)) (lf 3424565)) (node (node (lf 14026940557) (lf 125351439925288) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 972891876976427088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15638241445) (lf 972868784883023904) (lf 15638241445) (lf 15638241445)) (lf 3408249)) (node (node (lf 51129505521677) (lf 900819985864507444) (lf 51129505521677) (lf 51129505521677)) (node (lf 1876163) (lf 972867685371379720) (lf 1876163) (lf 1876163)) (node (lf 16040706222) (lf 1044953871946547238) (lf 16040706222) (lf 16040706222)) (lf 109955995041803)) (node (node (lf 94569074278532) (lf 125356540198966) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 1044926382410612748) (lf 6375989323) (lf 6375989323)) (lf 17181802684) (lf 85765396955164))) (node (node (node (lf 614411) (lf 6040223784) (lf 614411) (lf 614411)) (node (lf 3288703017) (lf 1035953265466703958) (lf 3288703017) (lf 3288703017)) (node (lf 123160269275294) (lf 1071939182068498454) (lf 123160269275294) (lf 123160269275294)) (lf 3457357)) (node (node (lf 14161240211) (lf 11543150636) (lf 14161240211) (lf 14161240211)) (node (lf 104466222497946) (lf 101165002031112) (lf 104466222497946) (lf 104466222497946)) (node (lf 127008828350631) (lf 936857579513495584) (lf 127008828350631) (lf 127008828350631)) (lf 9060024331)) (node (node (lf 4228112411) (lf 13422362676) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 127555160375304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023651) (lf 8191327243009885143088) (lf 2023651) (lf 2023651)) (lf 12886007872)) (node (node (lf 1035923583015338118) (lf 12885639232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436448841) (lf 828744804740546580) (lf 5436448841) (lf 5436448841)) (lf 3260685) (lf 8264916049926136627228)))) (node (node (node (node (lf 1106053) (lf 864776897476165660) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 1117002666804428872) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777875) (lf 792714901499150356) (lf 1777875) (lf 1777875)) (lf 3277089)) (node (node (lf 7527046286980775231620) (lf 1026926274868150312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387172460461703204) (lf 1117015860944126048) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 141302345441489) (lf 7969849206241004863510) (lf 141302345441489) (lf 141302345441489)) (lf 3375461)) (node (node (lf 100066162565254) (lf 109962706092076) (lf 100066162565254) (lf 100066162565254)) (node (lf 35738356162593) (lf 972859988789870600) (lf 35738356162593) (lf 35738356162593)) (node (lf 109412288176133265261609002) (lf 7969786163542802956324) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 100064886702120)) (node (node (lf 87046201075363972919820304) (lf 15301640244) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15638143177) (lf 127557845057544) (lf 15638143177) (lf 15638143177)) (node (lf 2039929) (lf 1044946177512521798) (lf 2039929) (lf 2039929)) (lf 125353386082390))) (node (node (node (lf 872488965) (lf 1116978477548617756) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 1026932871938097228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882121) (lf 936849887495585812) (lf 66526426882121) (lf 66526426882121)) (lf 3309867)) (node (node (lf 1695919) (lf 704552) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 693635714730115092) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 855768595756744730) (lf 15504007363) (lf 15504007363)) (lf 3342703)) (node (node (lf 10404098780955983101962) (lf 11543461932) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5570617411) (lf 104457765650440) (lf 5570617411) (lf 5570617411)) (node (lf 15906480301) (lf 7969786164642314584102) (lf 15906480301) (lf 15906480301)) (lf 1105960)) (node (node (lf 1351717) (lf 1008906378532274230) (lf 1351717) (lf 1351717)) (node (lf 14027432139) (lf 7010456379322219577356) (lf 14027432139) (lf 14027432139)) (node (lf 1153058410315055288) (lf 1071984269159415896) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 15033171979))) (node (node (node (lf 581639) (lf 918828887084204072) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 1117004865827848268) (lf 11879702699) (lf 11879702699)) (node (lf 104576584816600607743361050) (lf 693636808134836246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244351)) (node (node (lf 1543675923) (lf 15435874344) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 76967961526280) (lf 12886417590) (lf 12886417590)) (node (lf 61029808136231) (lf 127554757672992) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 86322065875085) (lf 1026920777309929524) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646725) (lf 891803990382395400) (lf 1646725) (lf 1646725)) (node (lf 202317522370640) (lf 7969903260431649685546) (lf 202317522370640) (lf 202317522370640)) (lf 123154362794036)) (node (node (lf 1026915284114751620) (lf 136351656640566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 1044931879968833548) (lf 14027448519) (lf 14027448519)) (lf 3162371) (lf 85767678656540))) (node (node (node (lf 1663115) (lf 136347495333928) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 15435874390) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966964382) (lf 8191093041535610290198) (lf 14966964382) (lf 14966964382)) (lf 3408215)) (node (node (lf 3556941829) (lf 8264961094718503436332) (lf 3556941829) (lf 3556941829)) (node (lf 1548461) (lf 936830091722391560) (lf 1548461) (lf 1548461)) (node (lf 9076870068535266394278) (lf 127556905418784) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 85764591550475)) (node (node (lf 10671579287) (lf 112157300195380) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 118759604551688) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859763) (lf 127556101013566) (lf 1859763) (lf 1859763)) (lf 109957203165195)) (node (node (lf 26940786663461) (lf 1026926275271098432) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573325) (lf 7969669061156398088212) (lf 123709085573325) (lf 123709085573325)) (lf 3211535) (lf 900805692213329948)))) (node (node (node (node (lf 1597573) (lf 900805693421453340) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292748) (lf 8412724213885960978504) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14497235092) (lf 936830091722489876) (lf 14497235092) (lf 14497235092)) (lf 3309861)) (node (node (lf 1187975) (lf 918844280247222312) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (node (lf 140752589668560) (lf 7969903249436533407766) (lf 140752589668560) (lf 140752589668560)) (lf 3506533)) (node (node (lf 5972877333) (lf 918828889097732140) (lf 5972877333) (lf 5972877333)) (node (lf 106115691421881) (lf 84664543035400) (lf 106115691421881) (lf 106115691421881)) (node (lf 893035) (lf 972878685588357156) (lf 893035) (lf 893035)) (lf 112159246352424)) (node (node (lf 3422871587) (lf 105565330604086) (lf 3422871587) (lf 3422871587)) (node (lf 58829979623499) (lf 5534689831825006821388) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307144792) (lf 8191327255104513048646) (lf 206716307144792) (lf 206716307144792)) (lf 704523))) (node (node (node (lf 2483134469) (lf 10469720092) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 1008918473160212556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510288969) (lf 7674737328758622568468) (lf 6510288969) (lf 6510288969)) (lf 3457325)) (node (node (lf 3288473613) (lf 7114276904) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 972859991139221526) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603345246266892386) (lf 1044943975536443418) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3457393)) (node (node (lf 10537361555) (lf 1026915280154820652) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 122052099178504) (lf 1728707) (lf 1728707)) (node (lf 7449960527) (lf 972878685722574886) (lf 7449960527) (lf 7449960527)) (lf 94567060389932)) (node (node (lf 29140078370853) (lf 1116992771199778870) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906513101) (lf 101164465258508) (lf 15906513101) (lf 15906513101)) (lf 1007707) (lf 15435874315))) (node (node (node (lf 2751537157) (lf 1035922479140667432) (lf 2751537157) (lf 2751537157)) (node (lf 11745452199) (lf 125351037190230) (lf 11745452199) (lf 11745452199)) (node (lf 6510321741) (lf 792716001010778134) (lf 6510321741) (lf 6510321741)) (lf 3440961)) (node (node (lf 10134659219) (lf 864785690750517292) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 127552744161288) (lf 136352328261814) (lf 136352328261814)) (node (lf 128108608643271) (lf 1071953475719790624) (lf 128108608643271) (lf 128108608643271)) (lf 3375485)) (node (node (lf 103364630364308) (lf 1026926274868150324) (lf 103364630364308) (lf 103364630364308)) (node (lf 1026932878649868420) (lf 127554489204744) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 1007735) (lf 972878686393663536) (lf 1007735) (lf 1007735)) (lf 900819990092513334)) (node (node (lf 56628540137507) (lf 918839884214009920) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 7969885229540465754124) (lf 14966972619) (lf 14966972619)) (lf 3326211) (lf 1035913683047612444))) (node (node (node (lf 81000833945388945089052676) (lf 100061598367784) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995961004) (lf 1117015860944044122) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690018337) (lf 7969741119849947774998) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 85771907383428) (lf 100067101294636) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 1071938082556772360) (lf 12684992669) (lf 12684992669)) (node (lf 9076870067985174806694) (lf 127557845057568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85767678558219)) (node (node (lf 14966579351) (lf 125351037157428) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852103) (lf 972881979022753800) (lf 48933703852103) (lf 48933703852103)) (node (lf 958565) (lf 999907981276201030) (lf 958565) (lf 958565)) (lf 1117002667811340360)) (node (node (lf 1333091880732508196) (lf 12885770304) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 123709085524113) (lf 6125012668180596998164) (lf 123709085524113) (lf 123709085524113)) (lf 3227927) (lf 1008892084880834588)))) (node (node (node (node (lf 1597575) (lf 918820091662532636) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 125357748158536) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834326425623) (lf 7674584206371291693076) (lf 47834326425623) (lf 47834326425623)) (lf 3309863)) (node (node (lf 1302667) (lf 1026932871938015272) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 15435907174) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181475939) (lf 8191327228716233981974) (lf 7181475939) (lf 7181475939)) (lf 3424615)) (node (node (lf 2214764553) (lf 1026915279752052780) (lf 2214764553) (lf 2214764553)) (node (lf 106115557171377) (lf 909811792090447880) (lf 106115557171377) (lf 106115557171377)) (node (lf 893029) (lf 1044943976207532068) (lf 893029) (lf 893029)) (lf 123154362794024)) (node (node (lf 12013838499) (lf 8265042165009354391606) (lf 12013838499) (lf 12013838499)) (node (lf 113263322349706) (lf 828743704692031500) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905775456441) (lf 1071984267951456326) (lf 136905775456441) (lf 136905775456441)) (lf 136348770959450))) (node (node (node (lf 1155205) (lf 123155772080156) (lf 1155205) (lf 1155205)) (node (lf 4228259887) (lf 13690945612) (lf 4228259887) (lf 4228259887)) (node (lf 16711950553) (lf 7674755343157132083220) (lf 16711950553) (lf 16711950553)) (lf 3260721)) (node (node (lf 3288604689) (lf 123152416636968) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 936845487771353136) (lf 135802505322647) (lf 135802505322647)) (node (lf 15638241507) (lf 972867685371379744) (lf 15638241507) (lf 15638241507)) (lf 3391859)) (node (node (lf 18143888236557) (lf 9150620983040286703660) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 792723697592205320) (lf 15235342531) (lf 15235342531)) (node (lf 13503516619794991923246) (lf 7969885243834116915238) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1026915279751708683)) (node (node (lf 88253503491431971867082756) (lf 1008906379203444790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062963875027697804) (lf 127552744325132) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1711434936395595868) (lf 868363))) (node (node (node (lf 79791760605864921497911300) (lf 105557411659816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 1035951066443415638) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034775) (lf 936831191234117654) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 10403111059) (lf 94564040212524) (lf 10403111059) (lf 10403111059)) (node (lf 12819259547) (lf 738671705165299720) (lf 12819259547) (lf 12819259547)) (node (lf 131407277777063) (lf 118759604551712) (lf 131407277777063) (lf 131407277777063)) (lf 3473789)) (node (node (lf 2214846491) (lf 1008916274136809524) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 891809487940616200) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007667) (lf 7674737344151785357360) (lf 1007667) (lf 1007667)) (lf 12214919222)) (node (node (lf 88859811120685952352403462) (lf 1026926274868330560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 675621310113693716) (lf 16040845519) (lf 16040845519)) (lf 3227913) (lf 7379472334386467536924))) (node (node (node (lf 95118293049477) (lf 100062672109608) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 15435874394) (lf 105564995944592) (lf 105564995944592)) (node (lf 12986944728738600517712) (lf 7305703369191469744150) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539291)) (node (node (lf 3691241495) (lf 8412580083304722071596) (lf 3691241495) (lf 3691241495)) (node (lf 12953575599) (lf 747680004065902600) (lf 12953575599) (lf 12953575599)) (node (lf 1117020816129425608) (lf 828753601907441700) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 10470121500)) (node (node (lf 53328528793629) (lf 136347495645236) (lf 53328528793629) (lf 53328528793629)) (node (lf 1477229061658452038) (lf 999907975236206600) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 8121147479) (lf 972891881070067792) (lf 8121147479) (lf 8121147479)) (lf 112159514902604)) (node (node (lf 1400875) (lf 8265060189303468556360) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 7010456383720266088468) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162395) (lf 819740899860201500))))) (node (node (node (node (node (lf 286739) (lf 864776896133988380) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 109957203279944) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151171) (lf 1044919785877618708) (lf 5839151171) (lf 5839151171)) (lf 3178785)) (node (node (lf 7526974222789667537028) (lf 105558888153128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (node (lf 123710025179345) (lf 972878684648833046) (lf 123710025179345) (lf 123710025179345)) (lf 3490145)) (node (node (lf 819742003734659206) (lf 900814489514475564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 891795194289242120) (lf 12819292319) (lf 12819292319)) (node (lf 136355080077512) (lf 1044928583044513828) (lf 136355080077512) (lf 136355080077512)) (lf 100059182333959)) (node (node (lf 53330676293661) (lf 15033172020) (lf 53330676293661) (lf 53330676293661)) (node (lf 119311039013063) (lf 999913472794427400) (lf 119311039013063) (lf 119311039013063)) (node (lf 16712130791) (lf 1071975470918910040) (lf 16712130791) (lf 16712130791)) (lf 13690830859))) (node (node (node (lf 1597587) (lf 1008892084881113116) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 136352864600136) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348809) (lf 7674638249566820237332) (lf 53332287348809) (lf 53332287348809)) (lf 3162411)) (node (node (lf 1695879) (lf 123151745466408) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 82471224000520) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 738675003700281370) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 1261056276323024904) (lf 1008900880974168108) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1153027620231119024) (lf 91262015504392) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315497005) (lf 828759099599880230) (lf 7315497005) (lf 7315497005)) (lf 7113867275)) (node (node (lf 12013887651) (lf 918834386655871030) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285802504266) (lf 6051225687487578062860) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136904835801273) (lf 1044953874765119568) (lf 136904835801273) (lf 136904835801273)) (lf 1035951068658057312))) (node (node (node (lf 73735) (lf 94561490010152) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 9150611993433217990732) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 1044953870738587668) (lf 52232909840411) (lf 52232909840411)) (lf 3473717)) (node (node (lf 14027202705) (lf 1117018059967332392) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 666609712007053320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676901) (lf 999890383049900064) (lf 15906676901) (lf 15906676901)) (lf 3424633)) (node (node (lf 51129237020685) (lf 918834384642424884) (lf 51129237020685) (lf 51129237020685)) (node (lf 1679561) (lf 127554354970632) (lf 1679561) (lf 1679561)) (node (lf 131407076245678) (lf 1071984265803972646) (lf 131407076245678) (lf 131407076245678)) (lf 9060401204)) (node (node (lf 125355869642914) (lf 126456051843126) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (lf 17249018081) (lf 819740897712603164))) (node (node (node (lf 1155211) (lf 123151745187880) (lf 1155211) (lf 1155211)) (node (lf 4362477613) (lf 125351439925334) (lf 4362477613) (lf 4362477613)) (node (lf 15034212510) (lf 6125057705276382412822) (lf 15034212510) (lf 15034212510)) (lf 3490125)) (node (node (lf 1220629) (lf 7379517379178834346028) (lf 1220629) (lf 1220629)) (node (lf 103366039781530) (lf 855765297221763080) (lf 103366039781530) (lf 103366039781530)) (node (lf 131407143297191) (lf 972886377069330464) (lf 131407143297191) (lf 131407143297191)) (lf 9060401163)) (node (node (lf 6375596059) (lf 112156226453556) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 108863999754248) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023635) (lf 1044953872617635888) (lf 2023635) (lf 2023635)) (lf 12885426187)) (node (node (lf 1035927981061849222) (lf 8412724209487914467392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510223437) (lf 7305586274501646270484) (lf 6510223437) (lf 6510223437)) (lf 3293453) (lf 8412490002516081475612)))) (node (node (node (node (lf 1138821) (lf 105563585773596) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 13422477384) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564352149) (lf 101165002129428) (lf 14564352149) (lf 14564352149)) (lf 3293473)) (node (node (lf 385055) (lf 105560230330408) (lf 385055) (lf 385055)) (node (lf 1387172460461703188) (lf 15033253984) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1153045214564909264) (lf 7674737329858134196246) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391845)) (node (node (lf 819742003734659206) (lf 918828888023990316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028272) (lf 999881586956746760) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288176133265261412394) (lf 1044931881579446308) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 105562176487464)) (node (node (lf 1335331) (lf 15435874356) (lf 1335331) (lf 1335331)) (node (lf 128107668971721) (lf 1071975465952673800) (lf 128107668971721) (lf 128107668971721)) (node (lf 1693419988264583256) (lf 7969930297422576746566) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 126452897726550))) (node (node (node (lf 1409359877) (lf 10469687324) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 1035940071327055948) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973401673) (lf 127555698065428) (lf 5973401673) (lf 5973401673)) (lf 3375405)) (node (node (lf 7600842271574581133446) (lf 123151745499176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 936830094205911060) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007331) (lf 127553683849242) (lf 15504007331) (lf 15504007331)) (lf 3375473)) (node (node (lf 85232590831888008332066826) (lf 8412724198492798189612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 108856349032456) (lf 6644359235) (lf 6644359235)) (node (lf 130307430383788) (lf 1044931881713664038) (lf 130307430383788) (lf 130307430383788)) (lf 327691)) (node (node (lf 29140078338083) (lf 1026920777310191670) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912724082829) (lf 7453178237092054122508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1121531562716496056) (lf 1071984269562069086) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1117018060974129252))) (node (node (node (lf 1237127) (lf 94563771711528) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 13691076684) (lf 11879702695) (lf 11879702695)) (node (lf 6510321755) (lf 7969687076654419230742) (lf 6510321755) (lf 6510321755)) (lf 3309887)) (node (node (lf 1812111379) (lf 868392) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 738667307118723080) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012121219142) (lf 101166881308704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539321)) (node (node (lf 103914386186381) (lf 1116992771199516724) (lf 103914386186381) (lf 103914386186381)) (node (lf 1876173) (lf 936839987327189000) (lf 1876173) (lf 1876173)) (node (lf 202317522370608) (lf 1044957170749915178) (lf 202317522370608) (lf 202317522370608)) (lf 123154631229492)) (node (node (lf 125355869642884) (lf 900825485704495168) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966989007) (lf 936849886958714892) (lf 14966989007) (lf 14966989007)) (lf 3195139) (lf 85767947091996))) (node (node (node (lf 1155085) (lf 426024) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 136347495776342) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843297) (lf 1044925283570057238) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 10182836931262867980292) (lf 8412535047308448284716) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548445) (lf 972858889278226440) (lf 1548445) (lf 1548445)) (node (lf 8781695141208057757862) (lf 972891874627551264) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 774704906874748956)) (node (node (lf 12819095707) (lf 13690830900) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 122058139484168) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1728691) (lf 909835988728627270) (lf 1728691) (lf 1728691)) (lf 1008916276754251848)) (node (node (lf 22542605918217) (lf 125357211287616) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573321) (lf 8191029990041315360788) (lf 123709085573321) (lf 123709085573321)) (lf 3244303) (lf 918820090991247388)))) (node (node (node (node (lf 1138823) (lf 8265042150715703230492) (lf 1138823) (lf 1138823)) (node (lf 11068532857727317475340) (lf 8486511190180933402696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775721031) (lf 972858889278324756) (lf 52232775721031) (lf 52232775721031)) (lf 3162407)) (node (node (lf 1302673) (lf 13422362664) (lf 1302673) (lf 1302673)) (node (lf 30239992635415) (lf 1117018059967381604) (lf 30239992635415) (lf 30239992635415)) (node (lf 140752589619408) (lf 1044946174291296278) (lf 140752589619408) (lf 140752589619408)) (lf 3539301)) (node (node (lf 2214780937) (lf 9150503889449974857772) (lf 2214780937) (lf 2214780937)) (node (lf 106115691421873) (lf 738675003700232200) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315742821) (lf 127555698196516) (lf 7315742821) (lf 7315742821)) (lf 112155286634507)) (node (node (lf 6644097059) (lf 7527172402059630149686) (lf 6644097059) (lf 6644097059)) (node (lf 927853687049044106) (lf 666609712812425228) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303956300009) (lf 1044953874094030918) (lf 141303956300009) (lf 141303956300009)) (lf 123154631229530))) (node (node (node (lf 2483200005) (lf 8412724189696705167388) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1026932871938129996) (lf 1433647) (lf 1433647)) (node (lf 8120967257) (lf 7969885233938512265236) (lf 8120967257) (lf 8120967257)) (lf 3522861)) (node (node (lf 2214731785) (lf 737320) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 792723702625468452) (lf 100617327796375) (lf 100617327796375)) (node (lf 13134604257418382426148) (lf 1044953871141240858) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3482023)) (node (node (lf 711654513434574986) (lf 9150611975841031946284) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1859779) (lf 15569518600) (lf 1859779) (lf 1859779)) (node (lf 7449960495) (lf 999900283486847014) (lf 7449960495) (lf 7449960495)) (lf 94564040146955)) (node (node (lf 55528357437477) (lf 12214517814) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027432077) (lf 855760899175350284) (lf 14027432077) (lf 14027432077)) (lf 1007725) (lf 136348502524010))) (node (node (node (lf 4899020805) (lf 1116987273641295912) (lf 4899020805) (lf 4899020805)) (node (lf 12819226795) (lf 7114276950) (lf 12819226795) (lf 12819226795)) (node (lf 6510321693) (lf 101165136347158) (lf 6510321693) (lf 6510321693)) (lf 3473729)) (node (node (lf 10403094675) (lf 900814488306352172) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 675621309442588680) (lf 16644571321) (lf 16644571321)) (node (lf 128108608643239) (lf 108863999754272) (lf 128108608643239) (lf 128108608643239)) (lf 3391869)) (node (node (lf 103364630364300) (lf 12885426228) (lf 103364630364300) (lf 103364630364300)) (node (lf 47833655337027) (lf 909820588183601160) (lf 47833655337027) (lf 47833655337027)) (node (lf 974947) (lf 999900284157935664) (lf 974947) (lf 974947)) (lf 100064618528822)) (node (node (lf 56628540203047) (lf 9150503900445091135552) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 7969930265536739541004) (lf 16040714443) (lf 16040714443)) (lf 3482023) (lf 10469310492))) (node (node (node (lf 81000834017446539126980612) (lf 1008906378532012072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 15033172058) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332689952801) (lf 8191102048734865047574) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 1237015) (lf 7527136367765052981292) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 693636807732150280) (lf 1564735) (lf 1564735)) (node (lf 136904835916005) (lf 1071975465952673824) (lf 136904835916005) (lf 136904835916005)) (lf 85767946993675)) (node (node (lf 14966841503) (lf 126450683002932) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 127556100014088) (lf 44535120453641) (lf 44535120453641)) (node (lf 958517) (lf 127556637884486) (lf 958517) (lf 958517)) (lf 13422878792)) (node (node (lf 1333088032240467976) (lf 136352327729216) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1008921229322191048) (lf 6272586620770541846548) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3408153) (lf 1026906483658752028)))) (node (node (node (node (lf 1204363) (lf 8265060165114212745244) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 1035937872572366920) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641372183) (lf 8191093040436098662420) (lf 52232641372183) (lf 52232641372183)) (lf 3408169)) (node (node (lf 1433739) (lf 1035940071326973992) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 136354877866086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778806339) (lf 1044953870872805398) (lf 6778806339) (lf 6778806339)) (lf 3457383)) (node (node (lf 5972959253) (lf 1035922479141011500) (lf 5972959253) (lf 5972959253)) (node (lf 141300197695665) (lf 972862187813158920) (lf 141300197695665) (lf 141300197695665)) (node (lf 893005) (lf 7969930278730879074340) (lf 893005) (lf 893005)) (lf 125353386082344)) (node (node (lf 15235063971) (lf 109963377180726) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 7010429357724455305228) (lf 1679437) (lf 1679437)) (node (lf 136905775325369) (lf 8191291228506517274698) (lf 136905775325369) (lf 136905775325369)) (lf 1106010))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1008918473831350348) (lf 7449485359) (lf 7449485359)) (node (lf 16711885001) (lf 8191264177221939052564) (lf 16711885001) (lf 16711885001)) (lf 3309873)) (node (node (lf 5436088337) (lf 1117015860944044072) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 114361558327376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906676963) (lf 127554354970656) (lf 15906676963) (lf 15906676963)) (lf 3424627)) (node (node (lf 15944730714125) (lf 1116987273641803820) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 101166075904008) (lf 15235375299) (lf 15235375299)) (node (lf 16040902862) (lf 8191246172719034187814) (lf 16040902862) (lf 16040902862)) (lf 94565113888779)) (node (node (lf 88255274378863047984037892) (lf 9150593966940080570422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 7453223273088327909388) (lf 5436465223) (lf 5436465223)) (lf 2105581) (lf 16644104312))) (node (node (node (lf 106507) (lf 109955995041832) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 123152416637014) (lf 1450033) (lf 1450033)) (node (lf 12913153249393756454942) (lf 972859988789952534) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227975)) (node (node (lf 12013723795) (lf 1008900880973856812) (lf 12013723795) (lf 12013723795)) (node (lf 12819194011) (lf 747678904554258440) (lf 12819194011) (lf 12819194011)) (node (lf 135805324288199) (lf 122058139484192) (lf 135805324288199) (lf 135805324288199)) (lf 3506557)) (node (node (lf 2214846487) (lf 1026930672914726964) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 936845484885409800) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 7969885249331675054128) (lf 811059) (lf 811059)) (lf 900825487650652224)) (node (node (lf 100617059360931) (lf 12885606464) (lf 100617059360931) (lf 100617059360931)) (node (lf 8781650092566125297862) (lf 6051207677487115059220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178765) (lf 7527046286976412385308))) (node (node (node (lf 112710479093893) (lf 1116992771199516712) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 136347495776346) (lf 1466419) (lf 1466419)) (node (lf 12986944728738600517664) (lf 7969786155846221561878) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162463)) (node (node (lf 5838725143) (lf 9150449846254446313516) (lf 5838725143) (lf 5838725143)) (node (lf 12953575583) (lf 765694402843820040) (lf 12953575583) (lf 12953575583)) (node (lf 136355080093924) (lf 7305658340891777351716) (lf 136355080093924) (lf 136355080093924)) (lf 94567060045864)) (node (node (lf 4362346527) (lf 737332) (lf 4362346527) (lf 4362346527)) (node (lf 1477229061658451976) (lf 127556636950536) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 8121147447) (lf 999913478834339920) (lf 8121147447) (lf 8121147447)) (lf 1008918476045942860)) (node (node (lf 10994466657705893576714) (lf 8486421118188385828936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322158224) (lf 7305604288900155785236) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195163) (lf 819740900128636956))))) (node (node (node (node (node (lf 548883) (lf 864776896402423836) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 1008916274136924232) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 738671705165398036) (lf 1728707) (lf 1728707)) (lf 3211553)) (node (node (lf 7527046280383705464964) (lf 105559156588584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466531) (lf 9150621011627589025888) (lf 1466531) (lf 1466531)) (node (lf 141302345490649) (lf 999900282413105174) (lf 141302345490649) (lf 141302345490649)) (lf 3514795)) (node (node (lf 86871553228934) (lf 8265042159511796252716) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144030826654) (lf 909809593067159560) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076604459) (lf 828759099465662500) (lf 61030076604459) (lf 61030076604459)) (lf 100064618266664)) (node (node (lf 6509830161) (lf 125351439925300) (lf 6509830161) (lf 6509830161)) (node (lf 128107132035271) (lf 127557308121096) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712130743) (lf 1071978769453793374) (lf 16712130743) (lf 16712130743)) (lf 6040502283))) (node (node (node (lf 1597603) (lf 1026906483659030556) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 112156226535500) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 7969786154746709934100) (lf 66526963769431) (lf 66526963769431)) (lf 3195179)) (node (node (lf 1433759) (lf 125351037157416) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 82471626653704) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789635) (lf 747682203089240090) (lf 15369789635) (lf 15369789635)) (lf 3506539)) (node (node (lf 1261056276323008520) (lf 94565114265644) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1153027620096901296) (lf 96760244731912) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676941) (lf 7305703377987562766374) (lf 15906676941) (lf 15906676941)) (lf 136348502523944)) (node (node (lf 15235113123) (lf 112162400469046) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947084) (lf 6125012663782550487052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153058410315186392) (lf 1044957173300052048) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1117015861950873696))) (node (node (node (lf 188423) (lf 819749693805658152) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 125358016593996) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357961290) (lf 1044957169273520148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522869)) (node (node (lf 114361021636748) (lf 15301640232) (lf 114361021636748) (lf 114361021636748)) (node (lf 9076653868811560468630) (lf 675616911396012040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1062977070778040484) (lf 127554489204768) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3449251)) (node (node (lf 10478164982626875818004) (lf 100061329932340) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15369609417) (lf 765703198936973320) (lf 15369609417) (lf 15369609417)) (node (lf 7449747505) (lf 1044931881982099498) (lf 7449747505) (lf 7449747505)) (lf 5771788299)) (node (node (lf 1026915284114751620) (lf 1116992771199942710) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 1044928581433901068) (lf 7449862223) (lf 7449862223)) (lf 17249018049) (lf 864776894657396764))) (node (node (node (lf 1269899) (lf 125351036878888) (lf 1269899) (lf 1269899)) (node (lf 4362477609) (lf 15301640278) (lf 4362477609) (lf 4362477609)) (node (lf 123160269275294) (lf 6493992586751244533782) (lf 123160269275294) (lf 123160269275294)) (lf 3342673)) (node (node (lf 3556941843) (lf 7527091331768779194412) (lf 3556941843) (lf 3556941843)) (node (lf 104465551409306) (lf 891794094777597960) (lf 104465551409306) (lf 104465551409306)) (node (lf 135805189808295) (lf 999907975236206624) (lf 135805189808295) (lf 135805189808295)) (lf 1105931)) (node (node (lf 6375596055) (lf 1008918473160097844) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 111063023042568) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023603) (lf 1071984266475061296) (lf 2023603) (lf 2023603)) (lf 109960223178824)) (node (node (lf 1035927981531652230) (lf 1008911876761583680) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6510223433) (lf 7453160227091591118868) (lf 6510223433) (lf 6510223433)) (lf 3326221) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 7527172387765978988572) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1035937872303833160) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728661) (lf 855765297221861396) (lf 1728661) (lf 1728661)) (lf 3178789)) (node (node (lf 81605370723245044590002182) (lf 1116998268757737512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11363716796102272647188) (lf 136354475212896) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709958062288) (lf 7969885235038023893014) (lf 123709958062288) (lf 123709958062288)) (lf 3424613)) (node (node (lf 2214780949) (lf 8265060173910305767468) (lf 2214780949) (lf 2214780949)) (node (lf 175926223028256) (lf 127553415331848) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288167125515646877738) (lf 891813892295540772) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 105557411561483)) (node (node (lf 2617548835) (lf 868404) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874766045382) (lf 127558247759880) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 206716307161204) (lf 8191291226307494019142) (lf 206716307161204) (lf 206716307161204)) (lf 136348502523990))) (node (node (node (lf 2483101701) (lf 1026906483659063324) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 112157300277324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120901719) (lf 1044939577087213588) (lf 8120901719) (lf 8120901719)) (lf 3391789)) (node (node (lf 1140957193) (lf 125351037190184) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 936830094608564244) (lf 135802102669463) (lf 135802102669463)) (node (lf 1035953273856082082) (lf 891813891624452122) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408241)) (node (node (lf 10404368998033204142090) (lf 1008900881645305900) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1630403) (lf 114354578259976) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 8781442903887011250214) (lf 1957999) (lf 1957999)) (lf 900814492534374444)) (node (node (lf 55528357404707) (lf 1035927976699150390) (lf 55528357404707) (lf 55528357404707)) (node (lf 15906480331) (lf 738667307118886924) (lf 15906480331) (lf 15906480331)) (lf 1153058409375531192) (lf 15301640203))) (node (node (node (lf 1368199) (lf 1008900880973791272) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 136353133035596) (lf 12819243183) (lf 12819243183)) (node (lf 6241869901) (lf 738672804677025814) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 5570207763) (lf 16643981352) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 765688905285599240) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012121219110) (lf 972874282441244704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075)) (node (node (lf 103914386137229) (lf 12214255668) (lf 103914386137229) (lf 103914386137229)) (node (lf 1679493) (lf 972868784883023880) (lf 1679493) (lf 1679493)) (node (lf 202317522141232) (lf 891813893100847152) (lf 202317522141232) (lf 202317522141232)) (lf 1105972)) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 127555697999884) (lf 16040730831) (lf 16040730831)) (lf 3227907) (lf 1008892084880736284))) (node (node (node (lf 42334217805837) (lf 900819985864507432) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 868438) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690051153) (lf 6494001593950499291158) (lf 53332690051153) (lf 53332690051153)) (lf 3539287)) (node (node (lf 10537312403) (lf 819749697295401004) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 999880487445102600) (lf 12953559213) (lf 12953559213)) (node (lf 9076843046387410583718) (lf 127557308121120) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 774704907143184412)) (node (node (lf 14966579355) (lf 6040502324) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 15570763784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135255098540210) (lf 936857586492899398) (lf 135255098540210) (lf 135255098540210)) (lf 1026930675263766600)) (node (node (lf 26940786663433) (lf 1035933474525855808) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085556937) (lf 1044917586854330388) (lf 123709085556937) (lf 123709085556937)) (lf 3293455) (lf 85767678754844)))) (node (node (node (node (lf 1204359) (lf 9150485866255372320796) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786243596) (lf 9150593976835685220424) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232775720983) (lf 999880487445200916) (lf 52232775720983) (lf 52232775720983)) (lf 3211559)) (node (node (lf 1433745) (lf 112156226453544) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 15301689444) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 7969930271034297679894) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 5972959255) (lf 112161729380396) (lf 5972959255) (lf 5972959255)) (node (lf 106115691389105) (lf 101165404733448) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315742797) (lf 7674737337554715590692) (lf 7315742797) (lf 7315742797)) (lf 9060401192)) (node (node (lf 11208532131) (lf 900819986804178998) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532298) (lf 6051198665889813790732) (lf 113263389532298) (lf 113263389532298)) (node (lf 141303956299961) (lf 8781623065464292442182) (lf 141303956299961) (lf 141303956299961)) (lf 7114276875))) (node (node (node (lf 10000375941) (lf 8486511165991677591580) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 112157300310092) (lf 3288719403) (lf 3288719403)) (node (lf 8120901705) (lf 8191246162823429537812) (lf 8120901705) (lf 8120901705)) (lf 3178801)) (node (node (lf 3288473609) (lf 1026943867054456872) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 127554355683364) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603345245797105700) (lf 747687700647411744) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3539313)) (node (node (lf 1286173) (lf 125355869110316) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 130849265942536) (lf 13624729795) (lf 13624729795)) (node (lf 61030076833871) (lf 127555698212902) (lf 61030076833871) (lf 61030076833871)) (lf 1008900883591462956)) (node (node (lf 55528894308389) (lf 100062672404534) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323533) (lf 909804095509102604) (lf 130306155323533) (lf 130306155323533)) (lf 1007709) (lf 136348770959466))) (node (node (node (lf 4899086345) (lf 11543085096) (lf 4899086345) (lf 4899086345)) (node (lf 12819226791) (lf 737366) (lf 12819226791) (lf 12819226791)) (node (lf 6241755165) (lf 855766396733489174) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 12013707411) (lf 918828887084269612) (lf 12013707411) (lf 12013707411)) (node (lf 12819341467) (lf 693635708220506120) (lf 12819341467) (lf 12819341467)) (node (lf 135805726957799) (lf 111063023042592) (lf 135805726957799) (lf 135805726957799)) (lf 3416479)) (node (node (lf 846763051944411276) (lf 918844280247222324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56629748359235) (lf 972870983906312200) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 127555698294832) (lf 974899) (lf 974899)) (lf 100061598367755)) (node (node (lf 88858040197222780681601030) (lf 112163071557696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 8191327223218675843084) (lf 14966972615) (lf 14966972615)) (lf 3514795) (lf 774704901304713244))) (node (node (node (lf 95118293082253) (lf 1026920777309929512) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 125351439925338) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332555735073) (lf 1044926383081701398) (lf 53332555735073) (lf 53332555735073)) (lf 3473755)) (node (node (lf 3691175955) (lf 864785692227010604) (lf 3691175955) (lf 3691175955)) (node (lf 1432179319744348190) (lf 82465519747080) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 136904835915977) (lf 127558247759904) (lf 136904835915977) (lf 136904835915977)) (lf 1008892087498440732)) (node (node (lf 999903581552459926) (lf 136347495612468) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964745) (lf 936857579513495560) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 936859785516154954) (lf 2023543) (lf 2023543)) (lf 112159246434380)) (node (node (lf 1333091880732508168) (lf 918844280918343752) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8265082710607389065360) (lf 6493947549655459119124) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3490073) (lf 10469408796)))) (node (node (node (node (lf 1335435) (lf 8412634117704157593628) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 126457259802696) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 828753600833699860) (lf 65426780905495) (lf 65426780905495)) (lf 3424553)) (node (node (lf 1695883) (lf 112157300195368) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 16643981418) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778806307) (lf 8781623039076013375510) (lf 6778806307) (lf 6778806307)) (lf 3359083)) (node (node (lf 5972860937) (lf 94565114232876) (lf 5972860937) (lf 5972860937)) (node (lf 869299194305118384) (lf 999883785980035080) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 892973) (lf 1044949473765752868) (lf 892973) (lf 892973)) (lf 125351036780555)) (node (node (lf 11476983971) (lf 918834385313693750) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140427) (lf 7674512144379207122956) (lf 51132727140427) (lf 51132727140427)) (node (lf 141303956185305) (lf 1044953874362466378) (lf 141303956185305) (lf 141303956185305)) (lf 737291))) (node (node (node (lf 1220741) (lf 1035913683316555804) (lf 1220741) (lf 1220741)) (node (lf 3154468903) (lf 9150593979034708475980) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930377) (lf 1044946174157078548) (lf 136904298930377) (lf 136904298930377)) (lf 3375413)) (node (node (lf 5436219409) (lf 15033172008) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 118759604838488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906709733) (lf 792724797103849504) (lf 15906709733) (lf 15906709733)) (lf 3252619)) (node (node (lf 18143888187405) (lf 11543593004) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646787) (lf 891802890870751240) (lf 1646787) (lf 1646787)) (node (lf 16040902830) (lf 7969930279830390702118) (lf 16040902830) (lf 16040902830)) (lf 11543085067)) (node (node (lf 125905692565667) (lf 123157516910646) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 7674584201973245181964) (lf 7449747535) (lf 7449747535)) (lf 2105533) (lf 16643981323))) (node (node (node (lf 221195) (lf 112155286732840) (lf 221195) (lf 221195)) (node (lf 3288719401) (lf 1117015860944044118) (lf 3288719401) (lf 3288719401)) (node (lf 12913153249393488019486) (lf 999881586956828694) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3457353)) (node (node (lf 14161207443) (lf 94565113954348) (lf 14161207443) (lf 14161207443)) (node (lf 104466222563498) (lf 765693303332175880) (lf 104466222563498) (lf 104466222563498)) (node (lf 135805324288167) (lf 15570763808) (lf 135805324288167) (lf 135805324288167)) (lf 3539325)) (node (node (lf 4228128799) (lf 1035937872303685684) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 972874282441244680) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 8191246178216592326704) (lf 679987) (lf 679987)) (lf 918839882200645643)) (node (node (lf 127005875298467) (lf 1026926274868363328) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 6124994653782087483412) (lf 1712209) (lf 1712209)) (lf 3195149) (lf 774704903586414620))) (node (node (node (lf 112711552835717) (lf 12214255656) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 868442) (lf 3691421747) (lf 3691421747)) (node (lf 12986944728738600452128) (lf 891813891356016662) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3318163)) (node (node (lf 5838921751) (lf 105564659515436) (lf 5838921751) (lf 5838921751)) (node (lf 106115691372719) (lf 792716001010696200) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108541542600) (lf 7674593222366639472676) (lf 128108541542600) (lf 128108541542600)) (lf 94560953106443)) (node (node (lf 4362346525) (lf 1026943867054456884) (lf 4362346525) (lf 4362346525)) (node (lf 14027399367) (lf 972888576092618760) (lf 14027399367) (lf 14027399367)) (node (lf 7986798679) (lf 127557308973136) (lf 7986798679) (lf 7986798679)) (lf 1026932874287022156)) (node (node (lf 90068884478223274941366282) (lf 918844282260521032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229187940496) (lf 7674539170375017906196) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293467) (lf 8264961085922410414108))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8412580074508629049372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 109958277021768) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 747678904554356756) (lf 1728659) (lf 1728659)) (lf 3244321)) (node (node (lf 7527046286980976582794) (lf 1008911876090232872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466515) (lf 126458870415456) (lf 1466515) (lf 1466515)) (node (lf 141302345490641) (lf 127555698081814) (lf 141302345490641) (lf 141302345490641)) (lf 3539297)) (node (node (lf 100065692762246) (lf 9150485875051465343020) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 936831191234035720) (lf 1581121) (lf 1581121)) (node (lf 109412288176133265261609034) (lf 7305703376888051138596) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 100059182333963)) (node (node (lf 6510092321) (lf 1117018059967332404) (lf 6510092321) (lf 6510092321)) (node (lf 15638077641) (lf 999917870841004040) (lf 15638077641) (lf 15638077641)) (node (lf 16577781943) (lf 130857454469230) (lf 16577781943) (lf 16577781943)) (lf 123154362794070))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047989276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 1008918473160179788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510288983) (lf 1044931880505704468) (lf 6510288983) (lf 6510288983)) (lf 3244331)) (node (node (lf 1695903) (lf 136347495612456) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 675621316220600340) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 101165404782618) (lf 15369789603) (lf 15369789603)) (lf 3285391)) (node (node (lf 1269787) (lf 1116987273641672748) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 12348293128) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 7674638259462424887334) (lf 15906676909) (lf 15906676909)) (lf 327687)) (node (node (lf 8338730055520019054755) (lf 100061598629942) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285802504204) (lf 828747003226963980) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1153058410315186360) (lf 1044957173836922968) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 15033491552))) (node (node (node (lf 319495) (lf 864785690750451752) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 126457528238156) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961242) (lf 1071984264596013076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359031)) (node (node (lf 1204243) (lf 126450951569448) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 693631310173929480) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 909820588183601184) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 10478164982626875817996) (lf 1008906378532012084) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1876169) (lf 101166210138120) (lf 1876169) (lf 1876169)) (node (lf 7315529777) (lf 972878685991010346) (lf 7315529777) (lf 7315529777)) (lf 6040223755)) (node (node (lf 125355399856260) (lf 12214681654) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448523) (lf 7453277316283856453644) (lf 14027448523) (lf 14027448523)) (lf 17248821441) (lf 918820090991149084))) (node (node (node (lf 1400971) (lf 126450682724392) (lf 1400971) (lf 1400971)) (node (lf 4362477585) (lf 126450951569494) (lf 4362477585) (lf 4362477585)) (node (lf 123160269275294) (lf 7969732112650693017622) (lf 123160269275294) (lf 123160269275294)) (lf 3359063)) (node (node (lf 3557007381) (lf 819749695953223724) (lf 3557007381) (lf 3557007381)) (node (lf 1581245) (lf 909808493555515400) (lf 1581245) (lf 1581245)) (node (lf 9076870068535266394310) (lf 127556636950560) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 85770966990876)) (node (node (lf 6375858207) (lf 1026932871938015284) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 114361557975048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859795) (lf 972881985465417790) (lf 1859795) (lf 1859795)) (lf 109960491614280)) (node (node (lf 8486322024707295297670) (lf 123158187999296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553310987325458780586000) (lf 7674521155976508391444) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162383) (lf 864776894657495068)))) (node (node (node (node (lf 1335429) (lf 900805693153017884) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786292772) (lf 13422510152) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777813) (lf 891794094777696276) (lf 1777813) (lf 1777813)) (lf 3195173)) (node (node (lf 1187979) (lf 12885426216) (lf 1187979) (lf 1187979)) (node (lf 1387172460461588500) (lf 1035953265735155812) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 140752589668568) (lf 1044943975268007958) (lf 140752589668568) (lf 140752589668568)) (lf 3457381)) (node (node (lf 1543675913) (lf 8412634126500250615852) (lf 1543675913) (lf 1543675913)) (node (lf 175926222913568) (lf 1071939182068416520) (lf 175926222913568) (lf 175926222913568)) (node (lf 1941613) (lf 936849888569327652) (lf 1941613) (lf 1941613)) (lf 109960223064104)) (node (node (lf 2885984291) (lf 16643981364) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 130857453862920) (lf 58829174317131) (lf 58829174317131)) (node (lf 1693419988264583256) (lf 1044949476047454278) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1106006))) (node (node (node (lf 1409392645) (lf 85769021243420) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 13690912844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769417) (lf 7453376399873705295892) (lf 66526963769417) (lf 66526963769417)) (lf 3440941)) (node (node (lf 2214731789) (lf 126450683035688) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 82471626735638) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 936849887898239002) (lf 1876069) (lf 1876069)) (lf 3441009)) (node (node (lf 10671595675) (lf 123156845821996) (lf 10671595675) (lf 10671595675)) (node (lf 1663171) (lf 118753161641992) (lf 1663171) (lf 1663171)) (node (lf 7449960551) (lf 936849888703545382) (lf 7449960551) (lf 7449960551)) (lf 918828887084204043)) (node (node (lf 55528894275619) (lf 100062672371766) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758980237) (lf 747674506507845644) (lf 13758980237) (lf 13758980237)) (lf 1007723) (lf 15436144742))) (node (node (node (lf 1630343) (lf 1026915279751708712) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 123151745499222) (lf 16040468655) (lf 16040468655)) (node (lf 6241869853) (lf 747680004065984534) (lf 6241869853) (lf 6241869853)) (lf 3408193)) (node (node (lf 1812127763) (lf 819749693805723692) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 909804095508938760) (lf 16644513974) (lf 16644513974)) (node (lf 131407277777123) (lf 127555160375328) (lf 131407277777123) (lf 131407277777123)) (lf 3219847)) (node (node (lf 86321998758028) (lf 1008911876090232884) (lf 86321998758028) (lf 86321998758028)) (node (lf 1876101) (lf 999890383049900040) (lf 1876101) (lf 1876101)) (node (lf 202317387923504) (lf 936849889374634032) (lf 202317387923504) (lf 202317387923504)) (lf 425995)) (node (node (lf 56628540153895) (lf 918839883140268096) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 7453340366678639755276) (lf 13893198023) (lf 13893198023)) (lf 3318163) (lf 1026906483658653724))) (node (node (node (lf 80999653353768227677749252) (lf 918834384642424872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 864788446912544912) (lf 16643981398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690018385) (lf 7305658333195195957270) (lf 53332690018385) (lf 53332690018385)) (lf 3359067)) (node (node (lf 10537312389) (lf 9150404810258172526636) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 127553281097736) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 999917870841004064) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 819740897712504843)) (node (node (lf 12819095703) (lf 123151745466420) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 130854232637448) (lf 1646665) (lf 1646665)) (node (lf 991349) (lf 972886383511928902) (lf 991349) (lf 991349)) (lf 1035937874518523976)) (node (node (lf 26940786647049) (lf 126456722931776) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085556881) (lf 6051225691885624573972) (lf 123709085556881) (lf 123709085556881)) (lf 3227925) (lf 85767947190300)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 123158724870216) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106488855) (lf 127553281196052) (lf 48934106488855) (lf 48934106488855)) (lf 3227943)) (node (node (lf 1695889) (lf 1008918473160097832) (lf 1695889) (lf 1695889)) (node (lf 65424633159703) (lf 136354743648356) (lf 65424633159703) (lf 65424633159703)) (node (lf 6913040483) (lf 8191291199919214952470) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 5972877321) (lf 1008900880974135340) (lf 5972877321) (lf 5972877321)) (node (lf 141300197744817) (lf 891797393312530440) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742765) (lf 7969885242734605287460) (lf 7315742765) (lf 7315742765)) (lf 6040125451)) (node (node (lf 11476967587) (lf 900819987072614454) (lf 11476967587) (lf 11476967587)) (node (lf 112163810721930) (lf 6124985642184786214924) (lf 112163810721930) (lf 112163810721930)) (node (lf 136905775456473) (lf 1044957172628963398) (lf 136905775456473) (lf 136905775456473)) (lf 136348502523994))) (node (node (node (lf 11074117765) (lf 1008892085552283676) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1117004865827717196) (lf 3288719399) (lf 3288719399)) (node (lf 15101272265) (lf 1044943975133790228) (lf 15101272265) (lf 15101272265)) (lf 3211569)) (node (node (lf 5435957257) (lf 1035951066443415592) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 101166881923120) (lf 135802505322663) (lf 135802505322663)) (node (lf 1603345246266892324) (lf 792723697592205344) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 3359091)) (node (node (lf 18143888236565) (lf 1035922479409578028) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 747687700647411720) (lf 14161600707) (lf 14161600707)) (node (lf 61030076833839) (lf 7674737338654227218470) (lf 61030076833839) (lf 61030076833839)) (lf 1008900883859898412)) (node (node (lf 55528894341157) (lf 12214550582) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480269) (lf 972854491231813644) (lf 15906480269) (lf 15906480269)) (lf 893021) (lf 868359))) (node (node (node (lf 4899282953) (lf 100059182432296) (lf 4899282953) (lf 4899282953)) (node (lf 16040452263) (lf 1026943867054456918) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 891795194289324054) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 14161191059) (lf 94563771777068) (lf 14161191059) (lf 14161191059)) (node (lf 12684976283) (lf 81366008102920) (lf 12684976283) (lf 12684976283)) (node (lf 131407277777095) (lf 114361557975072) (lf 131407277777095) (lf 131407277777095)) (lf 3441021)) (node (node (lf 103364630315148) (lf 109956934729780) (lf 103364630315148) (lf 103364630315148)) (node (lf 47834058006599) (lf 101166881308680) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007715) (lf 1071957878195994672) (lf 1007715) (lf 1007715)) (lf 1008906381149601846)) (node (node (lf 88859811084653856798556166) (lf 105559156768832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 5682272796012252938260) (lf 16040714439) (lf 16040714439)) (lf 3178761) (lf 7084324429206577840156))) (node (node (node (lf 112710479126669) (lf 1035927976698888232) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995960976) (lf 15301640282) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287299617) (lf 7969759134248457289750) (lf 53332287299617) (lf 53332287299617)) (lf 3490139)) (node (node (lf 5838659603) (lf 8265006130714777223212) (lf 5838659603) (lf 5838659603)) (node (lf 12953575607) (lf 738672804676943880) (lf 12953575607) (lf 12953575607)) (node (lf 136904835899593) (lf 130857453862944) (lf 136904835899593) (lf 136904835899593)) (lf 10469212171)) (node (node (lf 2214846493) (lf 704564) (lf 2214846493) (lf 2214846493)) (node (lf 48933703852041) (lf 972886377069330440) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147495) (lf 972888582535184458) (lf 8121147495) (lf 8121147495)) (lf 112156226453515)) (node (node (lf 1333091880732491784) (lf 918844281186779208) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 941365585509941392) (lf 828747003763834900) (lf 941365585509941392) (lf 941365585509941392)) (lf 3522841) (lf 7527091322972686172188)))) (node (node (node (node (lf 1597579) (lf 112160655638556) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 1117002666804592712) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 7674593213570546450452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457321)) (node (node (lf 1302663) (lf 1117004865827602472) (lf 1302663) (lf 1302663)) (node (lf 105015777091763) (lf 81371712356360) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181492323) (lf 1044957169407737878) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 5972959241) (lf 1116987273641639980) (lf 5972959241) (lf 5972959241)) (node (lf 1153027620231151800) (lf 127553683800072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693645) (lf 8191327236412815376420) (lf 7315693645) (lf 7315693645)) (lf 126452897726504)) (node (node (lf 12013854883) (lf 918834385582129206) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 675616912067182604) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303956185273) (lf 1044957172897398858) (lf 141303956185273) (lf 141303956185273)) (lf 1138778))) (node (node (node (lf 1351813) (lf 10469851164) (lf 1351813) (lf 1351813)) (node (lf 4228243499) (lf 123158993305676) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007624) (lf 7969930269934786052116) (lf 136354476007624) (lf 136354476007624)) (lf 3391797)) (node (node (lf 11879456909) (lf 1035953265466703912) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 122058139721822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 130307766132901) (lf 101166210138144) (lf 130307766132901) (lf 130307766132901)) (lf 3375481)) (node (node (lf 51129505521685) (lf 136350985551916) (lf 51129505521685) (lf 51129505521685)) (node (lf 1679555) (lf 936838887815544840) (lf 1679555) (lf 1679555)) (node (lf 131407076245678) (lf 8191327237512327004198) (lf 131407076245678) (lf 131407076245678)) (lf 109960223064116)) (node (node (lf 125905692565637) (lf 8486529194683838267446) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 1044925282898968588) (lf 5302214727) (lf 5302214727)) (lf 1941693) (lf 774704900767809564))) (node (node (node (lf 352267) (lf 5771788328) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 15033172054) (lf 35737416605737) (lf 35737416605737)) (node (lf 15034212558) (lf 127553415413782) (lf 15034212558) (lf 15034212558)) (lf 3391821)) (node (node (lf 12013756563) (lf 1116987273641361452) (lf 12013756563) (lf 12013756563)) (node (lf 104466222563482) (lf 792714901499052040) (lf 104466222563482) (lf 104466222563482)) (node (lf 128108608413863) (lf 127556100014112) (lf 128108608413863) (lf 128108608413863)) (lf 3383707)) (node (node (lf 6375612447) (lf 1117002666804314164) (lf 6375612447) (lf 6375612447)) (node (lf 56630687948871) (lf 999895880608120840) (lf 56630687948871) (lf 56630687948871)) (node (lf 111830139851395718072385586) (lf 7969930285327948841008) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 105562176667712)) (node (node (lf 819750800901554310) (lf 1116998268757950528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750395977) (lf 6493929535256949604372) (lf 53331750395977) (lf 53331750395977)) (lf 3244301) (lf 774704903854850076))) (node (node (node (lf 112711552966797) (lf 900825483422728232) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499315) (lf 16643981402) (lf 1499315) (lf 1499315)) (node (lf 12986944728738332016672) (lf 909828289865531414) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408225)) (node (node (lf 84023517546408279781031942) (lf 7527172396562072010796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 101165136265224) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117020816129425608) (lf 7969741127546529169444) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3489988615)) (node (node (lf 6509830173) (lf 123152416636980) (lf 6509830173) (lf 6509830173)) (node (lf 14564270279) (lf 127556905418760) (lf 14564270279) (lf 14564270279)) (node (lf 7986798647) (lf 999917876880851032) (lf 7986798647) (lf 7986798647)) (lf 112157300195339)) (node (node (lf 11611234467) (lf 9150503904843137646664) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 7969687075554907602964) (lf 1728595) (lf 1728595)) (lf 3375389) (lf 100066027552796))))))
set_option maxRecDepth 524288 in
private def p22996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162285c5af0a1514362d7850c8a1316bc28445078b5e141a222c5b1088912d62b884b48253017409441d5808e0752039c05b00e507f602f81fc82570174095406f80b601ba1b0c04906c104b602e812c83b3011c0ec41d7808e075a038c05b00e11a661f18db0851b15cc146428b8ae60a2a147c573051d0a262b982888b1b15bc2c644498b6211222c8c56f0b2112de2b884b6896315c425844b38ae212ca2ffc6c50bfd1a3636286988cd71b14335461d8d8a1872342c6c50d19197e36a86d28cb31b5432f462d8daa18b22e6c6bd0b9917be35e85ee811b1b3404645c98d9a172232bc6590cad191632c86448c67196431946218cb21882300c6590c0117de32c85f68d071a1434146778d0a19da331c6850cc51a7635986a28d371acc34d46618d66198232ec6b30cb91a3e359868e8abf1b7c2af46958dbe1a7233ec6df0d29193632686a88ccb193433246118cfa1842304c6a70c11172e36785ca8c1f1b3c30745b98dba16e236bc6db0b711b4e36985b88d6f1b642dc45d18dae16e22afc6b70abd001e2e880068b9b173400345cb8b96001a2e4c5c9000d3a2e0ac8e8a9c7f013471f44478b62111a709c5831c2537ee0338dfa8113018c044408580c602120efc04d03bd0e5e034839683c701340f141e1809a07820f2c04d03c9080e033820286cf013c1b3410b8096042a041c063010502060318080810f018c043410580960412070c06501c104ce032813286d3013c1b4436b809e0daa1e7c335079d079e02681e69d1b14942e04e8b80ba032c09b81289d130ecc1fb4e878426190c318c6b30c613a1629482ed04513a0e29482288c7708e405c830904d1189631d86249d03171c1768dc08c9302542a1436d809e0db230bc5a3087d0c8e30b86bd0c910c7619185bd063917e636685f89cff016c058820d006201ba73ec22f017e09da73dc1b51b9139e60ca81c69cef024c04b84689ceb083405886349ce714bc4e34e7181860f2c0554e259c4a01ca737c6b50cb2195c1874e6d80ce0924055439580d20e521ccc069073139ae04b80a904e539a61e584689ccf025c13b4e6581a2398e01e80f09cc3024c72fc0a504e5179e1308263111d02362f3808c8397072c0eb46b98daa1ae42af4e5d807603c272dc0a7014a150270ec007011a38742e546298cfa18a272cc34b0385395e0688e52820f012c0834e5581520fea729c04b02e20412728c1970459393e06881028c970c5413b45fd8c9619f42fe4e259c4a02322f4c5e901193906720830e9c9b0a941904e21832a3882223c44b080211642234e4b88b22a0a723c0a51c8d07ee02f81fa9c93097c1874e43845208bc05f8e429c8f024c13b4e458b460b4a1b2c04f07920cb41b245e38c5219f42f14e43849609da720c6c30ca138fe12581de9c7b163471dc5b90d821b543694e398c86187e359861e9c6f012c06881068ce31b543384e3589e61312719c26506151b0e36286c28bdb17b40464e318ae604341454e2f879a1502232c3d908c938b612c85408207012c0b781028c471b343114e2b82e611a2714c6bd0c2d17c60b782a70211176635e85d88213012c08440ff808a02342f880fe9c4f15cc14486bb0b19177636785dc9b97157c2dc8dcb0d6d386e2af8e1b0d1138962f386cd0bb517ae2f5808c8cb71af432d4e2380de09a42ee863b8d9e18da2f8c5f10d7a17aa2e7c5cf0c75388612a804d054a077a70fc1b514ad184e36686128bf71b3c2fd4e1d8d9e17a270dc6df0d6d18662e786188d3f1b5434f4103854e040a70cc0bf04e5072e30c808d0b9e17b20e1c1c3001e072a31ac269011a18d436685e68d63013412a819503bd174e2e986b09c2f013c19683689c2b004401281c08da31b442dc41a1833e06842b64e138876384627a85a48d771b0431fc6d50c7d11f62dc847d0d761b4a707c5850b8a0b1c2d44e0d9bbe009a705c1870619191e36f86469c13112c1328dd49bc302a423346bb8daa19fa320c28b0b723784320466f81fa0a6a2ffc6bb0abd17d633786df0bfd17562ea85f49c0f015c2158b089c0b1b7c33746678dbe199a701c2df05c20a141014e018d8a19026ffc021004612b26fec581084e03f420f4dfb84a2080a6fcc4390b8616926fbc58b07fb11e436186c50d010fce1f9809707f906660cc819705c537d616f82e300ce065c12982029be7170c2d64df181e200840e34def85d20b8a6f6c2ed0b8137ae1b88b7a9bd3013c1b244db89a2136c2b64de7813a028c0134de58ae212dc6f1c5b90d1a378636286d69bbf06640cd856c879f013c1e783649bbb0f640554ddb8b0616aa33dc6cd0cf5376612785429baf121c2e0439380d20cbc1c944638792013c1be832d06cd117e23180a708bd0e4e1d483c7072537562dc830b0da61b54327458f8af610cc2c74dd385e217026e8c2ef0b81373e22685b1072214542228dcd8b7219bc6e5c6df0da137262b7858d0966371e360868b8daa1a2a6e2c5b1089a148c1078dc38b7218c435986d89b8314a42e04dbf8b6211341c884489b7b15bc2bc842d0b1d038607081329b7715bc21785909b7315bc2bd858e9b6f101420380269b6b1474131854e83cf067412881e69b67112c2d88459080211126d8c51b08a20e8a6d7cdaf132a10bc4d44daf884a10a44cc458b8ade162a6d6c3e107ca28f21bcc35b06f1) (q (ReplayFast.packedGroup 6 0x10ac3b547a38eae073c3d147539f8a327c639804b19321d4c3c5811319dd35767578d6098e7327c3a98c730f16012c08f8c5c990b109c3ab87a3039e1c62639cc9f0ea6045c3c54b4f9d5e35723c5c04f00962e1c585841716f11d4e64f8753170e012c585811516611d4e64f8c85169e013c05180a1009a31cc16387150ea6015c0e787650f16160c27a8fb698e71e1c3af8c730096061c62e4c73993e1d7c3c38187022e33ba5a7c04b009a34fc5a7811718e5354e132875e990b327c7e28c84992f012c02780a301220fec6d08c971b1a0dd4699c4170ec93216025804f009a35fc6bd8d71190a34cc20b8d530b0616147e3c78b0ea6073c38a4d539afe013c6b8804b190a105c05085a90b8a1d7c757871504ca354a7e2c0a3013e119a7e1c0a3013e012c7e18fc5022e119c6424fc58146027c2338d7e9f87028c04f846716d53f065b4811515fd327e051809f08ce327a7decfbb1f7a2b840258fbf821a2bfa7dec04b164e3eee7dd811302322f827ddcc0b021e314a7cecb07021a2ba264fc43b1f3a168c64f8f9b1705327e7dd8c9e9f3b10ec7ce4fbb822633d260ac10f022630527dcc04b16163ee45984c9f8096327a7dcc10d15d93ede2a084ee9f6b013c6b84fb383d22d8277ac2f11de93ec63b581870eb53ebe089811917cd1c1616387049f5b03f43b24fab8142024413b47058e2a03f43824fa983da07ac6824fa78ea2073c3b74fa5809e01347d1c4a309d93e860f68d4c9f3f002400b81c69f3b35ec7cdc0a301220fea7ccc23703953e5e2b3856b034d3e5613f8f9385d20b7a7c8c16902093e3e66781ed19893e361288f8b842e09ca324c0970c913e261d783949f0f06840ef4f8585d617027c1c04502ca17b27c0c0d51eff003c0784f7d87de124277bc105058917d61738ef6828f17d40a34f7b8a460e8a6f6c5c71bd93de624c84b09eef3ddc34784b30aa6156c2c686bb05193dde32186c7051a15542c64f758d5a153a7b9c5bf02a6054401a80849ee31adc33083a68d9b114436686989edf14bc24f85069edb0bc4294807f04593dae01c80889ed3160c7b3c5c50b4d3d962e88e0105113d8e21c85a89ec306cc25b4f5f87c215227aec2ef02a53d6e782847a9eb30fb42494f57872236ca5cccc0b17ee04e45cc4f5585163d4e32286cb0b153d4628785c09e9f115422787789e9b149c2e04f4b8a2238f27a4c06300ce08b4113852717653d1e2598f458d1e190a7a1c27d01ce0a2a7a0c27d05153cfe031806502a92e56602813917293cf62bd8e3d8ade38f279dc2ef1e693ce61c88506888b0e44222466f8b0219ba79bc3910a193cd6031806502a5133e267856c9e67174c2a44ca98d6e1a3c2584c0d845a026c04782769767002c00e81c697533b542844b9b97522e6c606813b17652ea65d48ca89e63146c36b4f2b8c8a3caa797c3fb07713cb604d808f04e53cae365858c97532fe409e8ba8973704dc09c8b9a9e5309440ce81e09e4f092c78e4f25807202120d1c1a3034a15b2791c56d034a0b8a790c6710cfe11ea78fc05f046a17b278ec19503c13c6e76f82f101053c66233809307f11726023818d0b9111de05880b9159111c6238847717050eb61d685c09e2f09241394f158a323bc26a0cda91a8213246c94f13896e3c466e3858c9e1f12642594dd584c63752766cecd0a113c362a58f0b8ba61b1a784c2c90b513c1e10381fa9e0b1a0c36b4f0384aa077a780c18f041607ea77fc4a91dfb161c2b64625846a09a431281fa9df705a406c810a84f3088405f808484e309e404a82709df338043284ef785ee09fc16e4ef580fe055a779c3251ce2124a778c49709653bbe33e86889ddb17142e04eeb84a60c12774c3d90a853b9e28984991d8e12c4772c6850d413b8e2b986b69dc31adc2e9854e9dbf030404246958a263b1a285c5170da21a54285462b8d2a18aa76ec67f08f13b6e1f1851b0749129625384a5004d3b6613182109daf0ba42e04ed58d3a1ada769c5b90aa2162a768c2e70b8119d633086749d9f065c1014ec780c2017c7634ecd8d861a82765ce3b0b153b2622386730d86162a763c4990a193b1600681c086ff0cb41bf8de89d8700e40414ec18076071a29fc3cd0a7d3afe04b80950a813af612682729d7709cc75cc0a907ed175e2eb80589d6f05bc0824eb5818609ca759c3cb08cd0ce619c83370ad908ae110822a9d6338a40ea4eaf818609da756c6a71d5700840784ea986321702750c30505d63a82753c24f04e53a9606183f69d4705840944ea184fe0b8a17dc2fb015539c612681731ce109660b982589bbb0f541b6425984b2377274fc3d506d53a761968e9b87aa37a2199c20b066507f601480ad03f93a661a88025038d3a5e2608e958b46140a111c22504461702749c32d1bd13a4601283509d1f180c0c44e75865a0db2712c0170381388e6ef81c89be3157c31e422b876a0212113c22b0b7e089a6f5c5190cbd36c66f184b28dbf05bc08446dd8982070a36dc0c107660212199c031031e07f603785e303f90c362dc865706190cc619983310ad91b66323863c8dab1b5c34184788da708dc0f486cf816200c410686c48d9b198c36b42c381a2041215dc2bb0aca0b0a362c05b1c451af602d8e748d67016c71241cb808e072a354c03b1be11a9e01d81c08d470ddc6f540598086) (ReplayFast.packedGroup 6 0x1cc45c18bd5090e2d3a5eac04f1f5635641bb8d5a9707171c050837306ea2e0c2438fab1abd2e0e6ae8da08e630dbc0518091009a012c0208017016a1cc41b98375170607b46078da11932369c7e783f71a3e33bc1cd83b3005a056c1ac8bd4981f012c2438fd0970734fc2438d3c8e63013c02687311a76121c2f6473183da1ca207dc0fb0e612de60278b6316d20dc45b34b5f822a2c9a31bc60f0c6d0d6611b818d041a0d620a6c091001205321acc6b300e60d642ef8e2903ad2b0e00a80091f492a7e18c8eae8ebf07a47cc429783260a4c23f829706de028c0508091009e005c5c38b790f160dc45c18b8d1f9e123c2dd85bd0b8e3abc3af83f716be0ecc13182310e61192e1d883f688ff103c0c9429388fe0a4c1b780a3013e192c1b98467192d192e051809f0c96119c5c3441d85e21cd21fec36f0a050a4e1fe8193009e005c14983dd081e17b4325841c85270ff40c980a301220dbc1fd82928f571554145464b87fa1c1432587a48d131b0431f8f408527013c02680171a6e2dd420782928c9710a43c3441d96ee0a4e20c8fcf052610722f6c04f009a34e47e68d36883b345c1bb8d148833363c1bb8d928327064c195c04f15ca012c5f18113181d0ca61b78f9a852707ac38c419383260a4c14bc0a3013e11a2149c04b182a2faa122c0a301220fda0c9caed06de064c382876b087e2baa0c9c04d15b6012c5698ae10146010456b811515d6120c5748aef077602ec3c7835b083210740c98293048a016c0308ac31f122b9a149c04d15b602840488243046e2b8c3258ade848b056c2f686190525064e5758ae10b462a840268adb153e06340c9824515b21a2435f84c1096a162c3d5429381fa0762122c1930322157a002c4c9048a17ac32d8361000a0cac19480ff052e0a4c7efc58b1fbb157c35f4fdb95d60dc45744fd987f62ba21fec46b07f93e9617780f087fb1c147d283fc9faf190c30f81f287fb1c141f283fd06de028c04883fb087e2e027eac4990a2612ca7e2c4a309893ece7d98b509f87028404885030a4e09ca07ac237008217b430c80f503a90ff61fe847f86de1c1421f43fd87ca0dbc7e2837507fa164436486831f8611fa7e9c49709613f0e051809100960fec0898c9487fb3f141ba8fc307fa0f941b7870501460244026801707f634f47e78d1b03d61c927e8cc95022633aa7e7c4c11d813f163828fa507ca0dbc0518091009e3f3a7e1cfc31f893f3e1fd8d8a9f8b0dbc3828fa5009e1c1421f8d929f870dd41fe83e506de028c048840f07f6368a1fec3e506de028c04883fd1f7b0fec62044ef8c7e0a3a275c4ef0ac213aa1fec3e506de028c048804f07fa0fec61843fd87ca0dbc1ba8f9b07fa1c1428143fd809a307c382834b098230640f587250e22164422883fc9f6b320c0898cd8829b05340404fb189823e7a7d6c04f0096315c0878c0e9f4b10bc211878c9ecf0d2c2814f618142027c188830496231b043b7c63f05111d4e3a98ad7158604e456a47538ea62b2409d8b108ea704f409b8ac68ea306dc29084b68e8712f41a847058ea61d0c38285a30edd1c163a18f670e0a044c087840f182d1c163a887050e863d84051809f0096119c62e4f67813e028c7b3846716613d9e3a887050e863d8621d8fb08ea3027c3a980a308ce1d426c6c04b161931ce1ad8b7a8f4714847b0477d80963ef2382c7430e0a168c3a9876f8146027c21d84670ee63ed41b98b6a81eb03e407a8e1c8ecb14647ad47058e861cfc21d87048e7f16141638f668e0b1d0c3a9873f0eca012c3828373161a103c577876d821a2cca382c04f16f6013c02580570e0a323a3a8c04f0ea2365a3b2c7531f8a3ed43a8c37317191cfe3a8804b1f5a013463a873f0096002400b870f039e1dbc2c18fa50eda071c0da8c6a8e871d4c1ee804f00961d0c6398fcf1c1e1df41c687511f8a1d9407e8c988efb1df47e78e0f18e61d0c3a9804d00963f0c3a88d8d0f463eb46384fc389ee36363be8fc30e86002400b81c71ac207ac6c6477d98e61df43a94fcf9f8631cc3a1875307ba013c3be8fcf071a3ec47e28cee9f9f02440508009002e35840f581ed1b1a071c27b8fb104ee33327e1c7431f8a2e1a639c7430ea63f146394d9184ca2d72639c04f170e0dcc6c84b39809e012c1b987a1991a1e260898ce28efb1df438c47438ea61d0c38c871508461df6387834307c61c423abc117023e313a3a1c7430ea60f7402787570ed60e342cc8fc28eaf383c2e285a50ed631cc3ab47438ea60f740278009002e1dac3a1838d0efa13dc0e38b390f111d0e3a484270e851df61ee804f071a13dc3d083e306861df259cc1b50122028413b804b1f9e2ce408b8c649f9f013c02581ed15ee3f3c59e4fa784ca0c3a3d1c4f31f4e0f943d14c63882e318a7e7c4171aa53496027804d169233ee67d81ef1a493f36027804d06e20ddc5a44fa789e613dc7d34fcb83d207ac5ae4fc99e2a3f1e7a282889b1b012c642cc671682044c65c47898012005c0e38d61190a1e2421387190e9206d43d04d61809a012c5a68c9f98e2044c6604c85809a012c64247578ed613dc3c48009002e071c026804b084e1d5c38c87490f4203f40da8c628f13002400b81c7009a012c38a87430f1206d4642cb37022e318a639c4f5190a3f1a3b5c76b0f0e10c43b2476b884e))) (q (ReplayFast.packedGroup 6 0x2c8207cc0f901f618642f681bb00050d5625e850283770dbc1dd83730122013400c800916462ccc56485a30ed62c9405e823706aa0d440428083095e12f4260820505e22c842e08033031a07a424281bb1662184420d86e31f050d561b9836f1666168c7b340f981f6186400180c90bda00bc1b9836f0032002459985a306aa0d4425e80f886ab0d2c1b983fd166503e6257805b06e601345918b33098203e45908b25031a08dc0f4820d0376183430985c906aa075a07cc31b05a503d60c6823703d203d41ac85df01f23ac23c3cf0509011df624485c08eeb017402d805f0eea2b1c16b8acc8eeb017403080910012052c78d83ab163118a60fd86291e3d1ace05085a31d5e3f0c18d46198006043c00181110c31196e34186548c33000c0868b2e8bdb000c2f5c0e30ef9121e05180911d1111fe106806e86c3098c18740fb800603ec1b080e31f590d8607d811900050cae1f286f482970244004814b05d20202149c1eb1a0d07560048e24838b04f4057807081f7013c001804b1606043459540f5841a01ca002c6c70b21000e0ea804b081e000c00281c517d900162078aee8007075414985a306de000c20780fb06560f0c21080a301220134025804101ea0dcc1fb8be7183e2ab4555816508361dd4371878d0b22015428d86c7000a3cca07ac1d50006103c19580fb00962b4c20d877506de028c04883f707c22ba2001c1d5081e000a029c04b02be059457a400381f60cac14981d508fe014c07a800315de07160898c16800703ec19581d5052611fc02980f5083610842d1800306f6197436385910f19000e0ea82930b4603ec195847f00a603d420d816507860dbc026876b038a0d841d983af183e308c61c8061064e000a1b0c113172507161b7839b01ea168c3b580ad005205941b7804d0082140c26081c500ae044c6038359180907160898c0881eb0e6c1e1836f0142012c5f3864b076612245c88bd90b82057c07a8a9f17bd03d60258ad3015a00a45f6804d17ba0104004801703da08dc1ac86b3038a2f6a029c47f06560dbc07d804b00a6106c7cd8be680a711fc07d832b07860a4c1b781d5009a012c24385ed1f362f9c60f81650c322e741d783b718720c9c3988c2300c2000e11b81ed016a01042f580530cb603d41b0800303a203fa30cc36f1f36168c1cd861918461dae7e187319f560c6e18d8ea88c3302b4014804d183e0104004801703da08dc1ac86b31832071610284c1038917b605180911f79121e05180911fb111fe1a5832b06e60a4c57781d50b460ff2195c1d5081e0caa238c09f002a0bac09942978c8a0a3a149c1d5081e302c0258be102262b82122c5790b15075607d8457009a012c00b82450e6211fc24382930f0e0f0c23885ed16ba2e045848b4d017a08dc20d86e31f9e3e0c5a08619031a07a40ea8291052a2dc414b8b79091517b63c3847108ae0dbc20985ed0ed51e1e027845700962dd45bb8b0316f611bc20a87870bdb122c2cf84350f190a4e027804b052617b43c483771916356420a8b5e8f13013c02587a08e63091407d836f014602440258041002e1cc43c48375176e2ce45f48c7b193602d40f68fcf18ce0fdc62d802d07360ecc0af835917412ce607d8b390f112ede026804b167231c23c4c731009e012c3c48c8d023e315a3c4c731009e045c3c44b838b1a1aec1454b798142027c2e3830496bf07b438a4731865203ec027804b0e622ddc5848b3988361e3a398c0fb048a115c027804b16722d6458184150e62123a59cc4130f1d1cc62e38d530e291c2e2e3848e890f013c243870b18660ddc618470b86ea0dcc61f4487809e3f6c5724245809609142438aff16be2da2243c04f0096121c6b7811718f9121e02583751f6911fe0278b7908fe0dd41b98d7888ff35bc1bb8d6c88e3064c5c483711709091607d824506363eaa122c457091e09120c9c375032509161b78f9b048a0a4c3b5829780962cbc5c08b0908e6106c3c3429380960dcc1ba8fd0848b0dbc7cd804f048a1dac59c8d8a848b115c027804b16562ddc2388b03082a1e1a0c9c3731b4503ee0c9829308fe0a5c24380fb09260dbc24380a101220054004864b0b821c2c7d2827481f70a5c0c9829308fe121c249847f052e1cc41ba804b01f633c40a6c113193503ee0c9829308fe0a5c398837501f601340258017048a31ec6388fcf03da319c385814d1742083437d470b802a002417880f0848b11fc14b873106ea09140898ccc848b11fc14b873106ea358414b873108fe064c122870b076608145c1470b852e07b40c9870b176d2b0e7a284b68e172b0c385424586de09125dbc1ed0df52e0e1ba839b1706044c5db4b83846e07b405a83750082005c01480730bbe38a40898fcf197206341ac80f903a903ee24380fb06de2d3e32585c081f70dd41b9836f009a012c02080190012005c6d18d3d192a357c2e08fcf016a07b425e8d1b06a200b41cd8529076e2f4c10680fb06b11cc60c9829308fe0a5c243849308fe012c0278731191a1e2414b4731852e013c025873119ce044c647464b81460244325473181220dbc05183f70526064c23f8297090e005c7e783b10b821cc45618b4f17060bc437d870b84c61c2a5c1c193002a00240784b4f84b607b469247318b8200540048fa5009e012c7d5811718f1121e050804f0b8e) (q (ReplayFast.packedGroup 6 0x15dc2bc8a689aa715bc7654d3b8d0a12ca69bcdc70b1534961978d17807a0d42309c0e31e81178e57485d10aaa184a039c5e300e534560d888b499f72f547ea4cef8366218a64bc27f06020b721acc0b906b1322e22a87cc903f207c51f8c7d88aa20e240fc45108a6207a62aca8308a22912624cc4912ca11543f84c4988a2114c3f54c3984fe16142b64c319c022dd2172c27f05c9308e2898f111ef1211e0db81b5108d307e6f18f78982b191460a46518d0a194260cc27d1fbd30562aa8288981f23c407e8920981715cc7b24c0984fe17d417b8585058e03e415e4be7836a21525eec4970aee37225edc27d0afe157a5eacf45051d2f4e13f8bb78b0e0b025cfc6571c912e760db8ac7958e36e25c9c0f907e92e4601b808896f306dc5bac27d05110a5e14b85b8921f144c4874b718a2e145446a4b5f85ce09fc17b82de94832904290851f1221290649885231481243e28b8515121d2d3e01b808296733d141464b298af220aa588c1a9045d2ba62b98eca959b09fc77f4ac984fe0c0c16e4ac784fa2c42556c5790af626ca242c48512992aae034832f004d2a8e0bf8806942310cc21a8a10953f029c18247f385da3bb23f1c6a10d0a3de23eac0d301e11eae00187728ee3000c3b845df8af2177a32dc65b061d1e963388edc85330bcc14c47a18b8617023c6ce410b151e262bc8a648eef05a406c81328eeb1a0c240476b962216423afc65f0ba21b0470087ab0b191cf627984a309cd1cee24b851919511cc62d18b268e3312641a944e78b06139a389ce01051d1bd607e8e068dc713bc36046e19df20c3a362c011038d1ace13682308d470d6c26546898b16192e2bc89768c3313c427484f51bd1185e3448db88c273804145461184ca3b82307c3e50a9d183628c8a928bf338ec2c845ed8af625322f4c5af1319177e2128eca8307060c3c3458f81621b122a3c5191eed14f61e58f188a7708fc17a43538a320d4a16bc19f05ad071601781c48a1703647c844898a223dba243c0c11e3508ae060822a890b15bc2c7447f82da038223bc44b08a21dda238c3d506fd10661f1847884231d3c10887b887fb06dc10943a5886e122a108c50f07fa08441d28ec7083110760ca81de88331cf429387ac874b143c2d785731da908462d7857300c2017c285806100b6017c6e182110a8a1adc33083a487fb0ff4292878287fb1eb4287841907fa14a43bf8ec709321a8434283530e251066287805f00b606dc109862f1c0218cc2b982890ab216e21fec50f0e763b1c24c86a10d0a0d4c37e43f584fe0af21a9c1b509650cae12581e48653008400681c685af0a840f142d5832a078a149c519096107562b484ec8377153c78585908327030404341678a22146c28c8a4082c73eec5b4414b943a14bc51041298b0e128c273410382062e143518b888207064c20c40ff8ada0cc407dc4ab004d03e60ce8dfa81eb33ec0f68292819b036408140c9819203343ea81b50fc503360d881b30fe503263df87cf036e1f0205ec53b015214f2029c0390101006613e8dca8007012c00c80c901f6000c0298375015b046462d405380962c24020c11b15e9006602580c901f6010400c8af506de028c04883fb06e6012c62c40198006046400180c900960064562813d00a60104071836f014602440ab832b07f62c1a00cc0c900962a8c5528041084217b4001836f06522c1c6c683e50b461dac3d28afd003202b437a813f0b221b042a3865e80333634025804d15f20dbc00c800906a2130457b81e90e3102b6064804b06de17b40208329160e36342d1876b15fa0f9403f873504c21c62029c0410096032407d800306de028c048805315ea02b458383f5090e0e6c562802f027a07142ed85f908e22bcc0658159025102b6064804b009a2be42f680fb00060eec6c683e501763ec457b8033031a02b457e8237017a2b140a580cd15e60bc409b86f4817b0f94001813d041a107419540ad8b7e1cc2029c04b01c60dcc19480f4808303242f680fb00060dbc05e8053008212245a740418906010408c804b18ba058c0b38c4905aa3152020c02b0906012c1b7804d008204646278c5f18ba121c35983c3173e314402d80ad03da08dc2f485dd0c1e3ec4626818d041a11fc07381b880a702f402580c906de03e43be84870eea2b1402580c9017a03ec2f684831616014c1e18af500060dbc01780af027a03fc586416588862c1207fc04b009a2be402086b315fa08dc2f485dd08fe01bc57b820503a903e61b7864a819b0334048804b008200240a5808515e60ebc0658b0515ea0c9c0ac8e1c819b012c02f805d15f60b5c57940bd819203e40258d8d017a3ec457b40bd8096032407c8b0706de17b407d8d8d0b46000c3b58afd017a0eec0268af908420104019818d03d21c943708715046e0d6c1a985791f32075c2c586150d7e1b242e586670baa0334091815f083d03e607d80c90096000c071837301eb3ebc62c40c98006043430c85ed07fa000c07d80f906de032407180a301220134020810f16462cb432584870d662b24592802f08ee03fc1fa839b069603d40dd40ff809a2c8c11b805b0efa120c7dc81650786106c07f8291052a3d8459443fd80060ff40878b3287fb043400140f98006043407c4359831a1d7a07cc0fb06e60dbc30c85ed01f2185c59941bb9f3e) (ReplayFast.packedGroup 6 0x15c479947138cd606943b2890f0ae23cfc6c587128ecb15c44ea89db13c229044f8471394aa28e40c384270dc30f8c3c341a58cd638740d242138cbe193c1b041a5842619ac79f81a5024e299453b8447089619dc36b85731311084e0d28571024e3cfc3b282130dc21c4c2258a7d0932061c131830f0c9e1a2c4cbc35311651c4e79f87128ecb248449488fd084e112c2238459030e3c82389c65f0c9e061c1b046e193c2276c22589968b2706dc74341a58cd6387433581a5131215cc79f8b9e834b19ac80a81a51fce038c13f827b1e7e084c1a18592842725dc21382128b273cfc320844b13c21b8449442138ae23fb44a98d8d030e1d920d2c1a51fce038c17582df05e619ac10985850e25084e1758dcd1e450696335901505d6094c17181a51b9a30e47758153004a3c8c2c180a706da00840838df508be084c1a183b707663e142c98103141e224c48481b318d1084e17582df05c637340a9806b1e46160c7f380e305e607e422f8f3f0b2e40642b88212a03302f47f6898d202e36aa704c4990a1137362068fe6973f27ac49a8a77173e2312109c21310aa24a470488fc8e2726244f589c104fa3732109c1b70e26084a7b3c1b51ecd405e297898a9e473c8c1294e1d8a22387280ac5131c39307e2d78c1e9e67061c7994f6796ea240e7a28f0e8dc306dc13186e107ca36d4356868b0c7e3c3c7b346e19206061c37050138b6216bc492501184fa06dc807cfc71e1d39be737854ea01b16c42d78a74973f112c5cf4775830e1dd26e6ce0b1df20a2a2f9c63f0be52de63428f76932f3734223457f893e15fc29781cf0999240e4cb8b7912053ef61c883a2948310047de490f921e290276ec40108b23b74223500b86720db2804c977129a3fb46fe4ec98af23b226c9c35b1b25401e13281baa00b03740834ed59daa36ca442c26304c222125cfc187173e16e2801c3d107294006130854e9fff0f1c1ca4ffd84c206ea7adc1871eb528d62d885af14693fee20084591bf93fe607c8ff7854a0b72775c2e31dd60b7a355c2630a9519f633e86aa9fdf23dc132884c9fc7098c13088869edf16bc54e4b7184fa19024b4c187061d23765b8896911b93bf62518efc9e7f16bc7b74ecb9da6191414485590aaa3b2a797cf2f0a2a145c4864f2f9476148c4964ecd9d9a1632743ce8705113c4612f830a9c0702647014da180c601a4047809d1e5d004e03280131fc1257e7e682dc8f4b019404c809b060a3f823a5c065003a094a340c44b0f4919ae1a5834705d61a041f9834f068219ac22f89831fda3fd43828fef1b4210242078f3f1fb23c442cd8d7a8e931d2c3a48fd88d0319ac1a3834b131e260c7f18fed12be3fd423c86810d861a227fac3e307ca25524afc95f085e108c4ba495f92be3fce212895692db25e4212896c8f4b111c22c87a49fe3127c29785089fdf10c421389569fdb25ec7f5c45912ed3fa6219842d12dd3f9e17581509c330b7419082491c313f962f485f98ade17e24b4c52312d13f8e228844b12c53f8616f82e100ce3f327efc06500ce0b827edc0fd19213f661758fcd004e3f460988252940b10b421a8a049f9b0a1414380269f87129c0d3441988a2106223bc477042119062b986409f7b11646e74ed38d963b4a7d8c0c107f53dee12482029ee315e42bd89a89e271b447028dbe8dab0f8c22886d49e230a14253856c8cd719ac2888f128cd73dec2b982eb1f620d2c1a08347069e362c335879f14fa28e453f879b141e16bc1ef8a5507e63dc4211806b02ae054c076840d081e04bc0138105094e325461c80fd136d19ae2b9866b1e2216c41a3834b1f7a116420084231b9e2802788c3471442108c536466b8ae616c41a586d70d063c443358fbd9f7a0d2c517466b8cd63f0a788c34b1e2119ae2d886d11c0a174433584591b6610042238391024e2d7c6fe89a49f8716c43688e0508b236cc7ad8391030e2752788ca4b07c63c427d8cfb1068e3ee41a58d8b0b5e15cc2fc4fbd87221b327dcc425085e282a7dac4590f4a36ca7d8ca7d08963dbc2b985d10d8636f45364f119e2211e278fc5111e3d3eb627985aa922314444884f7b8ae62a2c4978a730b5e145c1a583471b1628fc50b86b7072219841f08f7a9f4b158c20485a49def0bdc13f8ef69f3f06c41444f9b8d5e1b0c2c64f9989da13a47c8c3d71bd1380e05281731c053e262928f849f0715ec2c64dfb8b0a09fc1758dfa8e271c4c3174f7784c60bac317821500d6055a7b7c5b114f93d9e5ba89b49ecb06c45ba4f618af62ba2799c65f0c9e0c3a78fc51d127537ee16f82dd025e04c46fd4f1b804e0a1407f4b938bea0bdc5c94f1981ce0a3a789c51d12793c4622c8a6c9e0b18fc3344edd8ce619ac6fe432f865e0e5a488c51b0a3a244276ac66b0ce53b1e11d86349d6310945364ea98af22ba22f1c5e30aa215647aa4e899b921b042ad876e950324b45408e41836e147478987511c5315547e34e25806a0202371c6e30b2105160bf81449c3b24f42908a9498d3266c505845901fa31a2538c1b71b6128f60db81b5109928de51b844d089628f251bca7108a228da6fdc0f91ded378e2c384ab0ad9372e0db81b510a536364bd844b1305094e17182df04a6080a2f1c56f0bc5362e6b6844b08a228e26b6ca3f089a29ca6aec3df08f1356e2bc8a549ab3)))) (q (q (ReplayFast.packedGroup 6 0x164c33484690152025c1f483d904ea1ae66a88d790a8a360a2c9c1a50d720b2c24683e907da263c2c98efb0ee20cfc6f44771990635fc6b7841b14dd164e17582e302a607e42c946b985d60d0c1a6833f0ee21e947e644858bbe06942e184850aca09fc7844485834a0bac3d0852b0b86177c24286b88f67069417587a10a56170c242cdfb0606121424747998762124a35cc1a50b860bac3d085df0a561ae4247812f0909164e035893f0b2609f44e44305812a024c18245df834a10e463485df034a10e40718a9d034a10e4634898f1b961e623a5c2eb0e96378a3ccc903051d1ae60d282eb1dd6380c35c45df953a24fc4c781b70bbd1e5e1668c831b0635dc6a38505138a03f4535466b8cd6244a283c4990a0d1dae4ef8f77124d177e49f85df13e51d2607e8c82849b093418247378ed6156c00247358b0e13a235cc1530b820ed424846a38a5e1a8a335c1b3113d19a6175812f1c05177e5bc8f0e884b160c212448588d20fa424944258b8610f470843ef8b8610f47ac428787de0fa405541a5850e19ac5418287034a19ac2428a93084a177c2258a74884b109453145df8cd60a1c2428a630cd606941438485152615e44c2900d1c3a2ba2242c2870cd612142258a76890b0a1c33584850a2e24d2242c4850b5e0a1c33584a994ca15bc2ef44858cd60a1c0d28a96850f0694254827b04fe1214143897f151224b44dc81b7051219143658f82850f12142548287050a09ec2b586b90f2e108420880e301de1d2433487350e6e009c21a833d12091d26254856b0f2e108420880ef0d7212141428749086a0cf44ac47978f2e1ae424c85af090a12a413f85710f3223a44918c190802245a3ccc1b7158e26f23cbc6b9090a24523c3c1b700091ae60d28a8d090b12a414382850ad6069424286b90842104407784330f6a1ecc0138431067a287a35cc485095209fc35c87870f2e112c4da8b9d12491e5e25484850d721e1c13f827b0cd638742b88ed30c8a0a240db901311d91e1e35c8485034a31a449d8f6f14f6112c70546b9890a2632334c1b716723f52242c669095209fc24286b9125210cc24c85af0ecb24842008d8c8d73126428985af0d72112c6e68ec9186210944d34485895219a424c85af04fe09ec2b885ed090a236446b88cf08661004604448589523fb413f8669034a1d94242894c8ecb17b44b68be710c11ae62b88a708cd312642d784a904fe09ec2b881a50d7223bc48f89270b0219a235cc1a50ae212a413d827f0b5e126435c8513050e0a140db8d3b0ba2112c51b87990f2e0d3419f80268d73252c4ba858112f219a622c84010d7219a2254c7870eca12a40d28a890cd62a024a9c5af089a3c4a48ece29096512a648e87870eca144c24c84a9122e15e473d884c8953247424c85130f0e1d940db8b9f14bd03ee25480fa923b1d940d28a8c8f0f24747f48786923b1d944bf87870eca245646d896f0af224523c3c765034a26023b2c7650866254c3c38f210eca19ac48e48ed9ec223b2520c5211c15247622585b11482247470e8ea8948315c42908a4092a71e1c79087650a26112c2d88f230a26254a791cea91241254e2b88a408f0f254c79087650f0e2d7c0938dcf12ed1e1e4a687651e423fac242c977090a10043c34be78a262f9a4a9c765086626347908fed0a26112c2d885711eb6254a002c00509653c863b2866b1c3a25ec782ca7d14aa12642bc8e7b1165378e77f8de31fb13b2629081b704fa3d1c1444e879f8e3f52711c2631b6a11d41874e0b8ae206dc704c5d10d0a38046f8c2890ab612ca3b2cdf1034a31a4704876516be049c22585b11c151d966f881a50b6215c4537898f153a24fc4e48401093206dc13e87649c1306946f8844b0b6231a47048127034a112c2d88c691c1715c43688e05088e29ba704c57105d60b7c4f982f30b72195c7054df1834a29fa6e7c4251d9137362bc857b134d371e01f8e229b1b15bc4708c1911e133be13081f698d31484289893a948306dc765469987221a62002c68f00091f8e3f18e08932f265c2c84629846a18a248ac513122a290260cc57b183130c60db8a4098133f746dc4be7836629025cfc5791b91083e31881f9041d29062c589979b8e3c3a3c3cdfd0cce1afa0d2c787034a19ac541441f85163c1420f4787834a1e1c5454915836e33ba3c3c915181212642d781a50ae229cc3c3892e8ca319441854915834a24546fd82f313ce24bc4c18263132d27c617580211fa1265e24c830b0c9e1a2c1a988bc922b24bc53984990b5e15c43c3c9bd14be260c0db827d08021d962c08df116e91c4e44b844d115501ee03d81568cff06dc38941a5834a3024335867f1e7e299453b8a95126a26244e0840108b2112c28b85730cbe19a63348dfc8cff1d940d28c090b8a3b44287867f089629f449489b7093206dc13e87868cff3cfc33f47878512190c34789968cff15c42e2865f0d6e1744334867f0d1e24543c3840108b2109c6fe847911e20f940db899b1e2a384c4e1478792421e1c4d94915925226dc3c3c1b718611d962b881a5181217a44bb898d0a2625ec6c684010cbe19a480442539df6041c010828704a51c4e5f388e0834b19ac0d2871314ee291454a8a651312100422c85731b9d1c4e33581a5121e3cfc3b287130ae21e1c48a893d148224823c3c2630896) (q (ReplayFast.packedGroup 6 0xd4425e8c0294d7024c05383f6949304f409c81350b8e1024247847f15aa047c5ff49d3827a04e409a85c7144610e4707848f082226f423f891c8517171c249843708720a2c51185c709261244238840f086e10e45038139027a274c2858a05143f0d545774a078b8e3b42145c5c705163b42502cfaf06e627c60898be28517171c249840f027a050409c89df0a1e171c249840f086e27c42a985550af2282c4bb88a90516015c3218aef0d1e12f42588a6493e3143c2e384930842354a41ac00d1069277e5508aa90226142c55349d397f62ff41b98ad4938b249c2858bf6937b05c408446e58dca255c56f489b913601b4428491d97ae044c56a4625831e081c312483580460d42405c5c30925200e3fe87cd039e20d23ddc4a31c6909460ce825103bd1ebe3a681e501ba029408543a1874208523cdc18702fe200a23cc47913ce05fc4054479830e05f441c424f849e399c6ec43bd878a0ef423c4539878a14e2022c045008e0a723c6c25b0a9d1e2e3c5855312391e2e744858c839300fc0e4475b899235ca3acc5110a3622723a6c1a103c50b5e16b836d2016009415581e28197032c0ac812a8dcb04640898bde8b9319f4265435d8226319a14acd31052a359a122c04f0096316c20d8ce281ef1d3407b82450b921e3c1ae8589013e013400a82d31dee0b3a2f5c589059d0d76210835d0eb215e413e85eb1ea90d76026804b06b91b3621d87aa86bb09fc16042458f1e0d7412285c98f761d6c38244158a361b32122c78f0146027c23387a70096091436486830eb61e6c3c58c990896044c23d435d884e1e9a07bc7a701ee109c3c740f78f1e0d7407b87ba86bb10543b085850f4e1d64025818701fa314c2cd8c5a81ef1d6c07b41d383a6133207bc78f082a027c3d385750146013c026804b137a161c3d7876108ce1d343728187000631746618ce516621e3407b835d021e07b405a85c90dc526f620a809f0b121e9c05182cd0ec2119c0c38cda8ee70bac16f44158f4e10543ad878f0f3610046de8dcf0d7e049c3338dfd16be1d62394c43312f11056027804d0096000c3dd87050b0a160c3ac877308761e3c20a87af0e52073c4de8c70882b013c026841b082a1ebc39481cf1a711db6087876c8baf2d1c2648b628b9300b42e485d6937b104c63745078a26141a4dcc5c7092126d62898f78894f149c25340198ae600624c2c44d0ba1260621b848e92ff044c646497981ce3d524b6c5110a362922359c0750d65053e0328063029d004e175806500ce026404d8ea10025255e08c810d15f91d9e21684350ecd252e177815688af115c24744ed8b0e13b246cc8d9004d129e25381bd09890f6e22f83da9277009c0988fe0927321841c8885c925b216c2178862924f3eec5938fbf15c124961ad8a6e922f112c7da491580ca019c17149138b7a055a483c17305bd240e0108ec4815b02b46098aeb1203044c5f440ad91de02b458448ef821a043c59748ed85823adc15e45fd96d235440f68d308a77032c75185fd0a75236607681311fcd227e2c387650ad91ade35b8b3b1f5233e23dacfb914091ece0d881f08f4b0b043ccc0dd0ad91d9614087988db700e436d46b78eca1ada3ccc283004d1e5e001870e8f0f061c3b8c45107be12023b5cd311a2207ac5b4476583de07a45a3475b8f4e1e6c22c878e8e972db46aa81ed1a691cde6db802701da1042396c07f07710de61f083788d6f348c7d48b5681af035406b856c8cd722ec0e78a848cd3000c3ad82650e1d0bee28d8ee085f30be417d425384920d0c334866b04a519a612483431c3a094c2ef866909321ada129c2490686094c3968a23085629ba396c24908421eca35bc1b71b921554807448587aa0e32129c24904a60d0c2ef8249090a094a335ca21085229b2242c343090919a64b0842912ed177e2168435120112162168485086a281a242c43509322654764895684a738741298a9d0cd2263a129c2490842069417587a10b861e62124c1a505d6094c2e385c10a56069417582530b8e12142fa8b5f05ee04bc190824904e6025c2348f7c890b121470e85df1e7e19ac49e8b9d138d19ae24c866b0f0e1d92335c9b7173a24a22efc98d0bda308a242c1a505d6094c2e385c11c3a121429581a50b8e0bac2ef866b04fe0bdc70c840f02ad19ae0d285df087219ac54e46698cd224fa335c439127e10e4334d011139112160d282eb04a6171c2e0852b090a177e0d2859385d6171c3cc85c0890b069421c898e84a7094c2428e1d0b25121670e8253090a26322c9c59307a21cda2c9c4990cfe0012242c6890d821a2c7bc444192d611344bd43d1836e24f2165c0030e59094e2428a9d04a612147b78e1d0ae2263c6e582cb1faa1a3c34286b70ed611344898f7713a50b2e242898f1b96038c67d4253890a2a74129827f13e2177c17583d105960544097810502c50f4624282d285971214129827f131e177c07180ef081a0d0c19f87bb19f61d2c0db836909f224e448f8d93120d094e2ef8e1d090a0b2c54e8f6f04a615ac13d8411131e038c53f8cfb0c8211343354253834a0bac2ef8e1d090a0b2c7b78571131e29fc6e582cd04a634446fa812f088211a405483d907a23b3c3cb4441891a35fc220815701823c92220cd1101c603bc14781c90c8a00942dc8397088235da165c1a50596) (ReplayFast.packedGroup 6 0x30c1458113022a3c5c5aa428b84b23c5c57d4259823e326a11cc0af0dd61bb40378e710bc218240c4815d02b62c0408f8c8881e703cc02485c7005e103c24980df060e11ac0e48239048e071410682330fb207bc1c38b0c848f00bc01e8eac847302bc017840f009200f406f830708d6056c0c486050bba39fc75681c481e700bc20780490b8e124c24780df06de08e41b280f28393072408f811318f507260e48afc84730dbc095c3cb05ce2922079c12b06de171c24980af060e11ac76883b101e6071473f820d04661784304818902b6381c3ee41c5838a047c1ae4233815e39fc36785e1011618240c4412b8256044c0e4c11516b907165a0811515ed059608f8113190504b6561828c825731ec57e837518f103ce01e84c31d3103ae00f8350819f2c245bb8b7d02b60efc04640cb81ae03c2063cddf1d81012601785c7081e395c247402f8b8e031c08d802f0926123c22d80ac805f031c06f810d019e01242418471025602bc03585c7060e11ac5838b03124e0eec017815d02b22c045798311062a0194062895700e22c141cf81c50bca19941f380030a8a09645874071875a400a017c02f015e062430285dd00e20e6c1cf90031609012621b80c7015e037c017846b060e0434067805b0b8e12441b280eb16162c0c493815f00920f0c0c486050c0617ec2ee808d00de032c57980f315f60b6c580824704722c3c37283cd14f503ce11f820916020c5437240cb9616032c1c9816481d710dc2e3849106ca031c05780df08d60c1c1c980eb02b2062430285fb1d1503ae057850b018e033c017806b1296037c02d85c7060e11ac58e8b171632057c02483270312181c30285ef0bba01bc10280f30b9a03ac0c581ab162607242618ed081e703943fa40cf8232031e06f85c7018e124c21b80cf01e6171c248849308e204ac50240f3818e171c248812b01e62b4a095c50b16be26f2079c0df018e171c249843708d60c1c057815b031218142ee80f315de249c74a84bd09820c6c56c8e7f15bd033e035894b102d031e035894b01be171c06380cf025604b40ac815f143e142c600412d8b8e02bc06f806b1296031c06780290256123c21b8439102a108418383dd08d6062430386050bb2177402c807100de148c7fe412b8226120c22d811f17d1033e095848f15da10dc1b2880f15ca106c569850b15aa0e4c48e8810818f02bc035894b01be171c183846b018e142c35e84390906033c50f8189025a180c5698aed0cf60f0c20d845c825b033c01480490a160dbc057805b060e062430286030bba01bc102811317d60f0c3a1808d05722fb2067c50b06de0d944f88ae4818f0dbc1b280af01be0c1c235828b02b20624301867b018e2b940678c35072630bc1e0831c819f120c08f8c32818f0c1c05780df08d60a2c0ac81890c0a17ec06380cf0257120c22d8a84819f2bb41c98ae7088604b2063c0cf060e02bc06f846b051605640c486030cf618142fd836f04660e4c0898901056a05bc3be8105018e04aa480c15917d62f941e1831c84670dd4241845b1201033e18380af01be11ac1458159031218142fd836f138a033c1198483150a0dd44804a8595d6274e08a8ad2819f2fb4067812b07261df42418aef06ea310a4e2c0df05160dbc035894b08b608cc1c9877d106124762218ae68efb31142218c3c88b7120c0b88411080e0412119c049060e02bc06f846b02b2062430285dd0c06016c2e3848f08720e4c1198aed187600a41df806f08b60232119c049060e02bc0ac81890c06016c1e1808d04661df45718243048e08fc56d8af115ba067426c81e08efb0c1c0578159031218142ee802900de116e10282b8863b110c22d42b984660ae45538a8485733ad418e428b86de0d94057805b0b8e0c1c2358ad517f6010c1ba8bff1806120c600815f07860624301808d123a0ad45fc8aa11511037e3be828b13a60dbc57480df027204f42e389c518060ad40898bd6856b012c0b786df020a0a9c15a82b105720bf400d800d00461e9414384b906a1287e0af815b17d5271609a813d0e8705ac285836f02262fb40998ed1001a008c1d887428efb0a2c4e98ae901be04d409c813d0b8e2b5435e8439138a0c443be836f143d2ba606f81350272274c1b7828b0b8e103c24783cb15d20b9c1928b1b01a6398a598c03d06a214ac0128ec1044d2c6e72789de95d30c4c52440df8b8e037c544c2e7063d1af6247847f08210f1e1e383f681bf04d44e9836f0516171c544848f0872103c1b286bd15d20c6418d8a7b076202a405381330042003401180df06a20b74293820295d3171c54244ff82262fb2155c2cf09fe0a841558aa989a615b235ec13906de04f4035830718022b545cd8bfb02be0f0c0218c0300ae2a845538bf50d7a3a5c5f74aa786aa0c6a550c239048608fc5fa8bf117e6030c7c6831a9513171c14589d306de0f2c53d8a8585ce0c82540c351004603c253dc319149317041d88ea493a7274c207803d026a1f545244a7584860232524c03d149129c61be8364949304e409a80f101a2277e4ef811f022a2bca4efcb1b0226312a4e9c5c71da20a2c5248411086e108409e813913a629c44ef83b1027a04e409a891d14d604ca4efc3b10a1e04f40a08139001a008c1a884bb123a037c2b6857513be354a538c3b10a1629ac082800d0046))) (q (ReplayFast.packedGroup 6 0x20de2bd89a4901320244f2817d106d135606d84d48d6716044e446ab8a3a1aaa141c283140908ce226823284a70bbc3594249895e094a00fc4af0491004e00f801287b303041ec493b85d624ea30cc5731d9514ee2c1861882c3058429d43fd8a420ff2477c11111dd004e00580128fc7114476d43cf8a261f8a1b2c3cf06ca0ee218bc03b1c190c4e18983170b812e6621c85c309152e5e07780ed01f52e5612a81e4901305fc0c388088ef711443bd4b7d87ba153a5bcc6ed0349261e07e898696ab160c39e8fa31f8a095c20e4b4580ea031259cce7507192cc60498466963b33b42d18cd6947b146c51e4b1b83ba069a58cc3dd0872202a58bc4390821037621c810501a203742084b138b8e0bbc779895296173c342c64b0580ae0dea3a4c5291dad19b621687488bef17dc3364b0189e61cfa57dca9b0a5e2a721e6c3cd07f52bce03684551b8608522f9c0fd0be52bc612881e504aa0b72574cbd51de12b9e5ea8f1495cb12f427e4ae3887237ca570c2651aa92b7e30d81f295bb06d42b98e0895ab14840db868b0c7e37c2569c1b510952aa62288d5c87170e2c1f944ad802212b46ff8f7e86730ce46f44aa782a600d40a84aa18ba2155c2584a898a3e145454a4a85806a020a2f9c0e7024217cc7a04a7b929a260c4bb8edd12f527160da89c5051d29265248a7b164a07ac65e4a7b83de07a45914a49996e2c840f68cb4947b0f8c2a44a1f9a8634840f58b8e940b2d7c2fa82f701b23ca416249f18aae37224efc2f102a127167a284b4930f164409085d50d9125f628c82a48413015c5b6401180460044078420784122f245df82071789255e6408c29021e2d9a0b1c16312ae2f8408e8afe92af045c0888ae0857f158c2b582be92a7171c177831e9293161428582be902b14a41fb412b82562052495c27d12f124762888ff0920f14bc2a4490183de0dea475c0c101011cb6294872c857b15a42b082bc919f0bbc1904209841235141058d0a841308341048d02910f14bc46541a1834207823ccc4dd155118ee7c9820289cb1384272856c87070e0c09c44d582de042a05bc0db0f31016605b8058847318ec184815d0471133e26a84ce90d33c4477c8f9e8117022c5cc481599b22c9c08b8c52901f045c08e811f17b11f661748def02d60b72017cbc9005e2b423e2cf8f16651ece3d9818702fe1f123d9c88702fa1f3232dc859108e222223dc1870cb611ea3c9c51512a51b8622886e08ef70f8c24045e381ce178a3bcc7930ef6112c3bc4793889a11443c947a58b120b4a3bec43708211dbe2de8f348e87018c03385bb0b7a08ba376c5291ba51bae28e8dd48b1f00a42c746e5972a2fba09dcbad194604ec6024461813a026421c84608d9f149c6f646bd84fe245233dc06700ca09fc6f7466582762eba0c1c453030507562b281d48c73027404c84668c6f09dc1134623813a026c2a0428d9fae0a32305c5af0a2a115432f46078a263d9a302cd371369180e2db82a48bf720c42298a728bdf08bc2f2c0bf010517762d785111aa5173e3b7855b096906460c68191051117362bd8f2b16e911c6431897d0366236a22eca3d1a2a24aa222ce1f11450f1e2ad828887570eac06083c687cf386c25843ad871a0eb41ecc3b31d850f0e24b8ca88783144c60f43bf82e6123a1d6c0c107190e7e2c382c486bb127c2978ecc864f38e43d940198b5e126400c42c1857a0b040b787a502090ae60d082b8863b07fc6f74311801e3a4215cc255055e077a15ac03501110aae01a802701da0222152c1b50f1509a629384c4848305b4483423d847a3ecc5a1423d847a07b40f58d0a847b34040f78d2a8373090411e82351a5902d605a8235031e00b410381ef04d218dc0dc428b8b7e054a12cc025003a005c00782eb12bd091e01b8ede8467100422240cf87b238b2045c2330116033a119c13d019d056e09e8137174904e61e4836a81e7344c6aa81e91a69037e5cb8bf10272301a067cbb1026e2e9a045c13b194d01c64618869036e214a028c1b10366261a024cf9b0a9d00c60188949036223aa018c1b50366233a017c1ed178100062e3830708d602bc06f802f081e1034249848f009204ac07982ef0b8201c400081c500620c540e48e7f0da608cc2f081ef0c1206240ad8b0d15f20e1c25e84fd054a09547c38583055500c6057802f081e012406f80f30b8e0bbc2e0848f00e200040e2803109260ec409583cb060e11ac1908a7b068e0e1c028852b040a01bc2f08609031205740ad8b0080a3044c12c40018b8e0bbc26180010642087c0e14001898604ac2e38493015e0c1c23583151c4207240288205043200040c4808b02b6033c014811f0b1e05960f68c70819f0ec40358b0d070e2cc2000c219040a072405786050bba00040378235046e00a45a2405189860ec429540018c16173c30285dd0c06072426183b1015e01ac02d8205043201bc134800100a22cc41c3837d019e045458640f3805e103c02480df060e11ac07982051bda149c0b286a9038908e60c486090c710596057803100de176c2f086230c120624045815d02b2056c4ef8f0102ca047c63b82db1911059658082db15f503ce017840f009203cc12381c4825705947e040f381e6171c017840f091e124c095838708d60c1c06f802f081e171c249848f009203cc01882390416) (q (ReplayFast.packedGroup 6 0x10cc7b8466d8ade174471e86850aa615e42bd84b11355185673b89b88b97252c0698f5c894310dc201c2cf0e6d0a7621b8bfd0cd90636072818c83af115441d418d8c8e03f4337829d031a090c0eb86150b961284201855e97ff16ec2de822897fb041c71b8407082128ce36f831e903b207422a8a328f9719943e3844d0f95199622a844f1129056e21689aa81bf037c0ad866519492fee5fd845308aa26825f1cbe3112e114c3e345178a2e2a525fdc7f708a21ff2509c5af138d27ee178813102a1267e509845113f520b622a844f133d2076416844d103928ce2278a328db7124c36d894a97f3185c4e041e19e52078201dc0370076055a5f7c34117dd2fde2e38dd097eb02a41b6424b8b5e232a0f0c1e1049608a25f8c09501520fe25f7c4a3069e2e8a5f2c34b07e50f3675f83cc975f025c59c40c5811203122f1c33d0e3512b622a85e2857f0afc0d040cb895a032a5d3c45113052e8e3728734972f2a245224b8786020c0c055473b8ace1cec208422d84522f941164b5d807a10425adc43514152bce0b980aa8a47148c5794b4b8a3626124fbc50b058913b60ee84ec8dc3146c37042ff85fe02aa406c9f7101a204259fc25b00912c961678d8096430bc403f81529627288c585ca1913f3258428c82a511251dde2e388ce8e6f3cec39b870a88931ddc1624147828e11222f9c17f084e17ca4fbc44f08aa27da406c44d1019204e409845508a627e2409c81308a22032555c0951d7107160e28a0d1972045c6264a49836206cc4ad4a0d838a2c82504cebd063d265e2a28b6e930f0d444afc03902ad11f622c847c9277112c4fb48d99e82038c77a489f885a27d2004c58100111eae509844b14191e9e3c5899713191e9601c8350870f0bc41c347979cfa08a23c7c50b02a11d9677d81508ec305ac2398491076a0a2a18bc16b02a1021e05f80868007000c18b473b80062e5a39bc003162503ee00180fa8e6b000c44f44a580061292155c00305551c96001895e8e43000c49d471f8006236217cc00305f11c6e0018736850f000c143471580061d92388c0031f991c3e0018f1a8e0b000c55540ff800603fa37dc0031cd902ae00180aa804f000c01346e5800636da34bc69f0d2d1a8e3518c908d5705f418746a39926168c63f46698e920922239ca6b0921107e29487f2870f14a403f822e859716bc5104293975e2822137c1dd0e6909162c58f0b0dc902de05b81048393127c3514165885a261a07bcd6f1a6213246c140a38b8e0bbc192400380061eaa050c5151e71027e68f8b8703d634fa001c00301ed013e5938b6b08e62d9a026cb4b167e07a45ad404b8b8e005e21b83870925000e00180a3013e10dc234870a802b15ec024400981fa09f420f400397de1aac7228003009609140048b4116163eac5ae4009801209140f68fab0df500260258d608007005c0018009038e1aac00a8bee8097000c3558bef0096005c026804f174e0a4a026cfab048a013402580919492072408f8115038a07a457c404f9d82005627b82d2800703dc7d5824500061d84027804b002a02441328afd1a662d62048c245002a36443b04015812209145f78015002e02840b2810f0cd21bec6128e5d1d822fc41694165809a012c0b28c7a814309143b08265022e047c0258c50812309143b080a10122012c13782cb04be07245928c51022e333237dc245009a1bec08b8d0903d634a237dc04d00963194373c1eb18d91b3665d8b3303d63312355c04d048a0284048827717de1d84025826505a61f1436681c88a8314bc35545078a4e374a122c0030e1e03dc3d28245087a1c92122c5070006091438f87a50e4a13d438745078a82141a2a4c0fd18b51506050804f009a13ac05185408a0f1c7c122c2450142131c0518543009a012c5d185070a9231d42648ca08a93105c3c74507809e012c5bd8117191d09163d282450e490a4e025880f15ea044456b42458f2e2fdc5f787610b3e1c6c24b82930df6141c37686e707de05f43d387050e2a109c12242938142024413b8bf50c9e1a2c14945078e222fdc38d87210a3215c42d7852f17ce1ab42a4873b073a141a5fbc3470f2d2fd63b0804b04c607241b047a58f4a2fba585c04d03de07a45a645778aee2c2a1e3c68b0c7e0f1c1a94b0b8a2214bc58549858b6226125f9c2f100fe14a41184bf185e2149c3d04bef8f56012c095843701ed0a5614a8c829747013c0268d40920f1444483416983de2d3206cc0d91df605a477b4ab995723b82372c51b1ebd0c5e06b840d062d1b6636c829c8a0f26d4772850688e31174238413b8dca04ec09e813717452fb67f6898297d72f3409e8cdc9757016c0308baa86130c246aa4bc385d20b72446c05f00b601845e147bf84ca098c3df485390a6098c4464be99d5e02a45d84be78d1626d21aec57706b92f9601b81c697c711446454b31812e2cc25f0cb610a8a2e125efc11719e52f6608b8cc097af024c05383fa97ab19fc4358bc9836606d4470475b9b0e1d6c69a4bc5807e39e25d8c0c307f52ebe3da842714292a4e71c81f694131ed4504843114b90f0663489330a2e2a4a1dec571078108ee11d83bd0c692eb61f1854e8ebf15bc3af40eb801603aa5d3c80f0236274a5d2c51113192e7e00d80f0973b144c1524b9b8a322b72502cc170eda317a4f2c5191131) (ReplayFast.packedGroup 6 0x1f6a498ccbb18d6044c5a149258896114444a490b885a296a2afc51d0a3621221dcc4990abd0a1e14383b88c1b144430648f7924a288a242c485167123d61f283e1103523667d78f9c89ff061c27f48bb8aa6206227fc17d0fc10b8e217890c82d70b740b582e2827713fc09d8aee914b2dcc66f81191859222e0548a9e8967125c2658eef09651fde3fb8a868bdf17bc114476d9b5a1db243fc51b0a32290a423c5c30b5120ce2348490905b113c2298a30903315c46d848059c9629da400c52f15211fee5b68cdd0226321a3fbca7908b229a23f8c42d0866289a3f7ce6b17611aae35589928fd7124c247875381860f2c1fb40df81be1d4a3f2cc8503d6327a3efc44316fd13fe502811909fd1f3e1f283e1112d1f1621a843111751d860b987608edb27fc1f18a1482771db458640df827607ac06f46ab87c62662149c2930f6a1aaa3dfc4c917150536678814d17111cc671f8f03064105a60b48fcb168207b468441699a5205a467f472d8796123a392c7c5000200ba386c0c31d751c165f08b8e8a0b36ac6a585051b3d1ba60008cdc8d5710c42158a5c8cdb0774160466796661cc45974635944a113c40c462988a231f2313c42d14c9185e21689d685330a6422a89628c0b181422a844d0fbd18163ed844f12150b4616889cf089e20022ecc44f089a206a29bceff01f61cd226ec51b1345133625381bd03fe13740d34489905a1fdc22687fa88eb163436086c30d162a821afc06700c63032168c455089a201214cc7eb089a1fba0e8c4010e49056e288865e824714440fd402b8b5e3d2a00fc01f0056048c21689ae8247007c015857b084216245fe858d0d8218fc21082cd131a3d0407181628057007c015842d086a048c1a389948247007c015842d086a16bc0ad89950a260d0c4ce866d089a269a02cc6e50ad62a8c0ff81cd05322f0a015c01f0af61634361802b06960d1c21a842d0ade280c5a589f48057007c21a842d0b122c4c1a1857b0b1a1b0c2b78c2314522d2c528401f8056271c00f802b0af6162c360863f03a2263200fc57b0b161b0431f80590056263400f834b02461b2c32b86c30b120b442b7891106be22744c288b0803f048c2bd858b0d8218fc015898d003e23047b28930824700ac091898c853b146446041238af6162c360863f0b120b447a080e305e220ca02cc02b111615ec2c586c70cba01641a5834713a20a744e54059911615ec2c586c10c7e27a44c68045836a2dd2015c511008a00ac02c834b134901660228059005621f480383e1068e266a022c02b0246253402289c082471644360868b136a21d202cc02b1321011624c8513036a0012015c02b00b2048c2bd858b0d96195c360863f008a099435587f51eca1f92022c57b0b161b2c32b86c10c7e01147a1817d06c2210a022c57b0b1615bc3df87c10dd215dc02287c8824700ac02c858905a215ec2c586cb0cae1b0431f847504ca1aac3fa827d1e823e9c718811915fe048c084810701b61f6223ac63f0fa63d0c435439d82fe23da1aec26111e900ae2c482d10af6162c360863f0d96195c015805906ba0d7c2889007068e25841f0834b12d50d7e1328f411f4e038c086811906be09c45ab435f88ea277a1aec86b0ade15ec2c5802b06960d1c363865d0e56224c45088a906f2011202cc02b0af6162c35f86c70d36016432e834b068e27344ea829d80ae0f841bd40598af61c3442c834710fe220c0c6861680570d7c02c802b06ba15ec2c586cb0cae1b0431f829d04ca1aac41d429d8f9e3d0c432405980560e741af857b0b161b2c32b86c10c7e1624168829d0686140c02c8c8701fa22944b88ae111b209c214ec5110b120b4417588c5200e0a7413e8f411f4e038c718811902a211d677d8afe853b259c1f08971053a256a1cec02b06be0d76444858905a2276414e835c86bf15ec302430f8712140a015c58905a200ac281843f1b010c2623a8fa6805700ac184857b0b161b2c32b86c10d1609941878187136a2a0a015c30906de30142bd858b0ade1c744528865005601121aecb0b0a060822184c3090af6162c360868b06ba1afc3338c0513b23fec4ee435d93c61c644a743098af6162c360868b136a222213ac107124d099e382872c83f7114c2fc41d3908e196c0d988d083a33d0c41f418587ca241a0bdc489073a241a0b2c1850c69048e08381091df61b7c06d8021014a18ea02cc1091df61b7c71b80a5012635a466e89df04ea0c22015c0fd1b721b242ea86c70ba61a6c2bd849f03a60d7c2a0835d0a5e15dc48384cd04ce011c0e8862903f605ec31381650246176401580588a6b05f43f8435f893e14d41af84ca83a7127c29b81d295471b940ff8f968c2f15bc30b8ac6808b1b0431f86bf16ea01147a04617808a185a403c80702fa2a8c4f1460b8ae6182a359c5790d6516ce2a885b286bb14441ae4ba98b8e124a137c4ab04dd135602e8baa85630ac426a4b558b5e2ea24a4c2c712912a862b88aa08033144c00c49f189e62d522d9c5b313e124ae2bd892a847302e411c42ab80c60aaa392c57317b507267ef8724831b15f40e440458066191c13e80450b5e0632419c1511df6249a403c807030e20ca3f8c1870fe130162c88be797ce1b024b1c44f12c5300e206856c980320ec2278a768bf717ec225844f107101de03b81568cdf))))) (q (q (q (ReplayFast.packedGroup 6 0xa662df8324850324442fc8f4f0df1072600a80d9020503e61408b1a81b3161c13f82f70bea2d7c07c80d9073d040e0e48589002a0a641f98501017a0d0421f83691b52040c0a5429985ee1dda0e4c0150b1207242c48501122208ec1f988fb04a710fc122ce17020508ee17380150b8e0bdc19041c9839215842808268839317d40ff852705ce0bdc13f81e10891016621a889e8057149c177802a802b00542b78aad134a16343618b4b136d00ae6e9874306820d3c0c081ff04520c4c0e44015805600542bd856f0b1a1b04389805883031c6c013840f13f501663ac824b0cbd005600a80590842007c2f5873680b301642938ded003d01662bd802b1222162c361856f10a500ae0c0802b068e23fc2bd8f3f1b1638f2015c0150056007c0c081a5065e15ec2c586bf0c8e162413e85070e86149c129834706820d3c1f9871100b208ec25c85010ada136c26784cd07b60be4390423b8e8609a425280ed13f5060600a801f05de00ac13e857b0b12171c167831f0e6e0bcc210858b11aa141c35f8647181e0a6a015c96b0af6005400f802b0302263417783470b1a1b0432c85270a2223745d3823a805715ec122896b174e00aa122c015003e26342c484a1059e1cdc21081fb8a2225ac470881112c106062938bf6805700ac4c641798a22137200ac347002901ae28d8bac802b0a640358daf00d60a642b7857b0b1a1b0400a88ff02f210bc16588130cbd05e62bd858d0d8215bc416881a802b005414c851b0c5215ec2c686c10cb2149c00f82ed04760f841658e3c80d70054293801f05da0d3c2f7825105320fcc0bc85910d8e197403581811342264c17d85111345060603585910d8e197400a8527003e0bb41a785ef04a20a641f981fb02f2060412282e305f70f941bd81bb03de07b467e4245848a14444fe42458b221b0431f8b750d8e197429383f307ca0dec0f781eb1a5e0c6c69341818af601ac14c8a3b103e1772035c5910d82196400a8527003e0bb414c824517f6060428d88fb0b221b1c2e986c10cb20f7c3c6806a830326641f08180848b146c0fd8299048a0b8e16588131ec109160fd85910d82146c363865d0c7e05e42bd8b7507c2240402441fb803e00541768299189207ec4a18947128236ec21783df0d82196429381818a3606020fdc29912de15ec2c686c70cba0a640bc81fb0fd223d458241fb853207ec2bd858d0d921a0c6248ff502fe120211dcb3f00d507ee2bd858d0532312400a801f05da259436086590a4e1f6c46e81818376096c035c23100d60e9a0bcc01503f608ec1028299003e0c1c171842f0f9e164412286c70d9221bc38387c30e06174c341851b0ee22aa451e854f02f206041e28ec685c72f8c16588910a361f12122c57b0b1a1b1c2e981fb0476091412d875905c6183c44842e38af6163436385d3175909162bd81fb04fa0a6400a823b0a4e007c176823100d61d6412287290f8d09162bd858d0d8219645f188fb0f9e0e9a11dc2990f9a21cc44b857b0b1a1b0430588b883f70a645f18015040a007c183892d10c61bfc380885b0f82215c42e85910af61b24341877102f206042c886c90d060f7c28d81bb0476091200ac29903f621b412d856f002a10bc165881305c6264c35582fa85c710bc40982cb05c63cf200ac29907e6157c0fd886d010e096c00a85b511d226843fe899903620f840368bbc8b6b15ec2c686c10c7e3d9479787e0802b23943ed894711ba00520fdc29912221aec2af882f07e616d40fd46bb905e157c14c851d0d7523562bd8f531ec920be14c882e8d77164435d88d490db157c14c886d1222236c0fd89050fc31f8421782cb10263cf447147e18fc223a448684551e7a16c449149058b1209840d882cf1a0907ee1f985910d8218fc46a890511f60f9456081fb0bf124163f088e9120a243422a8f6107c22b0246dc3f30ade312441788e511ba2ae413088d3085e236a46ec3e11fea2562436c29907e6157c21085910d8218fc436891111aa16d646e84210b221b0431f88d511f60f9449785b503f72fec2bd81fa925f10842c485f9059e2aea46ec299125d23560d88f6517f61862436c421105f23746248fe490230f847fe47db8a3625923e2c5f91e7a21cc217886c8abf0a642af8be30b120b3c3ed87c505963cf443647db8abe0fcc5f185f911f61f3c55d46e98dd22f322f4cd1116d207bc6a84299868e007c2e3829909130bb47a642998532244479f881111a90a6600f86cf05321f6c2c886c30ade20bc2fc860509122b1c0d8885285331f6c2f482990bf123fe288851b13fa10bc51d482f8b6215442ac85af12f220ba46ac8d51e7a23fc214899291ff3cf44ce48119e7e204479e899b085223fa408c455089a204247fcf3d136523964b2842f12a9235631a8429101920464088429104120b651a882d0cbd1f6e28d851d11aa1f6c49588e485c7146c28e82e311fd25be4b7842f1fe525be4b7842912b123ee16588130bf102ae0b680aa90a722844c288b283b73ca40ed8796889311247c946379e523fda14ec8fb10a5026e288829c811f019c031808f013618da4cacbf11d5d064e0c9849292e3085c3bb496781ea2d240f48b5891f7099447d496384a231c2492c32b119d1c4e492871291f7098447d495b8a3627924a7c499093e22fa1d2c485074907ee0fd8d5308a2) (q (ReplayFast.packedGroup 6 0x27f230ccd3d1abe07b45c040ad815a05a2307c3cb15e517e614880fd0bf2168c305858b1c6e2ddc67181191865182e1b78e168bf30dbc70b858b1c6e339c61b811916f5162e64785a319190b8e0078eaa80e3162c171405180a201c20e0c03b038117be07786e480a317bc0288dcb11bd17be4618051126517762b785dc8bdb160c7d645dd8b72305471e45d997521c2c5358e688b6b128c27985831f32107405482571bd21cf22d9c14b143d162e17384ce864f09840e783271ec9133e13f863703c1106e209841b19350b36267888904c223e214fc29f059906fe0df81bd004d157e164858505a5074e0e9865b12a206c447c45478b8a233a1edc6bd07b514e65b28b6b08862c52289c80514c9121e08a8117166509061208468852f15cc0d88296848f15cc14b4037806e121c12382251bad105e0b880b683d306a407ac34b002902b628980ad01ea07a44b3841715f103d659e841715ed02b607a81ef03da318a020c0ad101e14dc47780408a6f203c4e98ad68a27144c20b8c650dce2bf2048c09102d114ce802841086bb0d74425826311050d76132835c8a6302a4733452390e603f4451451392ce341a284cc11165a043c62c44ef8b0a211a26ece931add05ee1a5817a874b10dc1d243f58ac60fd21e1c5710785133e1328263109d12ee6768cf70a8a333a254c35b00da2f4207cc1ff01f1129621d8e0e893b0d3c372447d8b6211f2224c5850891126e34b85088903127c5aa447582fa208a239c57310c911262e18f6287a30f444c642bf8b0a0afc15d442f85861e3a20cc27f05ee25245af42998b760a621fac5670ad60b021f6c34d0e3d0f9e24b815e830b061433e818c87bf23dc54d43c3877a37941e1898d036e24da1edc27f0a6d074e25781d2878b0774476437b813a37a2171c2f707e9097600f800584ba00141bd852917ee001412e837b05c61b0434582ef1e763bd403d80e301da0cfc4da8027131a13bc0d481ff070d0e9e1d88bf686f70dec2e3825d0cd2001203dc0ef00f50dee17183798d821a2c4da837913190b8e2c8866f0b19001600281a905c60dec1d38519106e37221d3c51f155a37221bdc5530ab6389a171c005035214642f682e2865f009436240cd9c9e03340a8416d82da11ca12ec25d003d0a061f684370925097612e85130626308c2bd8d5b089e1ffa12ec25d065e14a441f8a07151614642298280865f0cbc4c643799c8224f2197c32f0cfe1732197ce4111e10976197851904ba250c2bd81d703520b8e6e48499131909760eb81a90a3e1e2c28f81d703520dec17141d783ae00541bc8a4483af0de400a81d7002a0de428d883b1312039c12e437986f207ee28c81fb12d50de61bc8455107e2ca4611437b88aa1fd21bcc51f062715bc23a85530aa232a2141c06d17410a06556847484bb1d7c2a88559170507262088b5d150103e625580f88377112c2ec41658a361b520afc57107cd051e227814681d3171c36d40e58b761d82003c2610a4500161898281040a00540e48379000a22845ce8a4a800b2a2418380050e561c9c45e88cb08660f8c2c881bb0d8e1b242e98683147a10643bd85330a62057c0b24005836a001424c8fd51b921a442bc86631ab61a6452f4005836a2f743018a8b0f6e1ee41f185470506164400281bb01ca03a436385530936127412e85d31bee001c51e864d0a710de6522900d1506315454484a8839307241bc88cb115215e46114379862625f40e4432f8a320a9445087d3119611541de41c98502072400a8a451512403440e87891c7907ee15288a08393171c2c48f8505f21284197822103f60722197c77701460bdc1674313802a262417dc98d0c96308a17cc5c71f0a0bdc4b885f485073ac44854281802a0a04141890f1c820a9442a4283802a0a04487886b12d62f24141898308a20b8e2d988bb1c790a0e470886b002a0a0448782830d1e1a2c36386ad05c6258421b8ba907ba4002171c4350d110a0e4358bc9096d0a0600a890f1312231449a81b105022a0c62a82e285030054487893513122314140843717520f7413080490a9e155414186ac8503291449a890f05022862171c4330c310a0e31f8f9e850310d4408408f84c20852015c1b710a100562c48015005605ec140808f069e0d0438a858709460b4c3368bee85030d1c117801502f6161c2c4802b05a6128c13f82c103ba2fbc79f8013050105ee1a3817a8477394c247417b8ade35642c686c10d8e1b0c34f865d0d36174c11782830bba05ec11d428394da288454c8379149505ee0bd8b4b14f1078613f89f705bd076e0ed81e084a71cb4249423b945e291c0c68a00845f10b45ad410381ea259c59e402b868e00ac21081030f6a07265d487530e15040e015823b0f69019e2088b5d0fa900ae033802b00ce069436781031cd61c344dc8e77039107ee207894a810f26340fd886a80cf040c00a808704a609b4761852705da08bc03384a3069e0b8a129c01501b2021a0e4ce5f08d1021e08180150b12021c29382ed04da1404761834f04d208bc2b0806705061292043c589010e0fcc48888fb0a02094a043c1c90206021c2c485010dd107262e3810306323cb438684930b8216242808015069e0d04207840909761c542b682ad0275040e00a81030946072429382ed045208c47a4803905c70d0414dc1ff1745) (ReplayFast.packedGroup 6 0x73c0718e0f0236078c010828d820e010208dcb4d02362c8a0fac94501ce1fe20a1ca0b00ae0ad4214842d1c1e050c0fa82e303c60a340e787f9135210c40bf8b2e851b0b8c5058b51169a16647e7843101ae2cdc4c1834b088907d602b8aeb15de10c42cc89a9039e2b6c3d78040828725dc5058057056a10a470781430ff2073c13e828d036a06c441286cf0fb9050e50580571c1e050c0fa860b11cd07d670789af06420a3c321868f1faa07d2190ce0f036a07d636789aa8287383c2168a0b00ae0ad40e7827d1e86050c14686430362187c0fa825b0b8a0c841768920856b282c4b98429104e383c2af805701ce0ad42088aeb200a14da15ac9730852383c4d68a2b0d22298402b85c5007a03c42448a2b12e6209c15a891b120606c40368aca8abf10a470789ad12e6209c7a186430d1e25cc1a5841f14c21d4448d44298852157c2ec84f514d117662af85c50b4a160c53444298abe17147078a0b085216942c18973135a176413e80570d56246a214c4290c2e17145bc46178b2610a62e284290e16094c3f58e2b0a8d10a62af861709e60fcc50582ef1c1e030402b86271306295c51383e117022c1c08884291351189e21883e51701185e1f98a0b1456296402b83e10c2d17662e286ed048a17641f9461788622e02305c1b1051e190c30f8cee8bbf2e54492455f8abe25dc7078921064e26ca2e9c23d172a151a2afc9771c1e085429389b314ca29b424b83531dde15fa239c2ef1c1e054477d804088ab03f41ad842b0c16323471b8c3288670ec41f9442d880a04aa214c27d025910167078bfc8807391c11343a18abe37e2117c939131906fe2b8847280b306fc313822f00b20ef2117c42d14d906fe1a3822e80b306fc02c844d085a28ba0dfc343045d0166210843308aa162402c8403003d016602c8d5b184610b45294059886611542148059085a294202ccd5b0b1a1b1c2e986c10c5a0d1c3b38059084203d40d481bf16ba0d0426184c10e362fdc25383a10bbd06fe3b3805901ea06a42028407037e177c10083a18b6e185c44283a11b6910a61a1834b143210a45284455885a11542278a5488ab11543f686030f911156335845510422094226834b0c69115622a844f144a0d2c528466b885219ac4068347103919ae1a58c0088671ed4219842d149e11341a187f08ca71164418463783de343225dc7b3097518ce4248263110118c6130823489ff3f8c426430f861e313a1cecb3517be318211ac4ff073a1f5a0c7c235031e3c1a2fcc5831c2117be2b88dea808b125c02281b51e8d173e1b087ba8b6b1a2c0da85ce8a430d2c27e40d7807a00440788d170972035a28ac8a1089a22ca276c5851bf113362798df88957216443382c706b617e442b43a7889a0e9a120c28504810a8e218878681b7036c1514453895613b214dc67b05350e9e28a8fbc85f30a8431b42d98a3a3b62139c4511e61090625584cc81bb10e42e1848f09263a7c5358b7719c603744bf420185ee17d417c87771ef6080475a861504e502c63858e0f137a0104058856b0e162ea41e582ef048102c617787a101de03b439b85990e162ea41e585c7074e005c57287eb016203fc16c8546828b039c229814486c30d042da421585de3bb2109c4390e162ea41e582ef140e02c40978e6882ab19ac4dd40a1893e02820a1cb9516462d3408d811515b6393c57c41418bde055209fc5151e6d04f609f8521036e098c10a857302820a3c09e814304250506322863f0b72193c0a08360827f06dc29085730c5e18cc3188e010ca60a3c14483610ab204fc2dc46bf9ff2078235ec13b054e229235dc5311c8e030c75786fb192d1ad62988ea48d5709840d88a931f3d04b628c81b50259155e4e2855717351a6661485a3187d1a5e0da826503ee0f1c30d46918a3e06d456180448d1318fc0224683931a1a0c4da89888d07263434586ad202e152a115cba917ee08ac3bb467f9daa3fea074c0e90349192e279864a8ba314642b885d089971b7c19042a38546041a0f5cbbf178207ac568449b893e145424d84ca85cb2e1c172467d8062215c42281b710e90ed65ea88c5126a06c44c442b7856e0682060ce370ec902c60a98aa701820ed2057c0af0162333a01ac03501a60524078466f839e19722ebcc1b184207ac57645799ce6270a0f6cb6f03da355a1e8c5d716dd0e2628c81b515ba15647e4430f97b22c8a0e9c3811c2d06ce13881c30cfa0c3c0d981d31c8219bc131826110b1074e33e830f0a3206cc0e981c304e20b4c68282650f1623420e9c78b108506ce33e81d30366098c132830f07121b0434589b507a10e262c68579109506ce1c4830f0cfa06cc7208ad2871319f413886830cfe09c416983891aa919fe13885030cfd1a0e169842d1aa106ce42f81b311ad0c3e13882cd061e0b4c665430f861e0b3413882d3023e2d5a33fc2d31aa90c3e166827105a635541878d508cfb09c40e1829d00a219be1698d048cdb35945c781ef1a410a662df85bb14120a621dac3b5102a3b7a331cb7907e5197665f8b47023e34c408c840f1839196e0d886c10d9618fc147825f0cae188432d461d8362097c35686af0d6a18fc30e8657051e196e0fb81191c91193632786ad1c45192e2c185a48c8f0f9448b408f8a3a3d940d886430c62023a038c2f71e5201c2314c5110a36))) (q (ReplayFast.packedGroup 6 0xac140802b0b8a094c01585c5091e02d4058800d1c1e1714216802b00de020c72c800907620c6c0568469014a077c1718040816b00ac2e28492816300ac2e2849300560fa474940838b2600aa037c9bd091d0156128832b045100ae1a5802b00aa00347078e3706860024354841f038a06c401886f51211010e04a8e5480571714177802b02ae0edc6e8402b805609f4707800d05de03041a5834300121bd40718009025a2862015c0e30b8a0bbc1a5834300120034707802b1b82070c70e803116820a3c321868f00ae12dc50c402b8856109c4cc402981fa1f94584400990d6383c00685c5001210ac4498e1300860d1c0df802903ce09f43e980e71e82190c31e868f005622fc45788c70b6210041dc402b801a00242158893068e1714709806f115a23044a7802a80df003424b802b136a22c2015c5b103a10026014800d0b8a383c01582ed00aa038c71b80111b8201bc1ff8f4d072e020c058887d08ae0022041c857045e3f6a037c055005617141768dc1005200440068e0f1c6e01bc42b80fd045e0e5c351406f80aa01bc1a385c5010600ac1768dc10cca383c071895b04962dc443e40b1810606fc02a802b0b8a0bb46e080e3001a383c058887110de21cc2d8817f0dc101be02a802b0b8a0bb46e080e301060034707806f016221cc42b887110de11642b985b102c902c605885f3117902c607e8861130605fc7fd85f7024101be2e2802b05da370401486cf03910156707802c8057383c015802d8a660102015c083005210b400685c51c1e0c1c0718e3705c6004435380b101ba160407e8c670056224c0168b09098e015405a88430dfa213c13e85f31e8211740d7806e816b17141838e0f085a00340418e3700520b8c00886a70162037407e8c6701c600ac449802d16120154263858118b605fc05a847110ca1c7413e8f41035601be03786d8816b020c62d817f112601547078307036e06b4380898300de31c41288e3f18ee02d463d406f885a224c041800d0b8a316c12981771bd2162c1ab81cb06b2090c63d8315191100ae17186a71c6e03f463380110162384c037802b10cd01be71b80fd05c6384c0f18c710d4e319c00880b101c601bc08888430be6005c22e411185c61a9c07e8c67022217cc22e81b707de22640c982828223004470982e30d4e319c088858b099232743248e251d4e2e841068c7a822337741c28c9909162fb206ece0f10ae038c01485c5001a020c71b82e3002202c433e828f0c861a3c43a8fd510f102c6071864b068e0d2c4498369055602c44378845095221da058c0fd08aa226c5d040838fa600a623980e30106383c00682ef018200a421588930b8a384c2138dd10a1e02c44338877116e09f41f7851502221902058c1e70b8a020c707800d05de03046e880290856224c7098043068e109c05889830222037420088aa81bb22d428780dc82232abc08f8aa481bb09f41f340b185de3cd40418e0f018200a4058808d961a047c62f4083801a00a42138e0f01fa045c08a85230e1202c45994029801a171470780830052192c1a388931ba2141c07480e3011a03f443b887906b6061406e8872811b12f4037cc9b1c6e310a021c57d0b0221da014ce0f17fa079c041802910ba09f444c800d0b0207d4558895b113a12640af8401112900b622a84ab005700ac45f40299c1e2ff40fa8135085a383c1838c5b00520c5463d80b9005a01bc6338043042a086c3128c7680df0c1c707842d03ea0c5463d8205026a1ac46388b09042a08dc112811080872e8463d81a90da6258c113402d83ea070c1da8c66805307d42a380291cc2010c0418e6b0186070c6338041042a00b442a40438386319c5d48c9507c611c2016c6fb1ee631dc0a4820b174100a60fa8547005a319c014820518b632240ae8ab1037e04d41838b09008602cc10a8221042e2e8463b805b00de08fc19985db0bc20234304838f082a0622016c5c5043e3742014cb09005a00a4633821d174107d600680fd03cf383c43e41118b1e2e82041c5c516f20fbc109408185de1714746400d915200342e285830b4a13d4505805712ee020c040800d0b8a160c2d284f31c1e079c0e181b516822b64299811115ed079e20f8e0f085225dc04181e70932181c0fa89c483cf26bc3488a2c810725dc00685c50b06169427a8a0b09e610a470788251356015c7a1827d0c861aac33089190b8a160c2d284f309ea282c531841f14520f841d38a50810325dc00685c50b06169427a8a0b09e610a470780111a2e015c04089ab04fa1aac20f89188103383c00685c50b061694279897709ea282c21480570d5238dc0da8a0c801b383c21480830112383c00689ad12e6020c530860714cd00360f380e3010602047078977001a26744d5851f028706d4574400d839e383c21481e705c6078c0068143061e09a61348b4d022a2be2134c7570fc9079e214800d1c1e01040a1cefb1c6e041c01081e301be20aa041c347028502061a18142801b050c21485c51c1e09a400681e703c60b540f2832b001e02540418e85010109a627b85a5075a15841a28f6b04d20df45d78b4e801b10a4707800d01131aa4194828c801b050c1a184290b8a383c1908107056a00341768088864310a401c85e501210ad608384cb001a1792023c04714e9050e50582b50852383c02b814303ea) (q (ReplayFast.packedGroup 6 0xb1c4db827d0d5624a41768df914aa29cc2f980fd1062030458641119166015c0888a77116629e41b784fd022a29dc39f811793c21a5c4bd4115936e25ec0e78689036a2b7a088c8b314f204442928527147229f449483e10a5e09842a686af0d1a063452a4111822a044400185a31166015c53c80bd14fa14bc5b74115822a0f841a58a38822b03ac4f088b304ca0454539811702fa02cc418411793c222cc1328e6f0a2229f208ac3e5030e25a473786550b6e1dd2088c8b300ae29e41b78a551c2e31ca075c42b14a9037e28c8f0481870cd419d84f0815f0bb42e2873f14661fea055c9b10cde229a046c3cb015501862e3898080bf0e7408a811f161d00be01780af1771016e04686c101861ee402d805f0d421b0c02e405f80b6018402f85110f5a14342a9855b0b1a1b0431f874f03d20a2206ec5af02b5030e28c869f0d2a016c4c682a50e4502b624e8efc811b016c02ec0590b21016e05686f7011a1d8c3ce805d00c2016c3c8840102fa051a05cc4370bc502b605687bc816303b401840ad815a02c205ac585099d02c6058834b0f723b9c3d640b18f521e0c02e806100b61e743c887e30cea111a056c06100be02b417887a10162086c05a8cc70872352408f8b52816b170c37690030b86123c248843d075502c62e186ed016a02c444640b580b6018405a84d505e21e8410c8bbb042e2f1c102846b026a0b6c5e780b904722ed205cc06100b607bc56740b58b861bb4058d0031ffe2e62056c08d015a02c405983470a5502ce17587a081630fbc056c74f08720bac3d082110b86016c02f80ad01623a3432587b101661d743bf82d90c562472059c05f089a1da43c2879506b615f4297849a81631eb42e186690f06016c02f83fd0c5e1a1422687a30e2d02b605887390cd202b2058ce8d015b1cbc2268732813f2df4249408d811a1ef4048c439000502363d487bd011a0244225821100c2027c6d98790813f017433c8601028a171404f8f850de1027e2e280610cfe10647c286ee8123000c210806108761d143238740811b1e143a385c508321d542f986f31ba22de423b400b80162e7a044c2fd05fd01be46c8508806f39441184031804e1c4418e402f816602e45b0402d807e071a015c9830a6a05fc3f34029829a121c04640118c1a0d2c4b6400d9c9a0c92004c6b314dd000e00885c5005e000c25e8dd08007383c00185c5002200242fc85de8013383c00185c50056004417783110e61000e00880031c1e0bbc06081c51c1e10b4006802b006e00a42e285f90022192c017859901d61cec41a82ef006215ac5ae870f065a13c47c280030012030405682790516049c0978a7b08ca06d4016403198060cc44c34029805e000c0088e0f001a0bbc0608037001217140e980ad1ba2096c28784bd038a02f434181b51506109c01487e516ee2d343df89be805f00ac01b85c50b4a160c018802f07e60912018ce0f0012004400185c50b4a160c7d2841101da2d7419e80310ba600442e28fa516ba0bbc2d285c10ac2159400180370056383c05a80c31e6a0fe4735871b042e069a018c0110b8a0bbc2d285c10b0615842b28003001210b47078b39071a02a404b8de70062069c7c5823c805f383c004802b006e004400185c50b4a160c01782ef01820c4450c81e3038a1b340da826912ba073c4a0402f868e0fcc05e8245029602c2001c01105de171400184c30b81000e2168bb3065e070c00882ef0b8a00fc0e3819b005e1664001822302ad00be2e2832f005600fc1a885f9038e06540cb818b0022070c10281a91c1e003417780c1026a00dc00485a51f4a15d42e0841104463d4410f802f00de14f4242406f817a038c1cb806f0a0a352c5c681b903f901be3fb841b17da144c09684b304fa39ca008c0111c1e01bc260808880df00442e28fa508220b8c35486a709861fca016c64b0bf2144c50c842b013d0046216809106320c540088349005a03c406a80d305bd00b670785c50056024405a800900220d242f2800d00de037401b80411df638dc06f802d0ca620e2016c09f0bae109c08e880302350046707802d1c1e00ac216809101ba171405a80370012004468b831b097a10cc05e82450b65037670785c50056160c2fc85a517fa044205ac32b1c7e192c2fc8310812310b401585c5080a024405a859901ba17e4088c0d700810376707874d081a010205ac5c51c1e16947d2858303c60b8c20840318062160c26f85a4812300247078bfd01210206238817f019101be01b845e80cf11fc03340378b8a123c2e28493006e094c0158e7707ed00de2e2848f09260d1c03781c30fe6087c2128e0f05aa00ac01b800900961c92037c5c5002e02042e2849307e20034707842d00de109401580090b4a158c208834901ba02b405a831504562a1206ec5df05c6078a05ac6cd000207aa058ca1f065619b2040c5c514e2124a018c1e501520b5a015c41f010239642e2834b1c1e0034037802b00120d0c0e280310dea292446940818696383c04089bd083e020e0e183b50389020620f800d0056260c21380830102070c70782ef018200240e2803101fa2fb464c4083801a00ac4c1841f0012383c0418e3705c61a9c1a58427038a0324018817f0a91020e006802b1306109c20f80091c1e010408381090042240c0528bed03be027a015c41f0b8a) (ReplayFast.packedGroup 6 0x57401d80f5000a1b3c024c4c107e6001c5b68d7d06ee0122042c36507923ec2024c0f5035204442c886c10c7e2b1c0248a1317f605e471e403b81ea00142c4801f00761b3c02c82cf087e13046c0403b82ba001c01d8435010d00ee0ae800701ea007c0d48589010a038c074803b087d021621a86e280770bbc01d894b010a3b7c30a415d8696001207ac0f5000901262aa857b05122532002c01f000e10d4002900d01d601240ae89c1126a06140af816117f23d84071844d12960edc522415f940e057a0c2c0050a2d05964e083b50b9905864e0892b10750126024815f800a16245088503087e057a024c1610b8e001400380490e922912024c005138215ec54a851107c2012412d85eb014505860ae8005138220ec13e857b01ce2e0a0aec00510ca162428180070b120b3c104414b8b0a169a09ac5b504ca3dd208bc1b502690376218800681730d2405c40b384020692056c3e1000d027e0db8ae6811f03e4056406d8a5e2a5200ac801151d001e0368a1d013e001c00a85cf002a258404785c3000e0b2c50c8439000627340598ed7102e04f4484409f813e023c2248014813f01b450e8015058e224c4b0808f0b86037450c89cd036a045c2d1851904ca0f1c356809e822f0054276808e81bb005404785850999023e4b0808f01ba2732047c0150832023a06ec14b143201b408b82cb01ba1eac2f740dd8c9e285c0c380dc8297045c50b889304ca052c0ae864f12d1057603685730596197c1a5899e829701b42888a1a822f285c2b982cb1126045c1a58265032225a4327865f08a224ea08bc1171126285c1658a19026b146413283c71736193c35683090a9d045e003801503521eec08b408f92c2266c13e8a17059604d40478c0b089603aa047c961026a023c08bc1171431023e4cd827d142e023c003801505961eec0d48c0b08a20d2c50041358a22288206ecfa71125023e50e806d92c22884288808f133601b41658ee30d3615fc449408f944201b4263801512c215cc449814b0a220374356854b04ca10644e6406d80da005400180eb002a112c09a406d800e005403680eb089e112c40b8a1705e21e82036c9cd12c2224c4848a210c3a1502003c96100da27342df808f143216ec7a68909030a001c0478a190a4a28042b98b751c02051e5a580ea800f16fc0478a190b763d3448482630a4a280451085730a1e0b2c4cd88930362001c13f815d0aba03ac2268dc50f26091c0b086ea811f023c484806d139a0054165814715aa285c3568b191b69057612f85bf0a1e21a414482f30c86083c16e408f8a520b2c500889317361134075406d9442059429285bf0b763d34449815d002a25844cd89091402023c19381b100da287440b84f301820d8449841659126057450c89610c0e266a0aec419002904d621c8a1682233fd44c14015944615bc165801502ca288c00a811103222862088c2cb00ba17bc360401592c2288c00a8189143100560c68a23002a25845108135003e2734148805d0d821b1c36588930c7e187c32b82651f4e38cc2bb815d03d2044209ac1350402266a0c6c34b101900560c68a190356064c51181a706960d3c00a8779037a05120d3c18d1432069c0c941ab831a28640c981a5034f0d2c4094193831a2864511856f05960174360865f03230d2c314418d93f2288a0c5cbe700b906263018892830b06c4449417f84e234120bbcd9d1b4e110c65941659c7601720afc5891649056e2078274829b0e8457141499e52390a0a3cad50c9a29020a2c341030104d60f485cc8237167c2d08b8881bf396c05b405b8696161c07a81a9026a081409680df00ba046c28e805b0f96196c16841358946161c13f856d026a19ec07c849c826b161c07a81a901be04b41a5811b122204d208dc0f50b120bac169811b03ba070209ac60500b504b60968b9281f306f407c412d84fe0bdc17386be81bf0d1c02e86c1069626345d2896101be25ac1c883e1088219641d1412180ba1b042b7865f0b62037a02dc5dd0aa21564713404780b6011a08dc5870946046a08ec5e711fa099442a411b84fe0b0208bc1b5112504561a686e481fb3a4c053810480ab0b5402a40eb916603ac507834714ee25ec06f89b704fa06d47438a7c81bf037c53f80eb141e03f425289e081fb25ec06f8a7f01d6283c08a8a7901fa29dc24b843b11660e2428c835304ca1a2c35683430a9e362c1ee880a822b03ac5078115068e29da08ac0eb141e037c53f842514e6061c4bd88b31f4e16d432740df92f6037c53b80fd81d60d1c50740eb81d622cc07e8a7f0b221b04345811514ee25ec0da8fd514f9045607e8a7f01d61644360863f022e04540d48b7512f5045e07e8a7f02f626dc45980570b0e03f453f80eb0b221b1c30f8115035207dc0f981cd04ca278417b82e703c1045607e80f514fd04460f8819104860bd419181d881fb03f445980570222045c08a8b0112f626dc13e811b0a4e1aac494411b86de045c08a80fd02222c042e74117822203f42798209116504564f0811101fa13cc45985830f3e0d2c6fc8a3914e60a8c0c386870cae392449484a717de0b2207ec8b300ae29dc08b8a771166015c1b7800312f606d407e843914e60f9408a88310bf6039c2ab4115800610e41778b6716763bb41f98529038503f64bd88b30006015c08885830b46)))) (q (q (ReplayFast.packedGroup 6 0x48c0758b21024e0d0c0f3812505261a02008c0750b5e03ac1a58011028e113402c85730dae19dc05081271b7e02ae200812481430044075834b00ea02840a3844d0b5e01642b985b90cae057c0b28e3305e626147008f9513be184c02e40a181d6003422f800d00ea0d2c050807101560d1c1f9819303de051c1c88d9b072a0e5c05d80a9004a077c06140bb87a60e52055c0a100e2003429382eb035a062405e8055059e19746c280ab08b20552038c5f5011e01c2050c00d00ea0d2c05f81ad0312051c050869f0d5a02ec48340bf85d6159448a834f0482051205dc3e30245027e0fd8d7480f7034c0994037868614a46d080cf05e20d2c01b807b038d00de37685c5068614a46d080cf00fe0bc414281ff006e066c12c816b049a30e42068ef480df1b3c030c06f1d020182037c005032205940d6800102860162030c1ad000a00040304063837204aa030c059013e016a01ccd0d167607ac687400181c60244000803901cd012e19285c1017e088414c403985de054428589268003171c000849101c602441028061059e012c2048a710276140c28080390696161c5558e2f09e20a8477e404b8002024416780db055a038c28585c709220184048820501d610241c9856d0072011c02b8164808f2e343ef8b1e8003171c0718091040a0184183846b09060004729850b137a008400d8023055a3a6c025811900c6011c5bd40638a062fbc280404782320aa40718b85163e1af45a880bb077604dc0ac80471d1d012e20b8039009333b467381eb166500e625c85028003038c0308e9d0b8e0814241806f0276000404885c706aa3742000c09101c6018409d85c7040a012405680010072043c59581d7035a140c251834b069e05e4025403995ea07ac62b40018122038c02480610276171c1028119021a00045818ac503ae018c01c81ad0412128c025420981220184281404b8682012a102c493091e116c020406181c6171c21b877d080e018400b8e530051039e02c80e7024108065e58d4f041a343a0fecc41184e151462341fb9af6110c6574113868e2f9202fc05f073a32740898b8a829b02440a641f583d635f20f9cd7716ca047c66a41ef82461164092400786e2001a0f5c373000d07a61ba800680af015c00341e787ca001a0edc377000d0766215800683af0d6c00341d18846001a07cc091094103d607c80f4839307245ca41cb889611f20e4c255056d00ee2518587007505760ae81208383062405e81ab09f236620dfccd30b46338a0dec245000d06e62078926835f377c0164005800a2a5a024c005009102ae00280aa801300140044155800a05520d6c005153501460028050835700141ef41a7800a28da0c9c0050ed90646002887e831b00141e0418b800a0a720c4c00515f506060028f6e82f7001478f4179800a1e020b6c00512e9059600288cc82bf00144f94147800a2932092c00514dd048e0028a8c824300144204111800a247a070c00510f501d60028a9c80db00141248f89152d0046002801080bb00144e4405b800a24fa02cc005131d00560368014807709fc2b6401f84ca2642002c005003e016c0bd8004803f00141a3803a800b01d4002883b003e0174360863f00ea0ed478c8988803f01d400280e1003e262441d8111068601645228b970959044603a883b01ce001c02b843500ba1b04364863f0baa0a3c09281a902fa075c74089ea803f016403a883b152a2a0c8068122800b007c03a8a95028e0034090800513823e0c3608671068601d40888a44824301d40068a8301d6112c54a85110241051e03a8989003e02cc0b2411182be299200fc5890366051c00f805d0d8218fc03a89891dea03b429482f101c600f414781a902222fcc0ff86bb04cd051e02e86c300ea15bc0a38a4481c301d4462834b00ba1b0c2b780eb1696228203ac07500ba1b0434589b5131a06d4465407580ea147c02c87a680eb01d40fd409b81c61df203ec07902ad01d602e86c105f616d403a84af01360c4a03ac25d05f616dc3c581a90316038403a805d0d821a2c1748529046201f47418bf30b6e0cfc2588fd3092a0a6c41e815d889e03aa070c18b05f609742db878b0352180c03a867b00ba1b2c32b86c10d16096c067833f069a12c47e9849501c20a6c46340e184fe0ba433d85f51bde2f0c0b582f301c20c2c39a89ec819f0e1c066c1ff011b0cfc0ae40898a520ebc58884b480eb0de402e404b88121cd4167400d8d9e01d4025808d0eee05e403a816d019e0bbc05180cd1e7606045a28189011205b405185c705de0d8c275800d059d062603a85c707490606241802882f301d4046816d0eee028c79d89b907e20fac044c089059d0236135826d1e760bbc6f6822102a605e45d4808d0e1505e621b807482db10f4001407581220bbc0b6817900ea3cec2e382cf03021ddc066808904a6140c0c2c40f027506060b6822117ed05e605182211bd905b61778e810b8e172c0a9816d020a08040488503059e1fea0b0c5730da1057e0758513046505761a6818082230ba464b879681eb149c174827f037a07fc7e185f503b5023e33d827f011d03a61988d1680d71ab403540878592376a024c97501ce20a201dc01f02ba00ec07a80050b120b3c0438b9100921ba400f84bf140d012607a815d0b120b3c01d80490009021e2c482cf003e) (q (ReplayFast.packedGroup 6 0x16e0ec80dd14bd01460eb8d94809f00042e1848e801b146c0064039800e040a001c00100a2000c01c85a30b360b1c21d804f020e042401080a5014e077c7498fb6809f0004001804f00710146000800300720b1c02882ed0b8a10ec2d18dc11e9a20d4083818480a301447308001000610ec01c80510b46385c052805b014e103c2a1804900bb1c1408c81fc80b70004001843b01222f5a02cc1a3040501460008039058e000c084804f8b46061201cc0010006013c028805b1ed60d2c1ec843b00b200e427e405b80b60002027c001009e016e17680031dda00e421d8ae5015d013e0278039800200e47b4404f8002000c02780510876024408984fd038633740408d12809f00040018409087601642cb803903a613f425c8341069e15b4027871500ca01a40758461013d013e00080030876016401c84fd09820d2c2cb840f081202443a6805b0d6e013c44b884d015a080202dc001000610ec02c8597007213f425c840f1cc2028202cc001000610ec7b48e170031013e000842103ce35f434c8957137a2c7408c804e80a300041778eed0002000c028873f05de03040c24051800200e4001843b15c900b644388c88033023c6b940118002243c001835d059a15c40008003003218c4000800304c209947f7801111e500663d9863309fe00461f181ca801b02b43084009868e0fca002c0010b8610e40028009081a0812004c00106962c5c171802d00022c5c1a680f101aa0b8c21c80911016170c2478067002202341ec80a50c76100a002c001087200042e1880b14d60042000c009000a0d1c000818b04e2059400082d300ae2d5a002c08b000303ac006801900ea016400086cf000a12644e281648033016c00685c7003202cc036805c8033006406c805902f605742d8800d0002014202ec00d0b8e03e41678953014637440728e6b0e1a20ca028c29701110036006805d00a2016202ec0190b0e01c40964051824a048c09085f300b9006600c806100de0d1c2808e1706960142030c061068e0062030c50100c202f40c48d211c2e06b428081651b32075c0b681b1022101860d685011c2a0da40b280c303ae01840b640c380ae2dea030ce1506d200641a5816500c200040d4805b04c20a3c321861f00ae07da030c50100a30fcc0c981ab1b1d006627d8061035a001402880590a3201c400c4051800a125c02881c3031a2ad440c800d02b902fe0528de0811b0efc008408b811a06ca03bc5c9120d012e0e580ea8073024427a803900060e2c20f87ef0b8a168c17383248073000c2d185c5081e00e4177804a8073000c207807709ea13cc2d1858301860bb4029803909a202fc1bf4039838606e4285808b019200e2061c0030812103c03b84f509e6168c2e28583063e3bb405d82991b8220d406188ed02b5030e15889268097012c0ab40bf814e028605b892680ef000c207809309ea13cc00185a3014201dc082895681770ae43cc4077812220d4194841f00ee343c0408cd68143000c2d180bb004606e404b84f51d26000c2d180910a162cc40758399014101de17780768177024c08281b8817307a467040b18cce2cb40038b2a804f0cfc1a6841f0a52160c2e0835f0b3e167405884110172009c068812a817300840d18ddf01fe0e1c7c040b18a5217042ce859f083e0d7c08a840d080e15ac2c183c5020e058a055c22d032a2ffa04fc09f014314e40f58d71195a110c6b54085810a0fca047c1f516d901c620c8008808b15a42b284e907ae0752004c059001202342b9815d00ea06042888ee30d1e023c2fa81f902ca011438c858700e20012047c0750a2215cc004812102ba06042dc86451e860172046c08d0012060400280a10d0a01d424c805906a60592046c05900ea14440c080090242057c0ae85731dc6023434e827f011e06b448e81f917860bcc0be830c811b002402c815d0302039c04640a182ba1742046cb7100b902265b880e080ff00841428199032e05ac099407983b62d8a022c1ad00ea0624240401980ba01140b24011891e094c234400d834a002603a80790142003404682db01d604bc008800500fe09347b68009028e1134092805d0802006402c407f814200340af807901d60494200808d0602004400284990142003416d82f3025e049c009857105d61e4c0a3852900fe3db4143825b0ca20222046c0eb01560284006807901d6049c0098011000a0bac05c82dd04b209ec13f8009011a01d42d88571093217fc33980b081730284006807901d6049c0098011000a07e403a8499019a02ec3528677016336fc0a34079802200142b882eb01d601e41708f9505be07e413d807509322c8405d86a10b62002405585fe80f32c8405080b1001a004c03c856b1bde07fc3724079814202c4008800d002602fc03c40b185d62a9a03cc0a1001a004c018802500f205cc00882eb017211a444583d507b6070203cc075014201e4006801305d62a9c0088b21017e02c407589df018609fc14f888b028e0e541c8840f03e5030e0028def1dd607e41ed8189079d02fe01080b9106902ee09f814681630284006801305d6024c0538317154e02c401280a11642003400980b907ee103c24640798ad60284006801305d637bc0ff814100f21b92050c0eb0142069c0918075028e0e44008800500b216c40a3851f02c238146d981248143) (ReplayFast.packedGroup 6 0x38c01b806d0a42056201bc01d01c60094032401d801a007400040258002032404780d3001a00760a0800383ce01b2000c00301920384057808f01a60002001c0050006022c01282651aa200dc00e8d4c806f07a45ab4025804a000c4c5808b000a028c54882650a322adc09a811707ba044454340258006022c4c5800501c62a1c0008265156e045c1a38a90800700fc054800301ba02442dd8561019a00942628e7505aa02f43ad40258006024406680dd0b7a16ec002803700aa1d2a001c003000a009405e80668007000c0518005004a00fc05480770d6d000e0018025807e095412b80a900d2078c01280951aae025c27e8367009e353204bc1e3033e3ca40518bc3006d025601f825500d2078c0cf8f2917860472034cf29019a04fc04780010b7a16ec05180ab006d00fe034803f03ca3c74066813f0122047468283b501460002037c08907c60d0c0604003800a19740e78001027e26cc00181d71c2e3532034c0bd000a17f43a5865d03da019c0348381003b04e400e40698a8a118c03640678cba01bc0f64061800a01b409b83f317e200a429f8061006e00fc32e8067070a07b4034806f87a213247d04069948e262c548808b0a3604d2033c13707e600a45f8800500c200dc01f874a80c300a40518091019a07943a5403783860ed401b403f9e52079478e80cd17fe023a014c0af01c10006000802900da01940de4029800e04e41f9834b09fa35cc0f48b6c8003032404785bb01c2001c00084d7010a01b400e81db132d0006064808f0b7a16ec0708143000e0004078806d17ae3acc00283f3076608c40148b630c6e3532014c1e916d62d5c209815a80030cbc01f83510002070a003c0290286001c00285fd178a17a2003c02901c202bc0a4814100da001c26e4029805235fc59880bf00ce02cc6c186b9166202fc31c8eb30c1e05c409e81e5052a15e2014c06900c20524014806f00da0d0c09b406f87ba01bc0518b3880df001455e8a8708da262c5cd8a90805305240a0802900d9018600280610bfa17a46c08f1d00ca025405483fb00d90186002806f0bd2360416a80a3019a023c2dd806080df17f40024069817a01a46b780f71b06360402780610b7616fc0478565019a2bc2030c0611e5201bc04785630aca07245e1404f8146075c027406f8b7a3ca4030806f1e4e02aa034cd831b0201a4066808f0b7616f404b836b06da01e4051832f00de0182034cd831b0201a403c809782920f2435c407986d60db4051832f0ed6221a034c1e303ca00945fa4067817e3ba2032c00703a601e46b74007800e07ac5b4404f8a5e29b2014c02916d207ac1b58d6e8053076c003836b16c5007603681db16ad003e007801d0052019c0128065009d00a603484fd0051019e014806909fa043c07a800f009f019c04b809308d2013c0d2834b07e60312033c0690052007400784fd015a03d4087806681e3076c0038b628053024c0108105005101a603481dd001e009400e8715012600840788105073d03c603481dd004a025c00e8021001e03ec07880971c59040e05b8040816302c40ed81eb02bd01a603480210192024c085810300ea023a081c0d5025501a604b802500d237a4229404d88b2003201cc04d007205a2026c619020607a402640b9965a02e467541538a4a13f2013c15305b6089c0d2401f80da34740508d1a8007000c00f4001804e00020afc1bf000102c6058800082bb000c25d414b829600020a6c14d0001046e08d8000816b02d4000415b80060d72015c00300550476001811c82b3000c35a4155800608d20a4c0030a61051e0018e46828b112400041438bda00020a0c00317d104fe2778000827b0afc000413780062652099c003101104be0018806825b27c4000412780061eca092c003049d048e6fc80008243000c23c411980061e6a088c80b0001004e0018012821f000c182410d9f4a000207ccc39000103c629d800081cf139c00040e59c260002071cdf3000103866ed800081bb16b400040d98b4a000206ac59f0001034e2e1800081a3166400040cf8b2a0002066c585000103262c18000818710ec00040c180062752059c00304ed02be27a8000815b000c13840a389ee0002050c5a3000102462d58000811f16a4000408d800627aa045c00313dd022600189e6810f167400040818b42000203bc32f06d901d600182c880e3000c4ed406f80060522036ccd716ce047c08c8d79081e30a2034c003010e0002033c02500cb1c440ff8bc2806f000c08e817e800b03ac00188a9000a22f422c844b006e223c213811d08f500de4658511049622a44358573000a22f401b88a104e619dc7ab80ea806f000c00088a910d615cc00288bd111e0d0c01b81d103ce060c3e940618006070c1da811d04e23422002c065118a00140304065868e000400288a10b86014432588c9015a22a42be81d71196221c24f807680a310e40004005800210e400085c3000a192c4648343017a221c46488a91c2e0764028400590d623141a1806500ce1f4c0028003111e12bc0e1885517aa04741388ab30279019e00080650b8619a2032c00d0a32079c001888f030e22a4025c5730095018628a83bd1195003600189e71306003454188bd00ae1a5a006c00d069635b2006c00300c2279c4c185730696003451f40618b5e2a2a006c00d1179))) (q (q (ReplayFast.packedGroup 6 0xcfc00881231d263e4404e8e6b0e22139401f4015801600140648dc70076130c096401380260014005803b000d004e0078001000600140728835020a04ea008c003001e001406481230226002400080e500160fcc021839b0e920cfc1a68dc71d6a23ac219802f1b421c3c0108203040e055460b8ccf19762ee4664803300e6063a007c00100060014064840f01b100360048003000a0324091802a80130bac006815101da0022006c1310013002413f8006801300040028003019203641758f350016103c4af80fe800b0014001814c800b003470b8009001a03ac001800f0092103c22f8005009a04ec014805100c2142c3b9400f801a2f5c008800d01d62f5c75980010cc6000c1c98121001d004600086630006142c03d813a80130034005800300022d7420881bd08be002433187d4801f33d46748443195500260068e17001a03ac00181bd00120062006c0030186000400e80d880130ea40048d24801700040868003806e011400184110ace002c04c8102801700dc00580eb0002005c1a1800d037616c40728347001e004448780ad017a0f0c097801519a1003e005803700060d2420886e5001e001c00080e505d20154551400f801a01fc17486dc801b001c00580370002000c1a4841101ca3e14175814f02ae015400682250db9000e001800b000201141a3834901ca032a001c04500160d1c20680c7006e000400b833d06920d0c07282eb01da059c0038f3500c603e40d28025017a12540188035004e096c0e2805f002a000c01684b1036a1a2c0358982801b002c1a18347154614aa005c007003600340118093058600dc007800b04fe0114206803d06621c6c0094023806e006c0068093008a10442b381028037001c13f8037008a385c26d8339080e029c08280411c2e001c13f840d09b50036000800d1f0a006c07680ef0016001c13f8045081a12f407f815301d1006e17580011f0a001c13f804502ae0cc425e83b70f4900360068e65001a1034009c0450002035c3a48037000e03e425c8082801b00dc006850b0081003601b800704fe004c1818f930dba002c05382e51e2e104420380010036013c11d8bd7006e003401c81268037002c00380a705ca0c0c13f8037008a00040ba82c508be0674249811514d5004e01b8411080e0414020400b806e006c04c8013020a002c02040059b4a2e340f58d968003001c011834301a6016c0028057000100fe11e815c80470194025804701a6008c01f80890182109c1f18da30a7a03ac22c8da6807f001402380d30046099401f896b1306109c1f18da3026e358a01fc00504ca16f401f81b50b6a186c32781f11c66073417981e080cb012c038851901a6001452f8a2f12ee0f8c09a404b80ca012c5324065808e034c0118347068200240328f91037a114c3118bee8097034c5228a83011a26240b383e3030e012a032c04701a6008c1a38341001206f4137812906f62fba000c11b0001018e05a800080c3036c000405585f20002028c5f10001013e1548000808f0354000404581a2000201fc0cf000100de0508000804b0a9c00040238102000200ec0cd000d00660bb804703d20092006c0b10171001e03a80008007291c2978a4a8003008c0a280010186018c011800d019a001c0018567016e029c5eb8018800f00dc001c003000e008c066800500ae2c9c097802b036a06bc59d4007800e008c006803f003a018c0288bd7008a013c269814b0b7a10ba028c023019a0144053810100320af407e84f08033000401180cd05660ce400c84090f310146022804f09a6138400c404f8046033405b404580460334022403f800200fc06183cc807f008c00380cd007e0af406f82ba807f003400084d9007d011615e80b6807f138c0618018800f0004061800d0046000400383f30cc616ec043876f007e07740228567009e0214073404f879a001a022c023159a0fb201fc00d000e198c2de802300a22f4a003c023001a0004003814b003216f401f804f00a22edc022837e80a305bc217404f855e139201fc023000e052c3b785bd003200340008567006e0cdc0ee840b174601f40d240078002102400680070046033405d802305d61e3c5e9403787ea008a014c071023211d2006c0010186385c014800d095e13f400c4029800200342578023019a0e0c1f980430a7e103c1d9840909fa05040d781a1029630ac5f580f30eb6244c3e8400d801a000406180038696000a006c001018602340068187000a015c59340259b12365c2218cb08047018c0848001003a008c0288bd68047018c08380230212029c00e8de9137a3bec1cc809f01d5000e00683f3000500760618000800f103c000c007003a000401481250292009404880e3019a0cac01b8e750eb500de543842714d100960038001003a05240a38029000a028c0128467006e262c0458a91150e146408b813508de2afa01bc01d004a001c000825b000a00fc01b8983068601841f1896a807f009400e80a315060d0c03083e3148900de0da85191e2a1a4c34586570c421ab40fb854f00de047c7d34025803a028c0008029000a034c09f808f0656158c32e8037039e25344e081b501362b9a003c01d1b02028c0148005000e04fc01280379522270c54c860713150096000801d0052001c09f832b024a360c0a4807901ed00760008025003a) (ReplayFast.packedGroup 2 0x2943ec8ac9044e10740ea40118006000400280e50192048c0068bd70092024c05280090016014c00a815500b2081a006c0170016004c00280c900060d2c00087491b8e004400480d90842048c0728049025e00340aa81b7003e34640f58b42802f002c00980050192000c1a580010e92371c1a680e50012)) (q (ReplayFast.packedGroup 1 0x3400780090002000c00280c9024603945eb804900220ba47a6812f0266004c0fc83cf0a5a0172009c003000a00040068093001200441748dc11d86) (ReplayFast.packedGroup 0 0x1a000400280e5014e000c6f4800b159a001a001c00d028e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22996 : (runProg 6 (evenMask 217) (s22996,get4 s22996 0) p22996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4980,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1060 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2095 57),Z7065,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3458⟩,⟨⟨Z294,(R Z5116 u84 84),Z294,Z294⟩,⟨(R u121 Z1276 121),(R Z5839 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2480 u64 64),(R Z7252 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3760⟩,⟨⟨Z531,(R Z5249 u107 107),Z531,Z531⟩,⟨(R u93 Z1590 93),(R Z6755 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7499 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z773,(R Z5401 u90 90),Z773,Z773⟩,⟨(R u98 Z1847 98),(R Z6874 u68 68),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u57 Z3034 57),(R (R Z7764 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5021 u107 107) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1118,Z1118⟩,⟨Z2242,Z7104,Z2242,Z2242⟩,Z3515⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,(R Z5959 u68 68),Z1369,Z1369⟩,⟨(R u57 Z2524 57),(R Z7292 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3805⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1656 u80 80),(R (R Z6779 u68 68) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 Z2790 62),(R Z7566 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R u65 Z853 65),Z5457,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1939,Z6913,Z1939,Z1939⟩,⟨Z3116,Z7843,Z3116,Z3116⟩,Z4650⟩⟩,⟨⟨⟨Z88,(R (R Z5056 u63 63) u127 127),Z88,Z88⟩,⟨(R u7 Z1145 7),(R Z5739 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2297,(R Z7165 u52 52),Z2297,Z2297⟩,Z3566⟩,⟨⟨(R u71 Z364 71),(R (R Z5179 u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,Z6675,Z1391,Z1391⟩,⟨(R u98 Z2602 98),(R Z7419 u80 80),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3859⟩,⟨⟨Z667,(R Z5315 u90 90),Z667,Z667⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z6802 u68 68),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7628 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4267 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5498 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6969 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1195 56),(R Z5802 u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z7201 u80 80),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3675⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z6738 u28 28) u68 68),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2655,(R Z7469 u80 80),Z2655,Z2655⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R (R Z6837 u52 52) u68 68),Z1791,Z1791⟩,⟨(R u121 Z2955 121),Z7727,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u56 Z2042 56),(R Z7043 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3376,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4987 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,(R Z5678 u107 107),Z1079,Z1079⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z7071 u80 80),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z3472⟩,⟨⟨Z298,(R Z5121 u84 84),Z298,Z298⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5848 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2497,Z7261,Z2497,Z2497⟩,Z3775⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5257 u63 63) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1614,(R Z6760 u68 68),Z1614,Z1614⟩,⟨Z2741,Z7518,Z2741,Z2741⟩,(R Z4132 u84 84)⟩,⟨⟨Z782,(R (R (R Z5407 u63 63) u90 90) u127 127),Z782,Z782⟩,⟨(R u98 Z1858 98),(R (R Z6879 u52 52) u68 68),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z3071,(R Z7821 u52 52),Z3071,Z3071⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5027 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R Z5719 u107 107),Z1124,Z1124⟩,⟨Z2250,(R Z7132 u28 28),Z2250,Z2250⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,Z6107,Z1375,Z1375⟩,⟨(R u121 Z2547 121),(R Z7298 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3825⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1674 1),(R (R Z6784 u68 68) u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2818 126),Z7584,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z864,(R Z5474 u107 107),Z864,Z864⟩,⟨(R u98 Z1951 98),Z6923,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z3120 u122 122),(R Z7851 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5062 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5748 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2320,(R Z7173 u80 80),Z2320,Z2320⟩,Z3609⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6716 u68 68) u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2632,(R (R Z7432 u52 52) u80 80),Z2632,Z2632⟩,Z3863⟩,⟨⟨Z683,(R Z5321 u90 90),Z683,Z683⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6811 u68 68),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7674,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,(R Z4286 u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R Z5508 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2010 71),(R Z6990 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3317,(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5086 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1203,Z1203⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7212,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3718⟩,⟨⟨(R u12 Z454 12),Z5215,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6743 u68 68),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2661,(R (R Z7477 u52 52) u80 80),Z2661,Z2661⟩,(R Z4051 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z5369 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),(R (R Z6844 u28 28) u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2962 121),(R (R Z7739 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4483 u109 109)⟩,⟨⟨Z971,(R Z5639 u117 117),Z971,Z971⟩,⟨Z2058,Z7049,Z2058,Z2058⟩,Z3384,(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4994 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u30 30),Z5687,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7077 u80 80),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3495⟩,⟨⟨(R u71 Z319 71),(R Z5127 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R (R Z5856 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R Z2504 u80 80) u110 110),Z7279,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3782⟩,⟨⟨(R u12 Z550 12),(R Z5264 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1633,(R (R Z6764 u68 68) u80 80),Z1633,Z1633⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7527 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u1 Z825 1),(R (R Z5442 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1879,Z6884,Z1879,Z1879⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7827,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z5725 u109 109),Z1128,Z1128⟩,⟨(R u12 Z2260 12),Z7153,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3531⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,Z6219,Z1379,Z1379⟩,⟨(R (R Z2581 u34 34) u52 52),(R Z7381 u52 52),(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,Z3829⟩,⟨⟨(R u93 Z631 93),(R Z5299 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z6790 u68 68) u80 80),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u56 Z2828 56),(R Z7593 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4218 u107 107)⟩,⟨⟨Z875,(R Z5479 u107 107),Z875,Z875⟩,⟨(R u98 Z1962 98),(R (R Z6936 u28 28) u80 80),(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z5068 u84 84),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u71 Z1167 71),(R (R Z5790 u107 107) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2362 62),(R Z7191 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3616⟩,⟨⟨(R u65 Z415 65),(R Z5195 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6729 u52 52) u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2642,(R Z7443 u80 80),Z2642,Z2642⟩,Z3873⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5346 u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u98 Z1761 98),(R (R Z6816 u52 52) u68 68),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u57 Z2938 57),(R Z7693 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4322⟩,⟨⟨Z932,(R Z5604 u117 117),Z932,Z932⟩,⟨(R u71 Z2018 71),Z7018,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3327,(R Z4916 u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z5094 u84 84) u109 109),Z269,Z269⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5821 u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2461,Z7223,Z2461,Z2461⟩,Z3735⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5221 u63 63) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R Z6747 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2665,(R (R Z7484 u52 52) u80 80),Z2665,Z2665⟩,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z749 71),(R (R Z5384 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1823,(R Z6852 u68 68),Z1823,Z1823⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7751 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4506⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2074,Z7055,Z2074,Z2074⟩,Z3425,(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5003 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,(R (R Z5697 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2204,Z7090,Z2204,Z2204⟩,Z3505⟩,⟨⟨(R u71 Z324 71),(R Z5142 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2512 57),Z7287,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩,⟨⟨(R u12 Z557 12),(R Z5279 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1643,(R Z6773 u68 68),Z1643,Z1643⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7550 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5447,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6891 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3106,(R Z7832 u52 52),Z3106,Z3106⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5041 u63 63) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1137 7),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2280 106),Z7158,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3548⟩,⟨⟨(R u7 Z342 7),(R (R Z5174 u84 84) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,Z6515,Z1386,Z1386⟩,⟨(R u98 Z2589 98),(R Z7407 u80 80),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3835⟩,⟨⟨Z654,Z5305,Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z6795 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2851 u63 63),Z7614,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4231⟩,⟨⟨Z885,(R Z5490 u117 117),Z885,Z885⟩,⟨(R Z1974 u110 110),(R (R Z6944 u52 52) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z5075 u84 84) u90 90),Z164,Z164⟩,⟨(R u71 Z1175 71),(R Z5797 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2402,(R Z7197 u80 80),Z2402,Z2402⟩,Z3620⟩,⟨⟨(R u65 Z424 65),(R (R Z5200 u90 90) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1485 93),(R Z6734 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2646,(R (R Z7449 u28 28) u80 80),Z2646,Z2646⟩,Z3877⟩,⟨⟨(R u7 Z707 7),(R Z5356 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R Z6832 u68 68),Z1771,Z1771⟩,⟨(R u57 Z2944 57),Z7713,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z943,(R Z5619 u107 107),Z943,Z943⟩,⟨(R u71 Z2023 71),(R Z7038 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353,Z4925⟩⟩,⟨⟨⟨Z290,(R (R Z5098 u84 84) u117 117),Z290,Z290⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2475 u64 64),Z7241,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3741⟩,⟨⟨(R u12 Z499 12),Z5241,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u93 Z1581 93),(R Z6751 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2713 u120 120),(R Z7491 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z762,(R (R Z5395 u90 90) u109 109),Z762,Z762⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6866 u68 68),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u57 Z3021 57),(R Z7759 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4524 u109 109)⟩,⟨⟨Z1023,Z5656,Z1023,Z1023⟩,⟨(R Z2080 u120 120),Z7059,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3441,(R Z4957 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4982 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),(R (R Z5672 u107 107) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2097 57),(R Z7066 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3469⟩,⟨⟨Z295,(R (R Z5118 u84 84) u107 107),Z295,Z295⟩,⟨(R u121 Z1277 121),(R (R Z5842 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2485,(R Z7253 u28 28),Z2485,Z2485⟩,Z3762⟩,⟨⟨(R Z540 u76 76),(R Z5250 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1591 93),(R Z6757 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7510 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4129 u84 84)⟩,⟨⟨Z774,(R (R (R Z5402 u63 63) u90 90) u127 127),Z774,Z774⟩,⟨Z1849,(R Z6875 u68 68),Z1849,Z1849⟩,⟨(R u121 Z3046 121),(R Z7765 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5022 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R (R Z5707 u63 63) u127 127),Z1119,Z1119⟩,⟨Z2247,Z7123,Z2247,Z2247⟩,Z3517⟩,⟨⟨(R u71 Z329 71),(R (R Z5158 u84 84) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,(R Z5961 u68 68),Z1370,Z1370⟩,⟨(R u121 Z2535 121),(R Z7293 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5285 u109 109),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1657 u80 80),(R (R Z6780 u68 68) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u62 Z2792 62),(R Z7578 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5460 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1945 u34 34),Z6918,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z3117,(R Z7844 u52 52),Z3117,Z3117⟩,Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5057 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z5741,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,(R Z7168 u52 52),Z2310,Z2310⟩,Z3568⟩,⟨⟨(R u71 Z370 71),(R Z5181 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1392,(R Z6713 u68 68),Z1392,Z1392⟩,⟨(R u98 Z2605 98),(R Z7420 u80 80),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3860⟩,⟨⟨Z670,(R Z5316 u90 90),Z670,Z670⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R Z6804 u52 52) u68 68),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7632 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5502 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3302 126),(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5081 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1197 56),(R (R Z5803 u107 107) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7202,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3677⟩,⟨⟨Z440,Z5210,Z440,Z440⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6739 u68 68),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2658,(R Z7470 u80 80),Z2658,Z2658⟩,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z720 7),(R (R Z5365 u90 90) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,(R (R Z6841 u28 28) u68 68),Z1797,Z1797⟩,⟨(R u121 Z2956 121),(R Z7728 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R Z967 u84 84),Z5632,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u56 Z2044 56),Z7046,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3378,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4990 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1082,Z1082⟩,⟨(R u106 Z2166 106),(R (R Z7072 u28 28) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3473⟩,⟨⟨(R u7 Z314 7),(R (R Z5123 u84 84) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2501 u110 110),Z7273,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3776⟩,⟨⟨(R Z545 u107 107),(R Z5260 u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6761 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2743,(R Z7520 u52 52),Z2743,Z2743⟩,(R Z4138 u84 84)⟩,⟨⟨Z811,(R (R (R Z5411 u63 63) u90 90) u127 127),Z811,Z811⟩,⟨Z1861,(R Z6880 u68 68),Z1861,Z1861⟩,⟨(R (R Z3092 u52 52) u64 64),Z7823,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,(R Z5720 u107 107),Z1125,Z1125⟩,⟨(R u12 Z2251 12),(R (R Z7135 u28 28) u52 52),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3527⟩,⟨⟨(R u71 Z333 71),(R (R Z5165 u84 84) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,Z6149,Z1376,Z1376⟩,⟨(R u121 Z2548 121),(R (R Z7305 u52 52) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3826⟩,⟨⟨Z621,Z5292,Z621,Z621⟩,⟨(R u1 Z1675 1),(R (R Z6786 u68 68) u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7586 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨Z869,(R Z5475 u107 107),Z869,Z869⟩,⟨Z1954,Z6926,Z1954,Z1954⟩,⟨(R Z3121 u122 122),(R Z7852 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4686⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5064 u84 84) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2351 62),Z7184,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3611⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6717 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2634 u52 52),(R (R Z7434 u28 28) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3864⟩,⟨⟨Z686,(R Z5325 u90 90),Z686,Z686⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z6813 u68 68),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7685 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,(R Z4288 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5594 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R Z6996 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319,(R (R Z4913 u84 84) u109 109)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z247,Z247⟩,⟨Z1210,(R (R Z5812 u107 107) u117 117),Z1210,Z1210⟩,⟨Z2454,(R Z7213 u52 52),Z2454,Z2454⟩,Z3719⟩,⟨⟨(R Z465 u42 42),Z5216,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6744 u68 68),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2662,(R Z7479 u80 80),Z2662,Z2662⟩,Z4054⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),(R (R Z6845 u28 28) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2963 121),(R Z7748 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4486⟩,⟨⟨Z973,(R (R Z5642 u63 63) u127 127),Z973,Z973⟩,⟨Z2061,Z7050,Z2061,Z2061⟩,Z3385,(R Z4941 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4995,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1101 u30 30),Z5688,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2194,(R Z7078 u80 80),Z2194,Z2194⟩,Z3498⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1355,(R Z5858 u117 117),Z1355,Z1355⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7281 u52 52),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3783⟩,⟨⟨(R u12 Z551 12),Z5266,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1634,(R Z6765 u68 68),Z1634,Z1634⟩,⟨(R u62 Z2777 62),(R (R Z7529 u28 28) u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4147 u84 84)⟩,⟨⟨(R u1 Z827 1),Z5443,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1919 u109 109),(R Z6886 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3102,(R Z7828 u52 52),Z3102,Z3102⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5036,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z5726 u109 109),Z1129,Z1129⟩,⟨(R u12 Z2261 12),Z7154,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3534⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1381,Z6359,Z1381,Z1381⟩,⟨(R Z2582 u52 52),(R Z7393 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3830⟩,⟨⟨(R Z647 u109 109),Z5301,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z6791 u52 52) u68 68) u80 80),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u56 Z2829 56),(R Z7594 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4223 u109 109)⟩,⟨⟨Z877,(R (R (R Z5480 u63 63) u107 107) u127 127),Z877,Z877⟩,⟨(R u98 Z1963 98),(R Z6937 u80 80),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u62 Z3181 62),(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5071 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1169 71),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2364 62),(R (R Z7192 u28 28) u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3617⟩,⟨⟨(R u65 Z418 65),(R Z5196 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6731 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2643,(R (R Z7446 u28 28) u80 80),Z2643,Z2643⟩,Z3874⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1767,(R Z6823 u68 68),Z1767,Z1767⟩,⟨(R u57 Z2939 57),(R Z7694 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4334 u107 107)⟩,⟨⟨Z935,Z5606,Z935,Z935⟩,⟨(R u71 Z2019 71),Z7027,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3335,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5095 u84 84),Z270,Z270⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2463,Z7224,Z2463,Z2463⟩,Z3737⟩,⟨⟨Z493,Z5236,Z493,Z493⟩,⟨Z1553,(R Z6748 u68 68),Z1553,Z1553⟩,⟨Z2694,(R Z7485 u80 80),Z2694,Z2694⟩,(R Z4091 u109 109)⟩,⟨⟨(R u71 Z751 71),(R (R Z5385 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,(R (R Z6854 u52 52) u68 68),Z1825,Z1825⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7752 u28 28) u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5652 u63 63) u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2077 u120 120),Z7056,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3433,(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5005,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R Z5698 u117 117),Z1112,Z1112⟩,⟨Z2207,Z7092,Z2207,Z2207⟩,Z3509⟩,⟨⟨(R u71 Z325 71),(R Z5143 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R (R Z5868 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2515 57),(R Z7288 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3789⟩,⟨⟨(R u12 Z559 12),(R Z5280 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1650,(R Z6775 u68 68),Z1650,Z1650⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7557,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5453 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z6892,Z1924,Z1924⟩,⟨Z3107,Z7834,Z3107,Z3107⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5046 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5734 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2282 106),Z7160,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3550⟩,⟨⟨(R u7 Z343 7),(R Z5176 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R Z6551 u28 28),Z1388,Z1388⟩,⟨(R u98 Z2592 98),(R (R Z7409 u52 52) u80 80),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3837⟩,⟨⟨Z657,(R Z5308 u117 117),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z6796 u28 28) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7615,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4239 u117 117)⟩,⟨⟨Z887,Z5492,Z887,Z887⟩,⟨(R u7 Z1984 7),Z6953,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3201 126),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5076 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R Z5798 u107 107) u117 117),Z1182,Z1182⟩,⟨(R Z2425 u63 63),(R Z7198 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3645⟩,⟨⟨(R u65 Z427 65),(R Z5201 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1487 93),(R Z6735 u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2647,(R (R Z7450 u28 28) u80 80),Z2647,Z2647⟩,Z3878⟩,⟨⟨(R u7 Z710 7),(R Z5357 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z6834 u68 68),Z1773,Z1773⟩,⟨(R u57 Z2946 57),Z7714,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4422⟩,⟨⟨Z954,(R (R (R Z5624 u63 63) u107 107) u127 127),Z954,Z954⟩,⟨Z2024,Z7039,Z2024,Z2024⟩,Z3372,Z4926⟩⟩,⟨⟨⟨Z291,(R Z5100 u84 84),Z291,Z291⟩,⟨Z1235,(R (R Z5833 u109 109) u117 117),Z1235,Z1235⟩,⟨(R Z2477 u64 64),Z7244,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3750⟩,⟨⟨(R u12 Z500 12),Z5245,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u93 Z1582 93),(R Z6752 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7494,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u12 Z764 12),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6867 u52 52) u68 68),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u57 Z3022 57),(R Z7760 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4528⟩,⟨⟨(R Z1044 u29 29),Z5658,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2081 u120 120),Z7061,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3443,(R Z4958 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4983 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R Z5673 u107 107),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7068 u80 80),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3470⟩,⟨⟨Z296,(R (R Z5119 u84 84) u109 109),Z296,Z296⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5845,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2486,(R Z7254 u28 28),Z2486,Z2486⟩,Z3763⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5251,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1604 u127 127),(R Z6758 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2735,(R Z7512 u28 28),Z2735,Z2735⟩,(R Z4130 u84 84)⟩,⟨⟨(R u12 Z776 12),(R (R Z5404 u90 90) u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1850,(R (R Z6876 u52 52) u68 68),Z1850,Z1850⟩,⟨(R u121 Z3048 121),(R Z7767 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5023 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R (R Z5717 u107 107) u109 109),Z1121,Z1121⟩,⟨Z2248,Z7124,Z2248,Z2248⟩,Z3519⟩,⟨⟨(R u71 Z330 71),(R (R Z5159 u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z5963 u68 68),Z1372,Z1372⟩,⟨(R u121 Z2541 121),(R Z7294 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3808⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5288 u109 109) u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1658 u80 80),(R (R Z6782 u68 68) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 Z2815 126),Z7581,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z5463 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1948,Z6919,Z1948,Z1948⟩,⟨(R Z3118 u122 122),(R Z7846 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2316,(R Z7170 u52 52),Z2316,Z2316⟩,Z3570⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1393,(R Z6714 u68 68),Z1393,Z1393⟩,⟨(R Z2608 u122 122),(R (R Z7421 u52 52) u80 80),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3861⟩,⟨⟨(R Z675 u30 30),(R (R Z5318 u90 90) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u98 Z1750 98),(R Z6806 u68 68),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u56 Z2888 56),(R Z7641 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R Z913 u84 84),(R Z5504 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6980 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3303 126),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5082 u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1200 56),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7204,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3696⟩,⟨⟨(R u12 Z443 12),Z5211,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6741 u68 68),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2659,(R Z7471 u80 80),Z2659,Z2659⟩,(R (R Z3971 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5366 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),(R (R Z6842 u28 28) u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2957 121),(R Z7732 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4478 u107 107)⟩,⟨⟨(R Z968 u84 84),(R Z5634 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u56 Z2047 56),Z7047,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3380,(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4991,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5682 u109 109),Z1088,Z1088⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7073 u80 80),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3488⟩,⟨⟨(R u7 Z317 7),(R Z5125 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1312 u28 28),(R (R Z5852 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2502 u80 80) u110 110),Z7274,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3778⟩,⟨⟨(R u12 Z547 12),Z5261,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6762 u52 52) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2744,(R Z7524 u28 28),Z2744,Z2744⟩,(R Z4139 u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1869 u68 68),(R (R Z6881 u52 52) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7824,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5030 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1126,(R (R Z5721 u107 107) u117 117),Z1126,Z1126⟩,⟨(R u12 Z2252 12),(R Z7143 u52 52),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3528⟩,⟨⟨(R u7 Z335 7),(R (R Z5166 u84 84) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1377,Z6151,Z1377,Z1377⟩,⟨(R Z2556 u117 117),(R Z7355 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3827⟩,⟨⟨(R Z623 u29 29),(R Z5294 u117 117),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z6788 u68 68) u80 80),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2825,Z7587,Z2825,Z2825⟩,Z4206⟩,⟨⟨Z871,(R Z5476 u107 107),Z871,Z871⟩,⟨(R u98 Z1956 98),(R Z6932 u80 80),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R Z3123 u122 122),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5752 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2356 62),(R Z7188 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3613⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6719 u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2635 u52 52),(R Z7440 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩,⟨⟨Z695,(R (R (R Z5326 u63 63) u90 90) u127 127),Z695,Z695⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6814 u68 68),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7690 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨Z917,(R (R Z5597 u63 63) u127 127),Z917,Z917⟩,⟨(R u71 Z2013 71),(R (R Z6999 u28 28) u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3321,(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5090 u84 84),Z267,Z267⟩,⟨Z1222,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1222,Z1222⟩,⟨Z2456,Z7216,Z2456,Z2456⟩,Z3724⟩,⟨⟨(R u106 Z473 106),(R Z5218 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 Z1541 126),(R Z6745 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2663,(R (R Z7481 u52 52) u80 80),Z2663,Z2663⟩,Z4056⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7749 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4490⟩,⟨⟨Z976,(R Z5643 u117 117),Z976,Z976⟩,⟨Z2067,(R Z7051 u52 52),Z2067,Z2067⟩,Z3388,(R (R Z4943 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5000,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1102 u30 30),Z5691,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2196,(R Z7079 u80 80),Z2196,Z2196⟩,Z3500⟩,⟨⟨(R u71 Z321 71),(R (R Z5140 u84 84) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1358,Z1358⟩,⟨Z2507,Z7283,Z2507,Z2507⟩,Z3784⟩,⟨⟨(R u12 Z553 12),(R (R Z5267 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1637,(R (R Z6769 u28 28) u68 68),Z1637,Z1637⟩,⟨(R u62 Z2780 62),Z7547,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5445 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6887,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3104,Z7829,Z3104,Z3104⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5037,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5728 u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2262 12),Z7155,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R Z5172 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,(R Z6395 u52 52),Z1384,Z1384⟩,⟨(R (R Z2584 u34 34) u52 52),(R Z7398 u80 80),(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,Z3832⟩,⟨⟨Z652,(R (R Z5302 u63 63) u127 127),Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z6792 u68 68) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2837,(R (R Z7595 u28 28) u52 52),Z2837,Z2837⟩,Z4226⟩,⟨⟨Z879,(R (R Z5484 u109 109) u117 117),Z879,Z879⟩,⟨Z1966,(R Z6940 u80 80),Z1966,Z1966⟩,(R u62 Z3182 62),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2368 62),(R Z7193 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3618⟩,⟨⟨(R u65 Z421 65),(R Z5197 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1476 93),(R Z6732 u68 68),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2644,(R (R Z7447 u28 28) u80 80),Z2644,Z2644⟩,Z3875⟩,⟨⟨(R Z703 u110 110),(R Z5352 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1768,(R Z6825 u68 68),Z1768,Z1768⟩,⟨(R u57 Z2941 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4339 u109 109)⟩,⟨⟨Z938,(R (R Z5607 u63 63) u127 127),Z938,Z938⟩,⟨(R u71 Z2021 71),Z7031,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3337,(R Z4921 u90 90)⟩⟩,⟨⟨⟨Z287,(R Z5096 u84 84),Z287,Z287⟩,⟨(R Z1232 u120 120),(R (R Z5824 u109 109) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2469,(R Z7225 u52 52),Z2469,Z2469⟩,Z3738⟩,⟨⟨(R u12 Z496 12),(R Z5238 u107 107),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z6749 u68 68) u80 80),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2700,(R (R Z7486 u52 52) u80 80),Z2700,Z2700⟩,Z4094⟩,⟨⟨(R Z754 u80 80),(R (R Z5388 u90 90) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1827,(R Z6864 u68 68),Z1827,Z1827⟩,⟨Z3018,(R Z7754 u28 28),Z3018,Z3018⟩,(R Z4518 u107 107)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5654 u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2078,Z7057,Z2078,Z2078⟩,Z3437,(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5006,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z5701 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2209,(R Z7097 u28 28),Z2209,Z2209⟩,Z3510⟩,⟨⟨(R u71 Z326 71),(R (R Z5144 u84 84) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2516 57),Z7289,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3801⟩,⟨⟨(R u12 Z561 12),(R (R Z5281 u107 107) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1653 u80 80),(R Z6776 u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7559 u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5455 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1926,Z6896,Z1926,Z1926⟩,⟨Z3114,(R Z7838 u52 52),Z3114,Z3114⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5047 u117 117),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1141 7),Z5736,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2285,(R Z7161 u52 52),Z2285,Z2285⟩,Z3563⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R Z6555 u28 28),Z1389,Z1389⟩,⟨(R u98 Z2598 98),(R Z7412 u80 80),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3854⟩,⟨⟨Z663,(R (R (R Z5309 u63 63) u117 117) u127 127),Z663,Z663⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z6799 u68 68),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7623,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z897,(R (R Z5493 u63 63) u127 127),Z897,Z897⟩,⟨(R u7 Z1987 7),Z6954,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3203 126),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5077 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1189 56),(R Z5800 u107 107),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2426 u63 63),(R Z7199 u80 80),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3656⟩,⟨⟨(R u65 Z428 65),(R (R Z5204 u90 90) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6736 u68 68),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2648,(R (R (R Z7451 u28 28) u52 52) u80 80),Z2648,Z2648⟩,Z3879⟩,⟨⟨(R u7 Z713 7),(R Z5358 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,(R Z6835 u68 68),Z1779,Z1779⟩,⟨(R u57 Z2947 57),Z7715,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4427⟩,⟨⟨Z958,(R Z5626 u109 109),Z958,Z958⟩,⟨Z2030,Z7040,Z2030,Z2030⟩,Z3373,(R Z4928 u107 107)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5101 u63 63) u84 84) u127 127),Z292,Z292⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2478 u64 64),(R Z7250 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3756⟩,⟨⟨(R u12 Z503 12),(R (R Z5246 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1584,(R Z6753 u68 68),Z1584,Z1584⟩,⟨(R (R Z2715 u84 84) u120 120),Z7496,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u12 Z770 12),(R Z5397 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u98 Z1845 98),(R Z6870 u68 68),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z3032 57),(R (R Z7761 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4530⟩,⟨⟨Z1046,(R Z5659 u117 117),Z1046,Z1046⟩,⟨(R Z2082 u120 120),Z7063,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3447,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4985,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R (R Z5676 u107 107) u117 117),Z1077,Z1077⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7069 u80 80),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3471⟩,⟨⟨Z297,(R Z5120 u84 84),Z297,Z297⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5846 u63 63) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2488,(R (R Z7255 u28 28) u52 52),Z2488,Z2488⟩,Z3764⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5256,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1606,(R Z6759 u68 68),Z1606,Z1606⟩,⟨Z2740,Z7515,Z2740,Z2740⟩,(R Z4131 u84 84)⟩,⟨⟨(R u12 Z777 12),(R Z5406 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u98 Z1856 98),(R Z6878 u68 68),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u121 Z3059 121),(R (R Z7768 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5024 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1123,(R Z5718 u107 107),Z1123,Z1123⟩,⟨(R u12 Z2249 12),(R Z7126 u52 52),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3521⟩,⟨⟨(R u71 Z331 71),(R (R Z5163 u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,Z6103,Z1373,Z1373⟩,⟨(R u121 Z2542 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩,⟨⟨Z599,(R Z5290 u109 109),Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),Z7583,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩,⟨⟨Z859,(R (R Z5473 u107 107) u109 109),Z859,Z859⟩,⟨(R Z1950 u34 34),(R Z6922 u28 28),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z3119 u122 122),(R Z7849 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5060 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2318,(R Z7172 u52 52),Z2318,Z2318⟩,Z3572⟩,⟨⟨Z387,(R (R Z5183 u84 84) u117 117),Z387,Z387⟩,⟨Z1427,(R Z6715 u68 68),Z1427,Z1427⟩,⟨Z2613,(R Z7428 u80 80),Z2613,Z2613⟩,Z3862⟩,⟨⟨(R Z676 u30 30),(R Z5320 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R Z6808 u28 28) u68 68),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u56 Z2894 56),(R Z7648 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6986,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3306 126),(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5083 u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1202 56),(R (R Z5807 u107 107) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7211,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3716⟩,⟨⟨(R u12 Z452 12),(R Z5213 u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6742 u68 68),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2660,(R (R Z7472 u52 52) u80 80),Z2660,Z2660⟩,(R Z4050 u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z5367 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,(R (R Z6843 u28 28) u68 68),Z1814,Z1814⟩,⟨(R u121 Z2961 121),(R Z7737 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4480 u107 107)⟩,⟨⟨Z969,(R (R Z5637 u63 63) u127 127),Z969,Z969⟩,⟨Z2052,Z7048,Z2052,Z2052⟩,Z3382,(R Z4939 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4993 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5686 u63 63) u109 109) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z7075 u80 80),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3489⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5853 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7276 u52 52),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3780⟩,⟨⟨(R u12 Z548 12),Z5262,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6763 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2772,(R Z7526 u28 28),Z2772,Z2772⟩,(R Z4142 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,(R (R Z6883 u52 52) u68 68),Z1874,Z1874⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7825 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5032 u109 109) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1127,Z1127⟩,⟨Z2259,Z7152,Z2259,Z2259⟩,Z3530⟩,⟨⟨(R u7 Z336 7),(R (R Z5167 u84 84) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,(R Z6175 u80 80),Z1378,Z1378⟩,⟨Z2560,(R Z7357 u28 28),Z2560,Z2560⟩,Z3828⟩,⟨⟨(R u93 Z628 93),(R (R Z5297 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z6789 u68 68) u80 80),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u56 Z2826 56),(R Z7592 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4211⟩,⟨⟨Z873,(R (R Z5477 u107 107) u117 117),Z873,Z873⟩,⟨(R u98 Z1957 98),(R Z6933 u80 80),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5067 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5789 u107 107) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2358 62),(R Z7189 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3615⟩,⟨⟨(R u1 Z398 1),(R Z5193 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6725 u68 68),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2640,(R (R Z7442 u52 52) u80 80),Z2640,Z2640⟩,Z3868⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5345 u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z6815 u68 68),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7692 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨Z926,(R Z5600 u109 109),Z926,Z926⟩,⟨(R u71 Z2016 71),Z7003,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326,(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5091 u84 84),Z268,Z268⟩,⟨(R Z1229 u84 84),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2459,Z7220,Z2459,Z2459⟩,Z3733⟩,⟨⟨(R u106 Z484 106),Z5220,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1542 126),(R (R Z6746 u52 52) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2664,(R Z7483 u80 80),Z2664,Z2664⟩,Z4063⟩,⟨⟨(R u71 Z748 71),(R (R Z5383 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R (R Z6847 u28 28) u68 68),Z1818,Z1818⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4494⟩,⟨⟨Z982,(R (R Z5646 u63 63) u127 127),Z982,Z982⟩,⟨Z2071,Z7054,Z2071,Z2071⟩,Z3415,(R (R Z4944 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5001 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,(R (R Z5692 u63 63) u127 127),Z1106,Z1106⟩,⟨Z2198,(R (R Z7080 u52 52) u80 80),Z2198,Z2198⟩,Z3501⟩,⟨⟨(R u71 Z322 71),(R Z5141 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1361,(R (R Z5862 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u57 Z2509 57),Z7284,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨(R u12 Z555 12),(R Z5278 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1641,(R Z6772 u68 68),Z1641,Z1641⟩,⟨(R u62 Z2781 62),Z7548,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4159 u84 84) u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z5446 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6888,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3105,(R Z7830 u52 52),Z3105,Z3105⟩,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5038 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z5730 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2279 106),(R Z7156 u52 52),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3546⟩,⟨⟨(R u7 Z341 7),(R Z5173 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1385,(R Z6495 u28 28),Z1385,Z1385⟩,⟨(R (R Z2586 u34 34) u52 52),(R Z7400 u80 80),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,Z3833⟩,⟨⟨Z653,(R Z5303 u117 117),Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z6793 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2838,Z7613,Z2838,Z2838⟩,Z4228⟩,⟨⟨Z882,(R (R (R Z5487 u63 63) u109 109) u127 127),Z882,Z882⟩,⟨(R u98 Z1969 98),(R Z6942 u80 80),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u62 Z3191 62),(R (R (R Z4717 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5073 u84 84) u90 90),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1174 71),(R Z5796 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,(R Z7195 u80 80),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u65 Z422 65),(R (R Z5199 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1481 93),(R (R Z6733 u68 68) u80 80),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2645,(R (R Z7448 u28 28) u80 80),Z2645,Z2645⟩,Z3876⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5354 u90 90) u107 107),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1770,(R (R Z6829 u28 28) u68 68),Z1770,Z1770⟩,⟨(R u57 Z2942 57),(R Z7696 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4342⟩,⟨⟨Z940,(R (R Z5617 u107 107) u109 109),Z940,Z940⟩,⟨(R u71 Z2022 71),Z7037,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351,Z4924⟩⟩,⟨⟨⟨Z288,(R Z5097 u84 84),Z288,Z288⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2472,Z7234,Z2472,Z2472⟩,Z3739⟩,⟨⟨(R u12 Z497 12),Z5240,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u93 Z1580 93),(R Z6750 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2706,(R (R Z7488 u52 52) u80 80),Z2706,Z2706⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u12 Z759 12),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1836,(R Z6865 u68 68),Z1836,Z1836⟩,⟨(R u57 Z3020 57),(R Z7755 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4523 u109 109)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5655 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2079 u120 120),(R Z7058 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3439,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5011 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,(R Z5703 u117 117),Z1115,Z1115⟩,⟨Z2212,Z7102,Z2212,Z2212⟩,Z3512⟩,⟨⟨(R u71 Z327 71),(R Z5146 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1368,(R Z5957 u68 68),Z1368,Z1368⟩,⟨(R u57 Z2518 57),(R Z7290 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨(R u12 Z564 12),(R Z5283 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1655 u80 80),(R (R Z6777 u52 52) u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 Z2789 62),Z7561,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5456 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z6902 u80 80),Z1928,Z1928⟩,⟨Z3115,(R Z7840 u52 52),Z3115,Z3115⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1143 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7163,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3564⟩,⟨⟨(R u71 Z363 71),(R Z5178 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,(R Z6559 u28 28),Z1390,Z1390⟩,⟨Z2599,(R (R Z7413 u28 28) u80 80),Z2599,Z2599⟩,Z3858⟩,⟨⟨Z665,(R (R Z5312 u63 63) u127 127),Z665,Z665⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z6801 u68 68),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7627,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4266 u90 90)⟩,⟨⟨Z909,Z5494,Z909,Z909⟩,⟨(R u7 Z1990 7),(R Z6957 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3208 126),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1193,Z1193⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z7200 u52 52) u80 80),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3672⟩,⟨⟨(R u65 Z430 65),(R Z5206 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6737 u68 68),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2649,(R (R Z7459 u52 52) u80 80),Z2649,Z2649⟩,Z3881⟩,⟨⟨(R u7 Z714 7),(R Z5361 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1782,(R Z6836 u68 68),Z1782,Z1782⟩,⟨(R u57 Z2948 57),Z7723,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4434 u107 107)⟩,⟨⟨(R Z964 u84 84),(R Z5630 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2041,Z7042,Z2041,Z2041⟩,Z3375,(R Z4929 u109 109)⟩⟩,⟨⟨⟨Z293,(R Z5115 u84 84),Z293,Z293⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2479 u64 64),(R Z7251 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3759⟩,⟨⟨Z519,Z5247,Z519,Z519⟩,⟨Z1585,(R (R Z6754 u28 28) u68 68),Z1585,Z1585⟩,⟨(R Z2716 u84 84),Z7497,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R u12 Z771 12),(R (R Z5399 u90 90) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u98 Z1846 98),(R (R Z6872 u52 52) u68 68),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z3033 57),(R Z7763 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u93 Z1054 93),Z5661,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2083,Z7064,Z2083,Z2083⟩,Z3451,(R (R Z4965 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22996 ok22996)
