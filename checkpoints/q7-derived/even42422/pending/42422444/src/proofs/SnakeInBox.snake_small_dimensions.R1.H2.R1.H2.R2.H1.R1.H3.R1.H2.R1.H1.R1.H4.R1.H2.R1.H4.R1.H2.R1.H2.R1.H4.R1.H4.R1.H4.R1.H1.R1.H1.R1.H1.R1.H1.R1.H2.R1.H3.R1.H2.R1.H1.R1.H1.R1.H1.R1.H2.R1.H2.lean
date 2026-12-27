import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29384 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348502523956) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 837764094731173932) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695943) (lf 1130514566271811592) (lf 1695943) (lf 1695943)) (node (lf 1121531562716496056) (lf 891803990382395414) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 24740957921293) (lf 7114276871) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703017) (lf 13422362676) (lf 3288703017) (lf 3288703017)) (node (lf 51133398212635) (lf 1130514567882424352) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277083) (lf 999900283486847014) (lf 3277083) (lf 3277083))) (node (node (lf 10182836931262867980292) (lf 8264961085922410414108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356244527) (lf 112162668904506) (lf 35738356244527) (lf 35738356244527)) (node (lf 65428391780391) (lf 1130525566756962392) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342667) (lf 8191327250706466537534) (lf 3342667) (lf 3342667))) (node (node (lf 846763051944411276) (lf 126450682724392) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 1008918473160212556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960527) (lf 7969885227341442498568) (lf 7449960527) (lf 7449960527)) (lf 85770967089180))) (node (node (node (lf 1204359) (lf 100062672109579) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 109962706092076) (lf 7046766601) (lf 7046766601)) (node (lf 123159128408264) (lf 1130534357749841932) (lf 123159128408264) (lf 123159128408264)) (node (lf 17249018081) (lf 972881979022753814) (lf 17249018081) (lf 17249018081))) (node (node (lf 7527046280383705464964) (lf 15301959780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 1035953265466703924) (lf 12282388643) (lf 12282388643)) (node (lf 53332690001999) (lf 1130531060959739942) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162411) (lf 8560081977201117233194) (lf 3162411) (lf 3162411))) (node (node (lf 10805747849) (lf 864776897476165660) (lf 10805747849) (lf 10805747849)) (node (lf 105015844192414) (lf 12483117114) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047274597) (lf 8191020976244990836744) (lf 7047274597) (lf 7047274597)) (lf 3318163)) (node (node (lf 12819095707) (lf 105559156588584) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 123152416637014) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317388120112) (lf 6272613637970259607564) (lf 202317388120112) (lf 202317388120112)) (lf 94567328481320))) (node (node (node (lf 4630618117) (lf 105562176667712) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 1720468) (lf 138000520839190) (lf 1720468) (lf 1720468)) (node (lf 3482023) (lf 828755800259641370) (lf 3482023) (lf 3482023))) (node (node (lf 1695879) (lf 819740897712603164) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 105565330604086) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321433) (lf 1130514568956166192) (lf 15101321433) (lf 15101321433)) (node (lf 3522869) (lf 972874282441408560) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 1026906483659063324) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 105560230543424) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899593) (lf 828753600028393480) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 15101075617) (lf 7114276904) (lf 15101075617) (lf 15101075617)) (node (lf 1044953874296258696) (lf 16643981402) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2056403) (lf 891789696731480076) (lf 2056403) (lf 2056403)) (lf 9329000488))) (node (node (node (lf 40134926016521) (lf 1117004867103031372) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674252) (lf 12214255668) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 66526963769417) (lf 1130507970409906202) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 972865486348386336) (lf 3260687) (lf 3260687))) (node (node (lf 11879587985) (lf 774704904928591900) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957909018) (lf 8412724203990356328502) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007331) (lf 1130522266477199422) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 1044943977549987910) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 819749693805658152) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 112163608428616) (lf 14161600707) (lf 14161600707)) (node (lf 1941613) (lf 8781442887394336833544) (lf 1941613) (lf 1941613)) (lf 3506553)) (node (node (lf 3557138473) (lf 1008900880973856812) (lf 3557138473) (lf 3557138473)) (node (lf 113263322349706) (lf 138000521404464) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130743) (lf 891813891221798932) (lf 16712130743) (lf 16712130743)) (lf 1008900883859898412)))) (node (node (node (node (lf 548871) (lf 425995) (lf 548871) (lf 548871)) (node (lf 126455045701766) (lf 102266124582956) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 137998104707084) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 855780690384781334) (lf 1007707) (lf 1007707))) (node (node (lf 80999653353768227677749252) (lf 737291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 112157300195380) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584825608357357961290) (lf 1130496976098770982) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 7969849215037097885734) (lf 3490077) (lf 3490077))) (node (node (lf 1220755) (lf 100066027552796) (lf 1220755) (lf 1220755)) (node (lf 34638576148527) (lf 102261695627322) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608643239) (lf 1071984262515638376) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 999917870841004100) (lf 3490135) (lf 3490135))) (node (node (lf 2214846487) (lf 100061329932328) (lf 2214846487) (lf 2214846487)) (node (lf 127007083520195) (lf 9150593979034708475980) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076833871) (lf 8191327221019652587528) (lf 61030076833871) (lf 61030076833871)) (lf 837755301926486044))) (node (node (node (lf 1597579) (lf 12214919222) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 9150503889449974857772) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159128375440) (lf 1130494775867523092) (lf 123159128375440) (lf 123159128375440)) (node (lf 3162371) (lf 118753161936918) (lf 3162371) (lf 3162371))) (node (node (lf 253963) (lf 15435874315) (lf 253963) (lf 253963)) (node (lf 1499191) (lf 15435874356) (lf 1499191) (lf 1499191)) (node (lf 123160269275294) (lf 1130507971483648042) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391789) (lf 101166881472560) (lf 3391789) (lf 3391789))) (node (node (lf 14563844233) (lf 8265042150715703230492) (lf 14563844233) (lf 14563844233)) (node (lf 175926223028272) (lf 8265042170506912530496) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500754985) (lf 855758700152012808) (lf 66527500754985) (lf 66527500754985)) (lf 3514795)) (node (node (lf 1318945) (lf 12885426216) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 15435874390) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007715) (lf 828755799320117260) (lf 1007715) (lf 1007715)) (lf 102263909990440))) (node (node (node (lf 9463472261) (lf 12886007872) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 125355869110316) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106488855) (lf 138001997414422) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 1044936278955327514) (lf 3227913) (lf 3227913))) (node (node (lf 1140957193) (lf 85767947091996) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974287311026) (lf 918834385582129206) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 17248821465) (lf 1130531061630828592) (lf 17248821465) (lf 17248821465)) (node (lf 3440955) (lf 8781541988576371720240) (lf 3440955) (lf 3440955))) (node (node (lf 50031738707987) (lf 8412724189696705167388) (lf 50031738707987) (lf 50031738707987)) (node (lf 9445602264933595545760) (lf 123158187999296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355080093896) (lf 7969741112153366380552) (lf 136355080093896) (lf 136355080093896)) (lf 3457393)) (node (node (lf 352291) (lf 15033172008) (lf 352291) (lf 352291)) (node (lf 58829040083011) (lf 15033253984) (lf 58829040083011) (lf 58829040083011)) (node (lf 1728691) (lf 8191327223218675843084) (lf 1728691) (lf 1728691)) (lf 1105960))) (node (node (node (lf 9740205152082650513412) (lf 123154362794070) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228259887) (lf 1116994970222805044) (lf 4228259887) (lf 4228259887)) (node (lf 15101272265) (lf 1130522264061280282) (lf 15101272265) (lf 15101272265)) (node (lf 3195157) (lf 8560054953404329705510) (lf 3195157) (lf 3195157))) (node (node (lf 1543675923) (lf 864776894657495068) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 125356540198966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280644) (lf 138001997414468) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 999917876880851032) (lf 3162439) (lf 3162439))) (node (node (lf 10478164982626875818004) (lf 1026915279751708712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1017928978064261315) (lf 109958277054536) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 7315742765) (lf 1044936277747367944) (lf 7315742765) (lf 7315742765)) (lf 3375485)) (node (node (lf 6778429481) (lf 11543150636) (lf 6778429481) (lf 6778429481)) (node (lf 15906480331) (lf 138004682154094) (lf 15906480331) (lf 15906480331)) (node (lf 1693419988264583272) (lf 7969885233938512265236) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116987274916986924)))) (node (node (node (node (lf 548899) (lf 100064618528822) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 8486367059599694495788) (lf 3288670247) (lf 3288670247)) (node (lf 16040845519) (lf 1130496974353940492) (lf 16040845519) (lf 16040845519)) (node (lf 1711434936395595868) (lf 1044931877552914454) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81000834017453136196747268) (lf 15033171979) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879678096) (lf 125351037157428) (lf 11879678096) (lf 11879678096)) (node (lf 6510321755) (lf 101166210834470) (lf 6510321755) (lf 6510321755)) (node (lf 3244321) (lf 972868784883269670) (lf 3244321) (lf 3244321))) (node (node (lf 10537312389) (lf 837755299711893532) (lf 10537312389) (lf 10537312389)) (node (lf 11732417495893667069982) (lf 12482986042) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407143297191) (lf 7010393326728413020168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 8781695123058330501190) (lf 3342681) (lf 3342681))) (node (node (lf 4228112411) (lf 100062672109608) (lf 4228112411) (lf 4228112411)) (node (lf 1035937878814244998) (lf 126457528238156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040902862) (lf 7453151215494289850380) (lf 16040902862) (lf 16040902862)) (lf 1026906486007955484))) (node (node (node (lf 7158066364012550996100) (lf 102263910219834) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 94565114232876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586627) (lf 1130512368053829652) (lf 6107586627) (lf 6107586627)) (node (lf 3227907) (lf 999917870841004054) (lf 3227907) (lf 3227907))) (node (node (lf 81605370723245044590002182) (lf 868363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 8264979114614571089974) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966964382) (lf 1130522265135022122) (lf 14966964382) (lf 14966964382)) (node (lf 3211569) (lf 1044936280431722544) (lf 3211569) (lf 3211569))) (node (node (lf 14564139169) (lf 918820091930968092) (lf 14564139169) (lf 14564139169)) (node (lf 106115691421881) (lf 8265060184905422045248) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500738601) (lf 6125012661583527231496) (lf 66527500738601) (lf 66527500738601)) (lf 3359079)) (node (node (lf 10625756950164884652048) (lf 1008918473160097832) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15638012103) (lf 123152416637018) (lf 15638012103) (lf 15638012103)) (node (lf 811059) (lf 8560054939110678544396) (lf 811059) (lf 811059)) (lf 9060433960))) (node (node (node (lf 73735) (lf 109960223178824) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 136350985551916) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 138004279394326) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 8191327230915257237530) (lf 3178765) (lf 3178765))) (node (node (lf 3288473609) (lf 10469310492) (lf 3288473609) (lf 3288473609)) (node (lf 12953526455) (lf 100061598629942) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 138001998348358) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 972881985465417790) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897410068490) (lf 123155772080156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 126456722931776) (lf 1597507) (lf 1597507)) (node (lf 59930564976683) (lf 7010528434717234380808) (lf 59930564976683) (lf 59930564976683)) (lf 3391859)) (node (node (lf 11476983971) (lf 15435874344) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1117018059967381604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958517) (lf 6125012668180596998164) (lf 958517) (lf 958517)) (lf 819749699241558060))) (node (node (node (lf 221195) (lf 126450683002891) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 105559156588596) (lf 7449468971) (lf 7449468971)) (node (lf 1777865) (lf 1130534358689366042) (lf 1777865) (lf 1777865)) (node (lf 3211543) (lf 7969786164642314584102) (lf 3211543) (lf 3211543))) (node (node (lf 3422740499) (lf 1008892084880834588) (lf 3422740499) (lf 3422740499)) (node (lf 12953559227) (lf 864793389076840506) (lf 12953559227) (lf 12953559227)) (node (lf 15839568098) (lf 1130522267014070342) (lf 15839568098) (lf 15839568098)) (node (lf 3293511) (lf 1071978769453793374) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397525) (lf 11543085096) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953832472922519257092) (lf 125357748158536) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693645) (lf 7453340364479616499720) (lf 7315693645) (lf 7315693645)) (lf 3473789)) (node (node (lf 6778429445) (lf 8264961094718503436332) (lf 6778429445) (lf 6778429445)) (node (lf 1695823) (lf 1130488177992351752) (lf 1695823) (lf 1695823)) (node (lf 136905775456441) (lf 101165404733462) (lf 136905775456441) (lf 136905775456441)) (lf 100064886702132)))) (node (node (node (node (lf 1204357) (lf 1026920779659116598) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 900814489246040108) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101173961) (lf 1130512367516958732) (lf 15101173961) (lf 15101173961)) (node (lf 2105581) (lf 118759604551702) (lf 2105581) (lf 2105581))) (node (node (lf 112711552835717) (lf 1117018060974129252) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 125351037190196) (lf 3959857203) (lf 3959857203)) (node (lf 6510321693) (lf 1130512369261789222) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 828759099868315690) (lf 3227943) (lf 3227943))) (node (node (lf 10256777031044682629126) (lf 7527136358968959959068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144299327646) (lf 125356808634426) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9076843046387410583718) (lf 828743704423596040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473755)) (node (node (lf 6375858207) (lf 102261695397928) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 125351037190230) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976881) (lf 6125012663782550487052) (lf 7449976881) (lf 7449976881)) (lf 1116978478823964700))) (node (node (node (lf 73733) (lf 1116994971498381370) (lf 73733) (lf 73733)) (node (lf 94569476931722) (lf 94565114265644) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728659) (lf 137999044263958) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 6494001596149522546714) (lf 3293443) (lf 3293443))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 102266795671606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457348696) (lf 138001058758704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391797) (lf 7969849220534656024624) (lf 3391797) (lf 3391797))) (node (node (lf 118759605141652) (lf 85767947468828) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115557171377) (lf 105560230510656) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500509225) (lf 6125039683181291503624) (lf 66527500509225) (lf 66527500509225)) (lf 3391851)) (node (node (lf 15100813471) (lf 125351037157416) (lf 15100813471) (lf 15100813471)) (node (lf 15638143177) (lf 15301640282) (lf 15638143177) (lf 15638143177)) (node (lf 2023651) (lf 8560081960708442816524) (lf 2023651) (lf 2023651)) (lf 126452897726504))) (node (node (node (lf 1122439) (lf 1117002667811340360) (lf 1122439) (lf 1122439)) (node (lf 846773498580123788) (lf 100061329932340) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1777753) (lf 765696606900404250) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 1044936279357980704) (lf 3293453) (lf 3293453))) (node (node (lf 11879456909) (lf 7527046286976412385308) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 1008906378532306998) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 138004682702958) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 122058139484228) (lf 3440961) (lf 3440961))) (node (node (lf 837755303000948874) (lf 1035913683316555804) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033746499) (lf 918844281186779208) (lf 5033746499) (lf 5033746499)) (node (lf 58830516477995) (lf 792708305771692040) (lf 58830516477995) (lf 58830516477995)) (lf 3408249)) (node (node (lf 3557105699) (lf 864785690750517292) (lf 3557105699) (lf 3557105699)) (node (lf 927853687049044106) (lf 136354877866086) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798679) (lf 7010483405318030360596) (lf 7986798679) (lf 7986798679)) (lf 918828891312324652))) (node (node (node (lf 1269899) (lf 704523) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 12885426228) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 138001058627616) (lf 16711950553) (lf 16711950553)) (node (lf 3326231) (lf 101166210383910) (lf 3326231) (lf 3326231))) (node (node (lf 14161240211) (lf 6863008536317934354460) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 918836584336949306) (lf 12953559197) (lf 12953559197)) (node (lf 61029942616103) (lf 1130522267282505802) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 999903577189679166) (lf 3195211) (lf 3195211))) (node (node (lf 88521223348365) (lf 112155286732840) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 112156226535500) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 972852292208853000) (lf 15906676909) (lf 15906676909)) (lf 136348770959367)) (node (node (lf 56628540153895) (lf 9150404810258172526636) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 1130500272620437512) (lf 6375989319) (lf 6375989319)) (node (lf 136904835801273) (lf 1044923081459761174) (lf 136904835801273) (lf 136904835801273)) (lf 9060401204))))) (node (node (node (node (node (lf 286725) (lf 136348770959412) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 8412553061706957799468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 1130525561388253192) (lf 1827023) (lf 1827023)) (node (lf 1153058409375531192) (lf 999890383049900054) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 42333143965709) (lf 9329000538) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362477613) (lf 112155958018100) (lf 4362477613) (lf 4362477613)) (node (lf 52232909905947) (lf 1130522264463933472) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 1044936279760633894) (lf 3293467) (lf 3293467))) (node (node (lf 1243008891726479364) (lf 8412535038512355262492) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35738356244511) (lf 102260621885498) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808136231) (lf 1130534362850115672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 972886377069330500) (lf 3457357) (lf 3457357))) (node (node (lf 846764701413179532) (lf 136347495333928) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 98531217821732469624815622) (lf 112157300310092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960495) (lf 8191246156226359771144) (lf 7449960495) (lf 7449960495)) (lf 85771235524636))) (node (node (node (lf 1335431) (lf 100064887128118) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 918828888023990316) (lf 57727649128457) (lf 57727649128457)) (node (lf 1008919579920498832) (lf 137998641578004) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17249018049) (lf 999903577189629974) (lf 17249018049) (lf 17249018049))) (node (node (lf 7527046286980976582794) (lf 126453166194790) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 125351439925300) (lf 12550824099) (lf 12550824099)) (node (lf 12913153249393756454942) (lf 1130534359494672422) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 909828291207708714) (lf 3195179) (lf 3195179))) (node (node (lf 12416458901) (lf 105563585773596) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 136351925076026) (lf 1581121) (lf 1581121)) (node (lf 8121032807) (lf 693629111150755848) (lf 8121032807) (lf 8121032807)) (lf 3408225)) (node (node (lf 14966579355) (lf 1026926274868150312) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 15033172054) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007735) (lf 7010483400919983849484) (lf 1007735) (lf 1007735)) (lf 9060122664))) (node (node (node (lf 172037) (lf 105560230330375) (lf 172037) (lf 172037)) (node (lf 3288703019) (lf 8486529189186280128556) (lf 3288703019) (lf 3288703019)) (node (lf 1769620) (lf 16845832214) (lf 1769620) (lf 1769620)) (node (lf 3383707) (lf 7010555466210603302938) (lf 3383707) (lf 3383707))) (node (node (lf 1695903) (lf 837755296490520604) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 900819986804178998) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025179297) (lf 1130522265537675312) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359031) (lf 7969885249331675054128) (lf 3359031) (lf 3359031))) (node (node (lf 32437539397651) (lf 85769021243420) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197630113) (lf 12885639232) (lf 141300197630113) (lf 141300197630113)) (node (lf 1117020816129425608) (lf 7010510420318724866056) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375473)) (node (node (lf 8265006124671624773776) (lf 737320) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 1026943867457142880) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 972854491232108556) (lf 2056371) (lf 2056371)) (lf 136348502523944))) (node (node (node (lf 9740061023700435124228) (lf 13690830855) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877965025420) (lf 102260621656116) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12691900407449987498056) (lf 137999044608026) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293455) (lf 7969885240535582031904) (lf 3293455) (lf 3293455))) (node (node (lf 1319057) (lf 94568469331996) (lf 1319057) (lf 1319057)) (node (lf 11585104749883086422042) (lf 123157516910646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 1130525565012131902) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 1071965575314260038) (lf 3178821) (lf 3178821))) (node (node (lf 15944730714125) (lf 864785690750451752) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1026930672914841672) (lf 15235342531) (lf 15235342531)) (node (lf 893035) (lf 101164197117960) (lf 893035) (lf 893035)) (lf 3539321)) (node (node (lf 3020234757) (lf 1026915279751774252) (lf 3020234757) (lf 3020234757)) (node (lf 1679437) (lf 138001460928574) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 1044936278552674324) (lf 16577781943) (lf 16577781943)) (lf 1026915279751708683)))) (node (node (node (node (lf 286731) (lf 1138740) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 864785692227010604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 1130488178260787212) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 96761587040278) (lf 1007675) (lf 1007675))) (node (node (lf 81000833945388945089052676) (lf 1138778) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 13690830900) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961242) (lf 792724802137096230) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 8560145025396877279270) (lf 3522845) (lf 3522845))) (node (node (lf 10537312403) (lf 7084387479601361141788) (lf 10537312403) (lf 10537312403)) (node (lf 34638576148511) (lf 12482953274) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407277777095) (lf 1130534363923857512) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178841) (lf 1044953867785797700) (lf 3178841) (lf 3178841))) (node (node (lf 4228128799) (lf 1008906378532012072) (lf 4228128799) (lf 4228128799)) (node (lf 127007486189767) (lf 123158993305676) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076833839) (lf 8560262102494514708488) (lf 61030076833839) (lf 61030076833839)) (lf 900805696709787676))) (node (node (node (lf 1335443) (lf 12214951990) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 94564040491052) (lf 58827831894059) (lf 58827831894059)) (node (lf 123158994157712) (lf 1130496974890811412) (lf 123158994157712) (lf 123158994157712)) (node (lf 3187075) (lf 122052099473430) (lf 3187075) (lf 3187075))) (node (node (lf 385035) (lf 15436177510) (lf 385035) (lf 385035)) (node (lf 34638307680295) (lf 868404) (lf 34638307680295) (lf 34638307680295)) (node (lf 15034212510) (lf 138000118349866) (lf 15034212510) (lf 15034212510)) (node (lf 3457325) (lf 891813893100847152) (lf 3457325) (lf 3457325))) (node (node (lf 14564139157) (lf 9150485866255372320796) (lf 14564139157) (lf 14564139157)) (node (lf 175926223028256) (lf 109964048269376) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032805) (lf 891787497707847688) (lf 8121032805) (lf 8121032805)) (lf 3539297)) (node (node (lf 53330676293661) (lf 1035937872303685672) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745161) (lf 868438) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007699) (lf 7305676342096147333132) (lf 1007699) (lf 1007699)) (lf 109960223064104))) (node (node (node (lf 10000343173) (lf 12885426187) (lf 10000343173) (lf 10000343173)) (node (lf 3288702989) (lf 126455380754476) (lf 3288702989) (lf 3288702989)) (node (lf 52232641470535) (lf 138002265882646) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 855768596159643674) (lf 3260681) (lf 3260681))) (node (node (lf 2214731789) (lf 1008892084880736284) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675685277862) (lf 8265060179407863906358) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101272225) (lf 1071953476190060592) (lf 15101272225) (lf 15101272225)) (node (lf 3473723) (lf 8191327243009885143088) (lf 3473723) (lf 3473723))) (node (node (lf 85231410240267290920763402) (lf 8486511165991677591580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595480224) (lf 1026926275271098432) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136355080077512) (lf 8560036922513145774088) (lf 136355080077512) (lf 136355080077512)) (lf 3482023)) (node (node (lf 417827) (lf 1035953265466703912) (lf 417827) (lf 417827)) (node (lf 58829979623499) (lf 136354475212896) (lf 58829979623499) (lf 58829979623499)) (node (lf 1126035161941164210) (lf 8781623033578455236620) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 327691))) (node (node (node (lf 900799099506311300) (lf 123154631229526) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 12482723892) (lf 7449485359) (lf 7449485359)) (node (lf 16711950553) (lf 999883787524096026) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 8781415882289246978086) (lf 3227925) (lf 3227925))) (node (node (lf 1812111379) (lf 918820090991247388) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 126456051843126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 129757943210210) (lf 138003608223812) (lf 129757943210210) (lf 129757943210210)) (node (lf 3211591) (lf 1044953873154637912) (lf 3211591) (lf 3211591))) (node (node (lf 10478164982626875817996) (lf 1035922479140667432) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55530505150531) (lf 13422510152) (lf 55530505150531) (lf 55530505150531)) (node (lf 893029) (lf 1071957875511640072) (lf 893029) (lf 893029)) (lf 3391869)) (node (node (lf 6778331141) (lf 6863008545114027376684) (lf 6778331141) (lf 6778331141)) (node (lf 13758980237) (lf 1130480481410842632) (lf 13758980237) (lf 13758980237)) (node (lf 1693419988264583256) (lf 8191246162823429537812) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 11543085067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886964278) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 864785693569187884) (lf 2751782921) (lf 2751782921)) (node (lf 13893214409) (lf 1130500272888872972) (lf 13893214409) (lf 13893214409)) (node (lf 2105595) (lf 1071953475719790614) (lf 2105595) (lf 2105595))) (node (node (lf 112711552868493) (lf 15033524320) (lf 112711552868493) (lf 112711552868493)) (node (lf 12886352016) (lf 136347495612468) (lf 12886352016) (lf 12886352016)) (node (lf 6241869901) (lf 138001058676774) (lf 6241869901) (lf 6241869901)) (node (lf 3277089) (lf 7969885243834116915238) (lf 3277089) (lf 3277089))) (node (node (lf 47832446984211) (lf 9150422815860589019164) (lf 47832446984211) (lf 47832446984211)) (node (lf 11732412989545260630046) (lf 1008908578226700346) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076870068535266394310) (lf 7305541231908302716936) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 8781650089261079969866) (lf 3359067) (lf 3359067))) (node (node (lf 6375596059) (lf 1116992771199516712) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177416278150) (lf 1117004865827848268) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958094) (lf 693631310174011404) (lf 1958094) (lf 1958094)) (lf 1026906486276390940))) (node (node (node (lf 1089541) (lf 102263910252602) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 1116987273641639980) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586579) (lf 1130514567077117972) (lf 6107586579) (lf 6107586579)) (node (lf 3252619) (lf 6125039693076896153626) (lf 3252619) (lf 3252619))) (node (node (lf 1187979) (lf 1138794) (lf 1187979) (lf 1187979)) (node (lf 65425170161703) (lf 8412553067204515938358) (lf 65425170161703) (lf 65425170161703)) (node (lf 1843297) (lf 1130525563669954602) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 1071957878195994672) (lf 3244337) (lf 3244337))) (node (node (lf 14564139145) (lf 8265060165114212745244) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389105) (lf 918839884214009920) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032777) (lf 6493947543058389352456) (lf 8121032777) (lf 8121032777)) (lf 3424615)) (node (node (lf 10625756967207516225552) (lf 112157300195368) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490512009) (lf 1117015860944044122) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 828759097855049740) (lf 679987) (lf 679987)) (lf 9328869416))) (node (node (node (lf 188423) (lf 109960491647048) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 837769590141796404) (lf 103915460059277) (lf 103915460059277)) (node (lf 65427317907479) (lf 138004682096662) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195149) (lf 8781650062872800903194) (lf 3195149) (lf 3195149))) (node (node (lf 3288604689) (lf 774704901304713244) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 1008906378532274230) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 138002266783818) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 999903583229689918) (lf 3309887) (lf 3309887))) (node (node (lf 6862900449933387776138) (lf 1026906484061798428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 12885770304) (lf 4765294659) (lf 4765294659)) (node (lf 61030076801099) (lf 7305676339897124077576) (lf 61030076801099) (lf 61030076801099)) (lf 3424627)) (node (node (lf 12013854883) (lf 868392) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 15301689444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 6272586620770541846548) (lf 8121147495) (lf 8121147495)) (lf 819749699509993516))) (node (node (node (lf 352267) (lf 9329000534) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1008911876090232884) (lf 4228243495) (lf 4228243495)) (node (lf 2040025) (lf 1130494776672829472) (lf 2040025) (lf 2040025)) (node (lf 3227927) (lf 8560081975002093977638) (lf 3227927) (lf 3227927))) (node (node (lf 5570256915) (lf 1026906483658752028) (lf 5570256915) (lf 5570256915)) (node (lf 12685107373) (lf 864793390150582330) (lf 12685107373) (lf 12685107373)) (node (lf 15839592677) (lf 1130525565549002822) (lf 15839592677) (lf 15839592677)) (node (lf 3342663) (lf 1071984267011932264) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397517) (lf 100059182432296) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 126457259802696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693613) (lf 7969849198544423469064) (lf 7315693613) (lf 7315693613)) (lf 3506557)) (node (node (lf 10773348923201055637508) (lf 8412535047308448284716) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 5302214727) (lf 1130491476527284232) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185305) (lf 855768595756695574) (lf 141303956185305) (lf 141303956185305)) (lf 102263909990452)))) (node (node (node (node (lf 1335429) (lf 1026920779927552054) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 900814489514475564) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758963857) (lf 1130514566540247052) (lf 13758963857) (lf 13758963857)) (node (lf 2105533) (lf 122058139484182) (lf 2105533) (lf 2105533))) (node (node (lf 112711552966797) (lf 1117018061242564708) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187603) (lf 737332) (lf 3557187603) (lf 3557187603)) (node (lf 6241755165) (lf 1130514568285077542) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 7010555475006696325162) (lf 3260711) (lf 3260711))) (node (node (lf 10256777044238822162438) (lf 864776896133988380) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565935583414) (lf 1035930175990972474) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076870068535266164902) (lf 666607516205088776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139)) (node (node (lf 10805829787) (lf 1116994970222805032) (lf 10805829787) (lf 10805829787)) (node (lf 57729259987013) (lf 7114276950) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944113) (lf 6272586616372495335436) (lf 7449944113) (lf 7449944113)) (lf 10470088732))) (node (node (node (lf 4630585349) (lf 12483354682) (lf 4630585349) (lf 4630585349)) (node (lf 102266125508746) (lf 11543461932) (lf 102266125508746) (lf 102266125508746)) (node (lf 1769682) (lf 137999446966294) (lf 1769682) (lf 1769682)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 1302667) (lf 16644137080) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 7527136373262611120182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12986944728738600517664) (lf 1130507971886301232) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424565) (lf 8191210149419573297200) (lf 3424565) (lf 3424565))) (node (node (lf 118759605043336) (lf 1026906483659030556) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115557171361) (lf 12885606464) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835916005) (lf 6493974564656153624584) (lf 136904835916005) (lf 136904835916005)) (lf 3441003)) (node (node (lf 12953329821) (lf 704552) (lf 12953329821) (lf 12953329821)) (node (lf 14564270217) (lf 126450951569498) (lf 14564270217) (lf 14564270217)) (node (lf 2023635) (lf 8781442889593360089100) (lf 2023635) (lf 2023635)) (lf 126450682626059))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (node (lf 1062952877965025450) (lf 100061598367796) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 53332287348809) (lf 1130496975293464602) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 7969849211738563002400) (lf 3162383) (lf 3162383))) (node (node (lf 1187981) (lf 774704903854850076) (lf 1187981) (lf 1187981)) (node (lf 34638576115739) (lf 1035927976699183158) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789635) (lf 138001460527166) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 127555697705028) (lf 3473729) (lf 3473729))) (node (node (lf 837756402512576650) (lf 126454307012636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5570650179) (lf 8265060189303468556360) (lf 5570650179) (lf 5570650179)) (node (lf 109412288176133265261609034) (lf 7305703361494888349704) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424633)) (node (node (lf 6778331171) (lf 918828887084269612) (lf 6778331171) (lf 6778331171)) (node (lf 927853687049044106) (lf 16643981418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798647) (lf 7453205263087864905748) (lf 7986798647) (lf 7986798647)) (lf 94567060389932))) (node (node (node (lf 1400971) (lf 1138774) (lf 1400971) (lf 1400971)) (node (lf 26941189365801) (lf 109956934729780) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711885001) (lf 1130507970812559392) (lf 16711885001) (lf 16711885001)) (node (lf 3162395) (lf 891813892429758502) (lf 3162395) (lf 3162395))) (node (node (lf 945853788618653843) (lf 7084369465202851627036) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12684992669) (lf 918836584605384762) (lf 12684992669) (lf 12684992669)) (node (lf 57731273252903) (lf 1130525565817438282) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 7969885257028256448574) (lf 3244363) (lf 3244363))) (node (node (lf 720662262378037388) (lf 6040223784) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687899719) (lf 1008918473160179788) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906480301) (lf 999873890375729160) (lf 15906480301) (lf 15906480301)) (lf 85770966990876)) (node (node (lf 88858040197222780681601030) (lf 100067101294636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 138001058430984) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315186392) (lf 792724797103849494) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 9060433972))))) (node (node (node (node (node (lf 548869) (lf 425991) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 837764095804915756) (lf 127005875298467) (lf 127005875298467)) (node (lf 1958095) (lf 1130534357481406472) (lf 1958095) (lf 1958095)) (node (lf 2056315) (lf 792726996127137814) (lf 2056315) (lf 2056315))) (node (node (lf 42333143932933) (lf 136348770959450) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737416572945) (lf 112156226453556) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232909840411) (lf 1130525562998865952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 1071957877524906022) (lf 3375389) (lf 3375389))) (node (node (lf 10182836931262867980292) (lf 8486322014807327686684) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356211759) (lf 1008908577555529786) (lf 35738356211759) (lf 35738356211759)) (node (lf 108203214782563847118798918) (lf 1130531064717836382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277139) (lf 1044943972181000260) (lf 3277139) (lf 3277139))) (node (node (lf 1302559) (lf 426024) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 13690945612) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927759) (lf 8560181037701221892104) (lf 7449927759) (lf 7449927759)) (lf 819740903148535836))) (node (node (node (lf 1597575) (lf 1116992772206690358) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331929608) (lf 8265060173910305767468) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 113263389507728) (lf 1130488178797658132) (lf 113263389507728) (lf 113263389507728)) (node (lf 17248821441) (lf 1071961172301299734) (lf 17248821441) (lf 17248821441))) (node (node (lf 253969) (lf 1117019160754192486) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 1117018059967332404) (lf 12550824083) (lf 12550824083)) (node (lf 12913148743045081579550) (lf 1130500274902138922) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 1044936280029069354) (lf 3244331) (lf 3244331))) (node (node (lf 14563942549) (lf 7527172387765978988572) (lf 14563942549) (lf 14563942549)) (node (lf 35738356162593) (lf 7527172407557188288576) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274569) (lf 747672307484508168) (lf 7047274569) (lf 7047274569)) (lf 3440993)) (node (node (lf 14966841503) (lf 105560230330408) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745221) (lf 125351439925334) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 7453205258689818394636) (lf 974947) (lf 974947)) (lf 9328558120))) (node (node (node (lf 4630683653) (lf 105560230330379) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 138001460477974) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 8560081968405024210970) (lf 3178761) (lf 3178761))) (node (node (lf 927828394321723526) (lf 918820090991149084) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 855785096552530086) (lf 8265042165009354391606) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 17248821471) (lf 1130525564072607792) (lf 17248821471) (lf 17248821471)) (node (lf 3359035) (lf 8191246178216592326704) (lf 3359035) (lf 3359035))) (node (node (lf 50029725442067) (lf 1116978477548650524) (lf 50029725442067) (lf 50029725442067)) (node (lf 7121298999747529801888) (lf 8412724209487914467392) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136355080093924) (lf 7305658325498614562824) (lf 136355080093924) (lf 136355080093924)) (lf 3408241)) (node (node (lf 1335331) (lf 1026943867054456872) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 125359358771296) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 1071933684510654476) (lf 1859795) (lf 1859795)) (lf 136348770959400))) (node (node (node (lf 9740205138888510980100) (lf 13690830859) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 1008908577555300404) (lf 3288719403) (lf 3288719403)) (node (lf 1549291054346977352) (lf 1130512368456482842) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326223) (lf 8191327234213792120864) (lf 3326223) (lf 3326223))) (node (node (lf 1450129) (lf 819740897712701468) (lf 1450129) (lf 1450129)) (node (lf 105015911211163) (lf 1026920777712959542) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806341) (lf 1130531062570352702) (lf 6778806341) (lf 6778806341)) (node (lf 3195205) (lf 999910180299456586) (lf 3195205) (lf 3195205))) (node (node (lf 18143888187405) (lf 94563771711528) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 109958277021768) (lf 14161633475) (lf 14161633475)) (node (lf 7315742821) (lf 891813890416492552) (lf 7315742821) (lf 7315742821)) (lf 3187075)) (node (node (lf 6778363945) (lf 94565113954348) (lf 6778363945) (lf 6778363945)) (node (lf 42336231399437) (lf 138002266234954) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 972858889278619668) (lf 2039929) (lf 2039929)) (lf 1026915282369413164)))) (node (node (node (node (lf 286739) (lf 837769595577647158) (lf 286739) (lf 286739)) (node (lf 126456052375686) (lf 8265006130714777223212) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966972615) (lf 1130491476795719692) (lf 14966972615) (lf 14966972615)) (node (lf 2056379) (lf 891809487940616214) (lf 2056379) (lf 2056379))) (node (node (lf 81000834017446539126980612) (lf 1117015862219309152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 6040502324) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357895706) (lf 1130500274633703462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178785) (lf 8781505954281794551846) (lf 3178785) (lf 3178785))) (node (node (lf 1286293) (lf 7527109337371195686940) (lf 1286293) (lf 1286293)) (node (lf 96111964126363120197550110) (lf 1008908577555562554) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777063) (lf 6272523563778688778248) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227993) (lf 8191327255104513048646) (lf 3227993) (lf 3227993))) (node (node (lf 6375612447) (lf 1026920777309929512) (lf 6375612447) (lf 6375612447)) (node (lf 927851487757353094) (lf 1026932872340865100) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040902862) (lf 6272559594774731063308) (lf 16040902862) (lf 16040902862)) (lf 918820095219302428))) (node (node (node (lf 1597587) (lf 864793387331960839) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 1026915279752052780) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 1130500273425743892) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 972886377069330454) (lf 3195139) (lf 3195139))) (node (node (lf 385055) (lf 136348770959466) (lf 385055) (lf 385055)) (node (lf 34638307680279) (lf 16643981364) (lf 34638307680279) (lf 34638307680279)) (node (lf 123160269275294) (lf 1130512369530224682) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522861) (lf 972878686393663536) (lf 3522861) (lf 3522861))) (node (node (lf 12416458889) (lf 109961632350236) (lf 12416458889) (lf 12416458889)) (node (lf 1441187619047604256) (lf 918839882871832640) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047258153) (lf 972852292208476168) (lf 7047258153) (lf 7047258153)) (lf 3391845)) (node (node (lf 53330676293649) (lf 13422362664) (lf 53330676293649) (lf 53330676293649)) (node (lf 12101532535098123534344) (lf 16643981398) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1007667) (lf 7453250294686092181516) (lf 1007667) (lf 1007667)) (lf 112159246352424))) (node (node (node (lf 10000375941) (lf 12886040640) (lf 10000375941) (lf 10000375941)) (node (lf 7315267629) (lf 1116987273641803820) (lf 7315267629) (lf 7315267629)) (node (lf 52232641470487) (lf 138003205521430) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 7969849208440028119066) (lf 3293449) (lf 3293449))) (node (node (lf 3288473613) (lf 1026906483658653724) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287311014) (lf 918834386655871030) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1153045214564909216) (lf 1130534360165761072) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522875) (lf 8560262124484747264048) (lf 3522875) (lf 3522875))) (node (node (lf 85232590831888008332066826) (lf 1008892085552283676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933327044768) (lf 9150611986836148224064) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61030211084363) (lf 8781397851398063046664) (lf 61030211084363) (lf 61030211084363)) (lf 3539313)) (node (node (lf 2886000675) (lf 1117018059967332392) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1035953265735155812) (lf 58829979639883) (lf 58829979639883)) (node (lf 991349) (lf 8781650055176219508748) (lf 991349) (lf 991349)) (lf 1138728))) (node (node (node (lf 1138699) (lf 125353386082390) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 900825483422728244) (lf 3154468903) (lf 3154468903)) (node (lf 1843417) (lf 1130525562596212762) (lf 1843417) (lf 1843417)) (node (lf 3277077) (lf 828759099599880230) (lf 3277077) (lf 3277077))) (node (node (lf 5570207763) (lf 85767678754844) (lf 5570207763) (lf 5570207763)) (node (lf 9224218816401005428890) (lf 12214681654) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 129757943210210) (lf 138004682096708) (lf 129757943210210) (lf 129757943210210)) (node (lf 3227975) (lf 1071975470918910040) (lf 3227975) (lf 3227975))) (node (node (lf 10478164980977407000588) (lf 94565113888808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55530505183301) (lf 123158724870216) (lf 55530505183301) (lf 55530505183301)) (node (lf 893005) (lf 855758700554993672) (lf 893005) (lf 893005)) (lf 3416479)) (node (node (lf 3557138437) (lf 7527091331768779194412) (lf 3557138437) (lf 3557138437)) (node (lf 15906480269) (lf 1130484879457419272) (lf 15906480269) (lf 15906480269)) (node (lf 1693419988130267224) (lf 720660604922314774) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 11543863340)))) (node (node (node (node (lf 1106053) (lf 100064886997046) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 105564659515436) (lf 7046766631) (lf 7046766631)) (node (lf 15101190349) (lf 138001058463756) (lf 15101190349) (lf 15101190349)) (node (lf 2056429) (lf 104465953177622) (lf 2056429) (lf 2056429))) (node (node (lf 95118293049477) (lf 1035953267681312868) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 704564) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 1130507971215212582) (lf 6241869853) (lf 6241869853)) (node (lf 3260709) (lf 8191246172719034187814) (lf 3260709) (lf 3260709))) (node (node (lf 47832447049751) (lf 102265050841116) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691405495) (lf 123157785346106) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870068535266394278) (lf 666607513118081032) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391835)) (node (node (lf 4228112407) (lf 12214255656) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 13691076684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040902862) (lf 765688905285681164) (lf 16040902862) (lf 16040902862)) (lf 1035913685531148316))) (node (node (node (lf 872488965) (lf 1008908580441292858) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 11543429164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470404365078690807826) (lf 1130525562193559572) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3260675) (lf 6272613645666841002010) (lf 3260675) (lf 3260675))) (node (node (lf 1187975) (lf 16643981319) (lf 1187975) (lf 1187975)) (node (lf 65425170161687) (lf 8486340043499488362550) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690051105) (lf 1130531061228175402) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260721) (lf 7305766433879904206896) (lf 3260721) (lf 3260721))) (node (node (lf 101165808386184) (lf 918820093004709916) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115691389089) (lf 112163071557696) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121032745) (lf 7010456377123196321800) (lf 8121032745) (lf 8121032745)) (lf 3457383)) (node (node (lf 123705863954589) (lf 1117004865827602472) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668906183) (lf 15033172058) (lf 128107668906183) (lf 128107668906183)) (node (lf 111830139851395718072385586) (lf 7305703363693911605260) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 125353386082344))) (node (node (node (lf 319495) (lf 1035937874786959432) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 864791188308672564) (lf 103915728511117) (lf 103915728511117)) (node (lf 103367511432038939215151174) (lf 1130491477735243802) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 6494001599448057430048) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 6715389547731715719196) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 1026920777310191670) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 138003206307928) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 108863999754308) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 9150611967044938924060) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 136352327729216) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 828759097586614280) (lf 61030076801067) (lf 61030076801067)) (lf 3252619)) (node (node (lf 15235080355) (lf 16643981352) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 136354743648356) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147479) (lf 7010456383720266088468) (lf 8121147479) (lf 8121147479)) (lf 837764098019508268))) (node (node (node (lf 614411) (lf 704519) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1026926274868150324) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930377) (lf 1130496975696117792) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277079) (lf 8781442903887011250214) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 1116978477548339228) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 105565599039546) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 1130531063107223622) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 891817184522174526) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 105557411659816) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940559313576148996) (lf 13422641224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315497005) (lf 8191210127429340741640) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 1368103) (lf 8486322023603420708908) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1130494775062216712) (lf 6375989323) (lf 6375989323)) (node (lf 141303956185273) (lf 855771894291628054) (lf 141303956185273) (lf 141303956185273)) (lf 109960223064116)))) (node (node (node (node (lf 1597573) (lf 1035927978913873974) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 8265042159511796252716) (lf 3288670217) (lf 3288670217)) (node (lf 15101173905) (lf 1130525561656688652) (lf 15101173905) (lf 15101173905)) (node (lf 1941693) (lf 127555697704982) (lf 1941693) (lf 1941693))) (node (node (lf 6346382602072256233604) (lf 15301927012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 1026943867054456884) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 1130522264866586662) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7305703380186586021930) (lf 3309863) (lf 3309863))) (node (node (lf 10256777044239291965446) (lf 864776896402423836) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565935583390) (lf 126456320278586) (lf 105565935583390) (lf 105565935583390)) (node (lf 9076870067985174806694) (lf 7305577260705321746440) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539291)) (node (node (lf 12819112095) (lf 12482723880) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 737366) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317522370664) (lf 828747003226963980) (lf 202317522370664) (lf 202317522370664)) (lf 10469212171))) (node (node (node (lf 1409392645) (lf 12482723851) (lf 1409392645) (lf 1409392645)) (node (lf 837764100167843978) (lf 8412724198492798189612) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14497235092) (lf 137999849668630) (lf 14497235092) (lf 14497235092)) (node (lf 3326211) (lf 7305658335394219212826) (lf 3326211) (lf 3326211))) (node (node (lf 1695883) (lf 774704900767809564) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 8265006136212335362102) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457348640) (lf 138000521003056) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3473717) (lf 8560145030894435418160) (lf 3473717) (lf 3473717))) (node (node (lf 118759605141640) (lf 85769021210652) (lf 118759605141640) (lf 118759605141640)) (node (lf 106115557105825) (lf 1008911876090445888) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608659657) (lf 6272640657369000624136) (lf 128108608659657) (lf 128108608659657)) (lf 3457387)) (node (node (lf 15100813469) (lf 123151745499176) (lf 15100813469) (lf 15100813469)) (node (lf 15638012041) (lf 15435874394) (lf 15638012041) (lf 15638012041)) (node (lf 2023603) (lf 1044936278015803404) (lf 2023603) (lf 2023603)) (lf 126453166161960))) (node (node (node (lf 1630343) (lf 112159514902604) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 1008906378532012084) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769431) (lf 1130500273828397082) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 8191210140623480274976) (lf 3211535) (lf 3211535))) (node (node (lf 11879456905) (lf 8264916049926136627228) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 100062672404534) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 1130512370872401982) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 972886383511928902) (lf 3506497) (lf 3506497))) (node (node (lf 1286173) (lf 10469851164) (lf 1286173) (lf 1286173)) (node (lf 6644392003) (lf 8412634141893413404744) (lf 6644392003) (lf 6644392003)) (node (lf 109412288176133265261609002) (lf 7969786148149640167432) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3449251)) (node (node (lf 3557138467) (lf 94563771777068) (lf 3557138467) (lf 3557138467)) (node (lf 113263389532298) (lf 137999850315814) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986667575) (lf 828753600833699860) (lf 7986667575) (lf 7986667575)) (lf 94564040146951))) (node (node (node (lf 1663115) (lf 123154631229530) (lf 1663115) (lf 1663115)) (node (lf 35737416622121) (lf 109957203165236) (lf 35737416622121) (lf 35737416622121)) (node (lf 52233044189259) (lf 137999447261216) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 7527091322972686172188) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8265060181606887161914) (lf 1564735) (lf 1564735)) (node (lf 61029808365607) (lf 1130531063375659082) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260747) (lf 8191246185913173721150) (lf 3260747) (lf 3260747))) (node (node (lf 846764701413228692) (lf 123151745187880) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 56630687883331) (lf 112157300277324) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 1044909887320522760) (lf 1957999) (lf 1957999)) (lf 85771235426332)) (node (node (lf 88859811084653856798556166) (lf 7084387488397454164012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 1130507969201946632) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315186360) (lf 101166210138134) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 9328869428))))) (node (node (node (node (node (lf 286727) (lf 1105972) (lf 286727) (lf 286727)) (node (lf 100066766635142) (lf 9150422824656682041388) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893198023) (lf 1130484879725854732) (lf 13893198023) (lf 13893198023)) (node (lf 1007723) (lf 101166478606358) (lf 1007723) (lf 1007723))) (node (node (lf 42334217805837) (lf 1106010) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477609) (lf 1008918473160097844) (lf 4362477609) (lf 4362477609)) (node (lf 50033349713947) (lf 1130534359092019232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 7305766428382346068006) (lf 3440925) (lf 3440925))) (node (node (lf 10537312403) (lf 819740901202378780) (lf 10537312403) (lf 10537312403)) (node (lf 35738356211743) (lf 1026922976333447226) (lf 35738356211743) (lf 35738356211743)) (node (lf 108203214782563847118798886) (lf 1130534363252768862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 972888576092618820) (lf 3359063) (lf 3359063))) (node (node (lf 2214846491) (lf 918834384642424872) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 1008918473831350348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 8781541966586139164680) (lf 7449927727) (lf 7449927727)) (lf 819740903416971292))) (node (node (node (lf 1335435) (lf 1116992772475125814) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 918828889097732140) (lf 1400875) (lf 1400875)) (node (lf 123159128408208) (lf 1130491477332590612) (lf 123159128408208) (lf 123159128408208)) (node (lf 141303889002688) (lf 108856349327382) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 385041) (lf 15436144742) (lf 385041) (lf 385041)) (node (lf 1387172460461703188) (lf 15301640244) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15034212558) (lf 138001058709546) (lf 15034212558) (lf 15034212558)) (node (lf 3309867) (lf 972870983906525226) (lf 3309867) (lf 3309867))) (node (node (lf 12416360585) (lf 900805693421453340) (lf 12416360585) (lf 12416360585)) (node (lf 1441187619047604256) (lf 900825484362317888) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047274537) (lf 792708304429301768) (lf 7047274537) (lf 7047274537)) (lf 3490145)) (node (node (lf 999903581619609754) (lf 1116998268757737512) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 48933166948361) (lf 15301640278) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899)) (lf 100064618266664))) (node (node (node (lf 565253) (lf 1116998270033264704) (lf 565253) (lf 565253)) (node (lf 3020251149) (lf 9150611975841031946284) (lf 3020251149) (lf 3020251149)) (node (lf 52232775720983) (lf 16844881942) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 999900282681540634) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 85767678656540) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 918834385313693750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321377) (lf 1044931878828441648) (lf 15101321377) (lf 15101321377)) (node (lf 3391803) (lf 8560181059691454447664) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 10469720092) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595545776) (lf 1008911876761583680) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108541542600) (lf 7453232278088559411208) (lf 128108541542600) (lf 128108541542600)) (lf 3441009)) (node (node (lf 319523) (lf 1117015860944044072) (lf 319523) (lf 319523)) (node (lf 50032947060803) (lf 126458870415456) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 8781541968785162420236) (lf 1859763) (lf 1859763)) (lf 327687))) (node (node (node (lf 79791760605864921497911300) (lf 9060434006) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 1035930175722176564) (lf 3288719399) (lf 3288719399)) (node (lf 1549304248486510664) (lf 1130514567479771162) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3178773) (lf 828755801064947750) (lf 3178773) (lf 3178773))) (node (node (lf 1204243) (lf 837755296490618908) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 9150611981338590085174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 1130534361105285182) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 1044946176573243466) (lf 3342661) (lf 3342661))) (node (node (lf 51129505521685) (lf 1008900880973791272) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235375299) (lf 13422477384) (lf 15235375299) (lf 15235375299)) (node (lf 7315742797) (lf 972878683709308936) (lf 7315742797) (lf 7315742797)) (lf 3219847)) (node (node (lf 3557105669) (lf 1116987273641361452) (lf 3557105669) (lf 3557105669)) (node (lf 12249124504285601153036) (lf 138003608412254) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13872496543863466164312) (lf 999880487445495828) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 94567328989228)))) (node (node (node (node (lf 548883) (lf 900819990092513334) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 8412580083304722071596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 1130494775330652172) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 999895880608120854) (lf 893021) (lf 893021))) (node (node (lf 81000834017453136398098442) (lf 15033491552) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12886352044) (lf 123151745466420) (lf 12886352044) (lf 12886352044)) (node (lf 104576584816600607743361050) (lf 101166210785318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211553) (lf 891803990382641190) (lf 3211553) (lf 3211553))) (node (node (lf 1220741) (lf 837755298638151708) (lf 1220741) (lf 1220741)) (node (lf 11732417495893935505438) (lf 102261695660090) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108608413863) (lf 6493884492663606050824) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 8560262136579375169606) (lf 3277145) (lf 3277145))) (node (node (lf 2080595991) (lf 1035927976698888232) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 125358016593996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958118) (lf 7010429357724455305228) (lf 1958118) (lf 1958118)) (lf 85771235835932))) (node (node (node (lf 1597603) (lf 900822189384204346) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1035922479141011500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 1130507970007253012) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 999907975236206614) (lf 3219847) (lf 3219847))) (node (node (lf 647215) (lf 1106026) (lf 647215) (lf 647215)) (node (lf 30239992635415) (lf 837769592289312822) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269275294) (lf 1130514568553513002) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 999900284157935664) (lf 3178801) (lf 3178801))) (node (node (lf 14563942537) (lf 918820091662532636) (lf 14563942537) (lf 14563942537)) (node (lf 175926222913568) (lf 918839883140268096) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500738633) (lf 999873890375352328) (lf 66527500738633) (lf 66527500738633)) (lf 3457381)) (node (node (lf 10625612834976808796176) (lf 112156226453544) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14564270279) (lf 1026943867054456922) (lf 14564270279) (lf 14564270279)) (node (lf 811091) (lf 7969759128750899150860) (lf 811091) (lf 811091)) (lf 9060401192))) (node (node (node (lf 1105927) (lf 918844284475113544) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292748) (lf 11543593004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 65427317907527) (lf 138003608223766) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326217) (lf 8781559990880253329434) (lf 3326217) (lf 3326217))) (node (node (lf 2214731785) (lf 85769020833820) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220161190) (lf 112162400469046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1859683) (lf 138001461477438) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 891817192172601406) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897477251082) (lf 9150593952646429409308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602263833815416992) (lf 125357211287616) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030211084331) (lf 6494019600652427411464) (lf 61030211084331) (lf 61030211084331)) (lf 3359091)) (node (node (lf 6644097059) (lf 15301640232) (lf 6644097059) (lf 6644097059)) (node (lf 58829979607107) (lf 126459138850916) (lf 58829979607107) (lf 58829979607107)) (node (lf 958565) (lf 693635708220522516) (lf 958565) (lf 958565)) (lf 94567328546860))) (node (node (node (lf 106507) (lf 126452897726550) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 105558888153140) (lf 4228243499) (lf 4228243499)) (node (lf 16711885001) (lf 1130531060154433562) (lf 16711885001) (lf 16711885001)) (node (lf 3162391) (lf 7305703377987562766374) (lf 3162391) (lf 3162391))) (node (node (lf 1812127763) (lf 85767947190300) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 136351656640566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15571132642) (lf 1130514570432561222) (lf 15571132642) (lf 15571132642)) (node (lf 3260743) (lf 1044957171689521246) (lf 3260743) (lf 3260743))) (node (node (lf 10478164982626875768844) (lf 1116987273641295912) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953940561512800755778) (lf 1026930673317609544) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 892973) (lf 7305766411889671651336) (lf 892973) (lf 892973)) (lf 3441021)) (node (node (lf 6778429485) (lf 819749695953223724) (lf 6778429485) (lf 6778429485)) (node (lf 129756131049612) (lf 137997836271624) (lf 129756131049612) (lf 129756131049612)) (node (lf 136905775456473) (lf 747682203089190934) (lf 136905775456473) (lf 136905775456473)) (lf 100064618266676)))) (node (node (node (node (lf 1138821) (lf 1008906381418037302) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 7527172396562072010796) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101190345) (lf 1130507969470382092) (lf 15101190345) (lf 15101190345)) (node (lf 2056381) (lf 108863999754262) (lf 2056381) (lf 2056381))) (node (node (lf 112710479093893) (lf 125351439925259) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 123151745499188) (lf 3691421747) (lf 3691421747)) (node (lf 6510321741) (lf 137999849914406) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 8191327237512327004198) (lf 3162407) (lf 3162407))) (node (node (lf 10256632915856606773254) (lf 7379562406379015110684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 9150611983537613340730) (lf 106115691372703) (lf 106115691372703)) (node (lf 8781695141208057757862) (lf 5903624711100845686792) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440987)) (node (node (lf 6375596055) (lf 102260621656104) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 136353133035596) (lf 1646665) (lf 1646665)) (node (lf 16040902862) (lf 792710503452557324) (lf 16040902862) (lf 16040902862)) (lf 85771235967004))) (node (node (node (lf 1409359877) (lf 102263910383674) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 1008900880974168108) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728707) (lf 1130534358286712852) (lf 1728707) (lf 1728707)) (node (lf 3285391) (lf 7010483408616565243930) (lf 3285391) (lf 3285391))) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 837769593363054646) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690018337) (lf 1130534359763107882) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 7453340386469849055280) (lf 3375413) (lf 3375413))) (node (node (lf 118757994430600) (lf 112160655638556) (lf 118757994430600) (lf 118757994430600)) (node (lf 106115691323553) (lf 1008911876090413120) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047028777) (lf 7305604282303086018568) (lf 7047028777) (lf 7047028777)) (lf 3359083)) (node (node (lf 12953329823) (lf 13690830888) (lf 12953329823) (lf 12953329823)) (node (lf 128106595147913) (lf 125351439925338) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056439) (lf 7969786150348663422988) (lf 2056439) (lf 2056439)) (lf 125353654517800))) (node (node (node (lf 581639) (lf 109960491778120) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 900819985864507444) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511405016791359471638) (lf 1130494776270176282) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260685) (lf 828753601639006240) (lf 3260685) (lf 3260685))) (node (node (lf 10805715085) (lf 7379472334386467536924) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 12214517814) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913024067) (lf 138003608961118) (lf 6913024067) (lf 6913024067)) (node (lf 3408193) (lf 118759604551748) (lf 3408193) (lf 3408193))) (node (node (lf 837756402579759242) (lf 125354795368476) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5570601027) (lf 918844280918343752) (lf 5570601027) (lf 5570601027)) (node (lf 61030076604459) (lf 7010555456314998652936) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)) (node (node (lf 1017911383730471075) (lf 819749693805723692) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 99740291233317385788735498) (lf 15435907174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 6272613642368306118676) (lf 8121147447) (lf 8121147447)) (lf 900814492802809900))) (node (node (node (lf 1155211) (lf 1106006) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1116998268757737524) (lf 7449600047) (lf 7449600047)) (node (lf 15101272265) (lf 1130500274231050272) (lf 15101272265) (lf 15101272265)) (node (lf 3293463) (lf 855785095410728998) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 10469408796) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 109963645616186) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616135) (lf 1130534361642156102) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 972881979022803006) (lf 3162443) (lf 3162443))) (node (node (lf 103914386186381) (lf 109955995041832) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940561512800755716) (lf 136352864600136) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676941) (lf 891787497708224520) (lf 15906676941) (lf 15906676941)) (lf 3383707)) (node (node (lf 30239321546787) (lf 819749697295401004) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 1130496974085505032) (lf 7449731147) (lf 7449731147)) (node (lf 141303956054201) (lf 891800691847462934) (lf 141303956054201) (lf 141303956054201)) (lf 112159246352436)))) (node (node (node (node (lf 1138823) (lf 100064618692662) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 900814490588217388) (lf 7046832169) (lf 7046832169)) (node (lf 15101141137) (lf 1071933684980760588) (lf 15101141137) (lf 15101141137)) (node (lf 140754267504828) (lf 891817184522125334) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 7526974222789667537028) (lf 15301640203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550856883) (lf 15033172020) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034775) (lf 1130525563401519142) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 7969786166841337839658) (lf 3457321) (lf 3457321))) (node (node (lf 84023517546408279781031942) (lf 8265006121918684200988) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935550622) (lf 1116994970223198266) (lf 105565935550622) (lf 105565935550622)) (node (lf 1908841) (lf 7969660047360073564168) (lf 1908841) (lf 1908841)) (lf 3277151)) (node (node (lf 14966595743) (lf 105558888153128) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745223) (lf 1026943867054456918) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657385143260479536) (lf 7010456379322219577356) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 10470121500))) (node (node (node (lf 106501) (lf 12483387450) (lf 106501) (lf 106501)) (node (lf 102266058326154) (lf 1008900881645305900) (lf 102266058326154) (lf 102266058326154)) (node (lf 14497235092) (lf 138000118136854) (lf 14497235092) (lf 14497235092)) (node (lf 3449251) (lf 8560036932408750424090) (lf 3449251) (lf 3449251))) (node (node (lf 1302663) (lf 85765396955164) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 8412580088802280210486) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401323098144) (lf 1130512369932877872) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3506485) (lf 891809487940780080) (lf 3506485) (lf 3506485))) (node (node (lf 972878685320413320) (lf 10469687324) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115288670369) (lf 1026926274868363328) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835915977) (lf 6494001586253917896712) (lf 136904835915977) (lf 136904835915977)) (lf 3539307)) (node (node (lf 123708011454621) (lf 126450683035688) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107668906121) (lf 868442) (lf 128107668906121) (lf 128107668906121)) (node (lf 2056419) (lf 7969849200743446724620) (lf 2056419) (lf 2056419)) (lf 7113867275))) (node (node (node (lf 1122313) (lf 1026932874287022156) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 1026920777309929524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882121) (lf 138001058578458) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 891800691847757856) (lf 3244303) (lf 3244303))) (node (node (lf 1187977) (lf 8412490002516081475612) (lf 1187977) (lf 1187977)) (node (lf 11585104751532957909034) (lf 12214550582) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007363) (lf 1130514569895690302) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 999907981276201030) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 918844282260521032) (lf 13624729795) (lf 13624729795)) (node (lf 109412288167125515646877738) (lf 8560081958509419560968) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473785)) (node (node (lf 6778429475) (lf 94564040212524) (lf 6778429475) (lf 6778429475)) (node (lf 112163810721930) (lf 138000118751274) (lf 112163810721930) (lf 112163810721930)) (node (lf 16712130791) (lf 8560081965106489327636) (lf 16712130791) (lf 16712130791)) (lf 94567328858156))) (node (node (node (lf 1155085) (lf 126453166162010) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 1008916274136809524) (lf 35737416605737) (lf 35737416605737)) (node (lf 52233044189211) (lf 1130512368859136032) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244315) (lf 972878685722574886) (lf 3244315) (lf 3244315))) (node (node (lf 29139004465171) (lf 819740900128636956) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356244535) (lf 918836585679126586) (lf 35738356244535) (lf 35738356244535)) (node (lf 65428391780423) (lf 1130534361910591562) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293515) (lf 8781560010671462629438) (lf 3293515) (lf 3293515))) (node (node (lf 846764701413228684) (lf 125351036878888) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98530627489893313900199942) (lf 13690912844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960551) (lf 7453376393276635529224) (lf 7449960551) (lf 7449960551)) (lf 774704907143184412)) (node (node (lf 88859811120682653817520134) (lf 7527109346167288709164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695947) (lf 1130512367248523272) (lf 1695947) (lf 1695947)) (node (lf 1153058410315055288) (lf 855775192826560534) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 125353386082356))))))
set_option maxRecDepth 524288 in
private def p29384 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30e4625826b00e6034c1fe848504861f747c74fd380a600247e9827100e633046408cfb0486034c1fe8f8e9fa7155c4e9400998ea329462d8cb3195e034c135807101de0ff424280089f8718347ea40a98c2e185430680a91f8601dc1458fd304b63f560e8823e9fa70a2c7ca8cd89f9b072403983eb19da33fc023835500253e7627a83869f2b183419982c106350a2e7e1828b0b82328c7ca8213042a30146858059009201ac1df843a9f2b328c0e38055015209043068f9d014a02b40c28f95190e0cdc6668321063a3e8e15483231ec13e7665180a91f863f346668251196e09b40e3860d1fa206846298c7101de3e8c7ce831a9f4701541548fa28c6f18dc33a81169fa318342e185b706420c747e7c33305953f3665181c71f8601dc05482410c2e1854306827904b608fc0158fa518e201c47e68fcb01a6321c7d48cd89f9b18347e18077047e008c14583f11f0603140d28d069f97099c02a860d01623e3c32f83230c660c6c34c82a903f53f2619182a906353e6e7cd86969f8f063c08b4fc582e63ec27b0c2891ec207ea7e1cfc3017602a47e0860d1f3a0c727e1c0a91f86185c30a82609f8730840548fc1066e321c0658f9500de0904306823f005600bc01f8fa518e2058404486510c5619ec7e1831d018606941f08d0718a633fc077848502993f0e0548f9d1f83185c30a8262851702a430b86150c1a02dc18e828b1f7f036c1314fbd881212c27ddc7650dd11bf63b3865c8013053433e86810c5e18dc32e86fd016200241e84337833a183419b831c815302a466c4fb98d021d0437e4fb781a63eca7dac60d063a031419183f11f6706bc0588f8d0d193ec63068faf80f2055a7c4cf8902c201dc6104d038b8616dc02d82cb1a0502a630680a9199a0ccc18e8fad816e0a327d5c62b0c8a018a7d4c60d033a0cd418e40a99f3232dc12180a89f4f03bc058865b0cba197c315862f0c661a3433e86730362053424f81189f4b06847bf4fa3822e07ec33a87410d353e8608b80631f3f19bc7cdc7650c893e2e3b3866881533e2c66c8333199a02a44b8860d0422328c16083209f1702a4306831c81533e6c3ef80a9016e06940d0819d1a0e314c63880ef1f1633fc7b28cf708a228aa7cdc1a50342341c6298c71090a33fc7b28f9b19ed3e761998cd89f37114451a4f998c1a3e5e03d823a8e730fac1ee46b18c761a7231fc76d0e71041634e80b10c76198a054c0a918e2063c62940a99f2a321c0c280a9014a18fc524860d00f2055c0ad817102ba05cc0738c37184200f404486530caa18bc31986b10cd63e5c0f481049f2f3e546438185015a0294306831d06460cdc1448ccc9f2b06246294f93839a07ea7c8c4b11a0d3e3e14480b10d5e3e363b2865a9f1731c46438f891f0601c430b848511b605340bf817d0d020134050863707c61bf41e8835519d93e260ae815f02c230dc6108f87809a02727c1c3f907ea3df667b8f6519fd340e30680bf06411d260998f828c7f18fc306831b064206940d0819d0e9230144b88cd906660874666474999b2321c6388d070c2e184c09981271a06133461b817d096e057c46e46438c1a02dc190463f8c7e184c2db864305a617f2321c63f0c8617e466c463f9efa18fc52846418c821d2231fc63f0baa28d27c2c34f06391d1e30a85bf09e118fe28f864308b2179c3ad863f0e8e293c2b1859c9efb16fc30a84ea8c873df43218a508ed31da43084f838b8210ea7bfc60d145f01e40ad46439efe340c2df85b718a6190c6858515145e111c2248d0719ee06947c0c40d096128be517852912c9190e6298d0317d2147c5278f81144214f452584d50ba617a43ab86430e6214142248a349f03340c22f8a349eff0b0466c4f7d8c2616dc7bdc2d30bfd3de62308533085507560e981d50b953dde2378f758a7e17ea0b4c14702d13dae7b586c49ee71d6435cc76d0d713dc63ad863f0db20ca2361c7770d853dbe0d5832a9ea306a43a9c10d02f91aee15386111ea21aea2f5c5cd0bd51c4e3a985b48d0b1c4c3bb86849edb1ddc3894f6b8eee1d5a383c7770e0d1a1e3438f698eba1aea7b3c46b0c4217ea392c37100261b8c3b286288857179c25c875b0eba1c92210c421017210aa1ecc35f07b13d9603e840706be0f827b1c6210c053d8634b87650d5d0bb630682f305d93d7e30682ec9ebb02dc05c84a89eb70bdc30f4f5980ba0e327abc6ef1eab1d0433a4f53817a03040184f518eba1dba7a7c05d080e0e327a6c05d0bf6177c1ca4f4b882203127a4c6230c053d1e2ef86009e8b02d405f81c29e8701641de806a9e83131c79fc40308513cf63068b209e77038419f829287b301f420383d89e7330042428c028957183458444a78956030c2534f2f88023cba79bc19f098e3cd620184ac9e67016420083b3071d3cc620083b307193cbe1d984289e5b0bec30f4f2b892618241e585671e53122430887131e4f1ddc3b44f258eb21cb63b6872c9e4715ec30f4f218c12124c1e5848e9e3f105c20f80c49e3b188416984790bfd3c6e07c81548a73173429c84610bd93c662e685d70bd510e621b84390061160e2c0858301613c5e2b782830b413c56305829d05fe0b7a593c4910c12127c2178488958b2b1422e845f16512b165938461166d2b0e5628ac308c22b4a562c45d08be2b122f3c5cd0bcd) (q (ReplayFast.packedGroup 6 0x57c6054c2582ca0584612504f984e31540b18c0ca08704cc82150498c1a4124826c0c30b25412e1f88592a0930c84168831ca08f32040c48c4aa033406461c81871875411663a8189187d410e093843ca08308c405886fd0d4540fe1088970a07b092c1218c10a07706942585039a03e00d40315037995e3d946564fcb839a3f2c3ee89d2a06b01ec306823b047e09040e28fcaa0670f7480f83e3006a022a815c117187d409e06880cd17d540563488fe78eaa1922319c055042e4052003c0090c560efc61e80070312065c8158c728c571834036807100e6315c64481a11fcd0efe069902718e5001e0038009187a408402980a9205e09ac30680b10cb6197c31586330d1a19cc1df8c89206631cc19a831b0552045a819d02100a6183408b811905520c6c19181b30966129c64f8451093e32645df8f650c6f155c64d43bfa042014c306807b047608fc7e0801b0046087410f8bf51942035403583bf076e327464c84490231001e0048c3d015240bc135860d000e322403d823b047e404c7e0801b004600ac6398fa50312315c0388fd517ea166c06a806b077a3282003c009187a4084054902f04d6183403982271f5231cc06981890c6e0aa418d83230486001a818c15d035d18de0298073031218dc817c3f707f640b664d8f65193140ae79b8c9ea053014c05886a1023d409e068812d17e9408607380ef2041409622884b1193d1b163bb86c4a04713e42818cf4a0433e9462b501f80fa3d941ee83eb1831407606980d117e5406e0968bf6a03306240c78c54a02f111c5cd5015806e018a809c60d0b8616dc0ce8fa905960c82808cc9b0a0633ba807c7670ca540361548f92a017315c63385031eca3192793c5b50c223c9c3a750098afe2efa803c7670d45190e3218698a00b061c0b080b10116400e32d87650ca1400603b804901393ffe3068b1c9ffb185c024804b03011ce61ff87389ff70fdc1fd8cee8c771a5c34e862b0c76191437881789ff318cc7fbc65f01613fd6058865b0cbe18ac31986450dda05e60bc80669fe7015402b8c989fe3071411f4fef839a07f239cc0770e713fb630b86130c1a170c2db82cb069e0c6a7f5ccbf1fd30d6422883869fcf3dfc7f2c02b047d3f8e7e28c769fc30fdc1fd8c1599823d9465f462f9eca33ca004c0091f823e64054862f182a329a7efc673022d3d4e1fe8f37196532e607380ef1f4a316a60ac0a9001218bc30b86130c1a01cc65c8c15069e0c6c18e82a9030a06940d08f529faf03bc31b4c15997202a4004862f1f8218340ce831d06420aa47eb8c149fb3018c00081169faf310c02d8fd7031e03bc02980cd048a09c40398fd901c603141f880b10cbe18cc339811f0806100466b8fdb88a233427ecc07d0fce155c6694fd798be06ec7d84cb9815200243178cb89fa70ffc062462f9f823e6402d86170c1a0b047d48321040e02ec0618185034a068401781c502fe0f847e9862f18ee31746098ca5198a33040b08485048e236a317c05301f63f5c7ec82430c5d3f661358c811836319c67d80d302c20ff47d34fd78c2e05fc6088c5b18ea32bc659824b02c2121446d4fd381763e647e98c3e9f731a8405846378c6e02c27c2c7550ce53d4e1358c4318f2317c02980ef01a6045c7ed86a18ce6190e3aa865e8c6f18dc33041eb831e064c6274179800a0e02003c26b05123e3c357800700a6015c3158c3f18921a847b28231020f155c62540fb80e201cc62d400980ee3f0c02d80a90c2e1854309860d0b86170412d8009020e0c74190832305823e141a780c51f8a07ac0bc80fb0c86329c6218cb918be09c40c7807107e217042df80531f1e03445fd804907fe10041b48f528c87190c65c417980ee05e47c346438486329a1c4c7650cdd07ae306832105823f640248fd6820f002430b861500ee3f0c12d805b0b8216fc05b81a1033a190c103820905823f5c024806b014202740be810700620e241f5836883cf07a44f441e383c607ac0f389e28c8702a403b8fc30012190c1388073033a06840d28185016e185c30a825b1f7231dc62e8c41198a0ff47ea8bf9009202841f58cc10aae12144e04fa780a63e9a7eac0530072033c7c6c06301623e343224fb9815201dc7e180090c8607240ce81a1034a061406186170c2a096c02d82431f723f527eec451023d3f6e6218cd700a60ff40584fd580ee310c029862f0e72334a7dcc2c1040d190e02d82070582329a004c6170c2a01dc7e1825b0152006c015802f1f4a190c7ec80b7018606140d2819d014202741f0817d07c60574004802b1f4a071430b86151f86096c0398fd500a63f6c62e8cc5198203bc1fe84850aae0f547dc814c8d031d043404fdb843a090c3178cd3024e3002317c27100e60fdc2ab8a3904621a8c317865d0162034c62a848519093f6630b861500ee3f0c12d86130c1a0c7419082c11f0a0d3c0dd809c9faf32e410e8bfa9fab185c30a8fc304b618347e983210582310a7e9c02b1f4a00bc06181a507c2310461c8c4b189e090c2ab8485147100260048c3e8c87185c30a80771f86096c0548643058225c44e987dd194d3e1630b86130c1a02dc06b8f848fbb1834114899c8c8700ac7d2802f0036185c30a80771f86096c306831b0c860c8419180a1013a030c0c281a5033a0f8c0ae83e11fa6310461f8c3b189e) (ReplayFast.packedGroup 6 0x32641a8845106fe40ce1ce8c9699fb030c67e8ff187fa164c7c14cfda15605e40cd81a100a23fc437486ed0dde1d943aa87410ca2191432f8675007233f463d8ca92066033c138806319ce08848678ce499fb00e47f886ed0eaa197c37487650c8a42ac0cd818500a2437c63a80cf00c6088467e8cb500ea433c05890e184ee32da86fcff10dda1d5432f907303360614061805100e609bc05880cf19fa43762ab90909fe33fc467e4f9d818602fc05d8cdf1eca0f8466e802f06a211447ce820e99fb42ac1548179033606840c280c3017e02ec028860d040e0834015802f02b20f840ae8c8119be32bc067807304de02c47ea865b04421d9467e868d0a1e06bc67782ff21ab11445854ff1a1560aa40bc9073033606840c280bf00a201d47f88557195231d413b8fd50442083465a84f50a1e3fa46564ff1855205e47f88075215605e40cd81a1030a030c86e859700ea42ac02884f51fd2144466e8c7f21aa32b286ecce7190e32dc86ac26f1fa93fc605f8051041a13d47f48cf519ee143c1108d0a99eb1444867822119e905e605590730336068c0d0818500a230f461d8c45189e42ac06790c7187e01cc13780b10cb6197c3b287550c8a1bb486a82a921b6312c2ab8c531fe205e286dc0c3017e02ec0288f6507c231240178351041e311c27a90d9873a0e0286bc4f5041105e606180510b2e144486784f5189231441d18178a1ab068c62790c7034231140558c3d215630fc137819b1876033c0c2805100e602c433087410da243546208325062143560d18c4f218e068462280ab187a42ac61f826f033630ec067818500a201cc05886610e821b440c280b70622434e1918292a19f030c28685969fe302ac61e90ab187e41cc06180bf0176081c106802f04420f846288c4b0a1a155c6294fd9817618347c981fb1fe231d27d0c0511fb21c8434e81fb001a000c7d04fd980a2193433b8fd8a1970ff47c140ab842602ac0d085c30b6e07d416789948c87190c10050c599023d9463f43c98d2619d40c280bb00a2183408b811d01ce127c0ac815d036107de0c280bb00a2183408b81af01ce4312055c1f7042602aa0fbd0730336068402886170c2630ec62280cf04e607dc1a590c3042e0c94425819b1876068462283250346313c86381850c1a3e3c1209059187e08a457a41f7a19e302401a81a3189e431c0d08c4504e6066c61d80cf030a014486580b10cba1d9c316865b0eca1a34322865120e602dc05d860d00c607dc1e4815902ba06bc04490d18646090414643c9833630ec06180bb005a039c07a83e10026308c62583c902ca022a867c1a3189e431c0d08c4504e6066c61d80cf030a014486580b10cb61d943229051184600dc866c21300c5432e039806f187e432685b8c08a18f0fd41fc8c4b1eca3122055c19b034202ec028860d0562414c63d80cf00c6191432387650ece196c3378653206602ac133826d197632a482c90b7047e090460b802b011243160ae8158a06706840cd8c7b019e068c671818500a240cc61780e90232114466e8f6519be01d41fa80b0a06706840cd8c7b019e068c6718185018602ec028860d20a203d460b815900de057405883f507f240cc66f50c399760ac462050c18c1a415a85fcfef15e51bf600980b10dfa18b285ecc7105ba32da379c6d50de542ee06c90b7191209bc64a90b986660a4a85bc0770c1a094411d50b587e240bc859c5931945400e80180b0a16319740585055819e03246399055181d42be0748c3ca15b329416e8cbaa15701ec7e150a985ba052a853c0510192022403290a59fce1952851c0ef022d428616e822e89171244217849f0915427e24f8bc4a13b18340d0831ca137164c666509980e608ba0abc0790c2e183414680b701b2055c7bf80f50305425e30b86150c1a08fc130509584b6424e13080d905253e962e185b7026a3e9416450918b26321a363c76d0d8d423e33787650cce040a846c051019e06240d7811721173e143485089816e0a4a20bc4a7082e12c2834c61320d1421e0728292a10b143c841c3b10725420619b8c5ca0ff1d6c36c507d873a318a83dc4b3094d41ce83989d2a0f31a9c00987210c7141de2f490758c221d643b6876aa0e716fc30a8aab03d213c45e9469f8e961a7a838c0190092060c0ac41218c2e184c0908127069141be236843ca0db164c629506b8c1a0ccc18d5069896e111c24e84cd1741419e0038c8c8e2b1db438a475b8eba1d6a832c5d105320a9a831c3e119bd418611f8ca89fdf0c8c7f78f3ca0bf18347f78af2a0bb0ccc62f4fef95da0bfc5a9458d9fde13d42c6505b99be0fdc673505980f2183411d505783420c8282ac19b1f89414603c860d20a1414e03c860d006a00dc60b8c2f20a303d40ba81589fb710142c94285850a25c27c3cc5b0aae319a142c279050a00247c3821119250a167c385c30b6e183414283211fb60b2a79ccf3917e13f6e7c3858f0a22413c6218cd71fb628d2827c4110b250a167c38f9904f2185c309860d018606140d081a5033a165c07d834f1fda144418d82a9142a334466b897107f209f41428c4318be11440779028a09310140624fdd84ca099c6444cb980a632cc6568cb9032e3f72816c3f907ea40b281fc0d520013e9607a8fa49f0f09e481f9049000d309605b80bb1f0d301e8278c25180e))) (q (q (ReplayFast.packedGroup 6 0x2ac62b860d01e2322416e81b715e903c60038c73033e327c8098c9504ee40b40558c5700e2061406180bb00a2183411f823b005e09041f08c9b090a2d0c649833f191a0344873400782f21ad407880070c560aa48358c928c57001c0bc86b501e2069464f902d204218ac0558c57019e061406180512146423433a81610e82303c33090b70162322413890b2800f1ad40bc80f10352030c6468fed0b26001a078c60d01e2033c05581850176014410981130c8a19243b287550cde1a4435981b3035e30a462e826705120904121823b18b530a60ae81a5030a03bc0af8161023230a46628c1d186a099c1448241184930a624f89c281e303c415481a5019e02ac0c280c3017e01448358c5f19ae01c40778039038e044c32287650c5219bc009811906a211442238cd119aa0ebc1c640f1815606141078c2918ba317c19980f0985306140678051214619bc3b286450227014410981128d6b033c055818500a21ad46148c61214619bc3b285110c8a00e40324c299852061435a80cf04e6084c7d04c298d6a06a405581a702f2033c0c2805118ae325407790a320aa42343398c0f02ba057c3aa8c290d9e30948308c8904de3f7e16e830c8d6b06a405581a702f2033c0288fdf18ae325482a8c0f0d6a05740af8c29184a418482980ab18ae325464482dd0c2e184c306834b15e941861208051216e3234134821d00720a240318fe70d651ad682a8c0f0156315c0bc80cf030a02ec30681af051a1a4c18482dd0e82322435a823b216e0904646821d051141560558c5700e205e40678185017618340b081af051a1a4c16e87411912195c11d8241006a0222829c071030a030c85b8c8904de0b740e4828d02be30a46128241045e164c3518ca30ece40bc858428d81de01c41e4814a82f31834191817905520c6c1468fdf85621d4c28880ab18c203bc03880cf018602ec0288ff100ca19143b2862900260d441f08fdf19bd3fc601d8cda9fbf02ac6308071019e014403286450eca18a40098fb986aa336a3a9c0bb0c1a07140e690608a2306a405581a7094e130467083a719b50f2633e87670d1e0e0e83d81b0851b0c8c306817905520c6c0d480ab0c2e325417f8c930ea602ac62b80b70176183448a815f02c206ac6148c0f162a0134095809f193a106464b83a715ed05e619180cf0156061405b805101e2315c03890a30cde19d43b287410ca2191433090b5016200e4031821d191a324c14690bb048205e46074305806a05e2078c0ab030a02dc10780f105263172078c185041e03c40678051214619bc3b286452112304c01a90cc841f033c10b82671f4105e60b0808881e301440c280f1214619bc3b286450426033c02881138072018a078c0cf015606141098fa104ce09b462e90b718b502ae0c280c30176170c2db860d0342068c0cd80ab02f2044c07882cf20aa325464f8c7321ca437c6449059047e0904015802f02b20f840ae8c9b00ea083c1928adf191a0f2485b8741181e195c044420fa1ca41540d7908d0d2642bc3a08c290cae41440448c0e81e3030c855820f060a3fc4078430580e601bc03a8c1103ef1ce465740f1a156044c0bc819b034206140288305195231d406781f70162197c078875500023f7a0fbd0ab018609dc2c98cb681e305e40cd90ab18ea033c0d08ca9041e044c0c280b701760144306865b0cbe1d943aa86510d1a19cc08b81f701ce0c8c1928159194a057414680f104820222182c383022605e40d0818500a20c140009053022e09bc7dc43058706083c08981790342061406180bf01760144306830502b200ac01680e707c2045c33a87410cc21bbc058826f04e2082466f8ce709ea14447f48cdc870703241c14cfd84de099465d430582ba083c0d0818501860144182838301e202c413782710a73164c67340f1822605e40cd81a1030a01442e185b70cb6197c33087650eaa1d04322868d0ce6018c032811701d203c467e83c903622b7c16482d315362f042e882a71ee614e267ecc0d20a2309a1c1d0730336030c0678c0d0e724374640430582ba091c064820f022605e40d08185018602fc0288089214e195432983970eaa1d9c339865d023a02c4228826f04e2337467385110725083e855811302f2066c0d181a1030a02dc05d80510c1a338c6428cb3019e01cc137820f0162196c32f87650eaa1944346867303ee045c191832501ce00040748cc502b230d4146815d20a209040448c1c841f068c06190e919f63d9467983fb0b26341a089c1790156066c0d181a1030a030c05f80bb00a20aa41828c9f19c6321485580cf196601cc1378039039233f47ea80630c8a1d94374862921d233ec7b283e119e600bc1a8820f002633ac27a8113073a0e0a874c0c307e60fdc6798d071a0b14442cb4cfd860a068c15480ab193e42ac6599073018602fc05d8221040e341401790cf07c2341c2ab8cfa860b02ac0cd81a1030a030c05d80510c1a33f482a8c9518e640b487290df1912416411f8241005600bc0ac83e102ba326c03a83050ece194c0448c0f216e3234192826921cf08747c743058cba1a3c0588305035d437e055902d0342325482a9073030a030c028807304de02c432f87550dda437c64d85572165439601a8037181e414461450e380a200ec1d48064a1bf02ac8168179018602ec0288f6507c2) (ReplayFast.packedGroup 6 0x243678b53015603ec0c280c3017601441ae811f18e2321c85e819f18a6341c0778f830162197432f87670eaa19f43768151090a33fc7b283e119ee0d44228837f073a33b208fc0510156001c5a9800921561b3c1ae80fb030a030c05d9073023e153c2ab8555064e02c432f87550dda0ad435a8c671eca0f8461c8c6506a2114483e837e88a7030c05d805119f63d941f08cf306a21622193c32707fa3fc215ac2dd0c1a2c440558007215603ec0c280510c0a02c432e865f0cc21d9c3aa87410cfa1bb436883130552114c15a80ef02961254156842f16150ad600390db18950ab615a82ad1e4d114e2df86150c1a173c2788b18823f03ec0c286050c1a31d462d8bdf1ea6067c0588c3f1966197432f866101de1d9c3aa87410cfa19cc38f844d206e114408f82ff1615113607784850aa615340a8814d0946129416d849908a611347934ff187f6067c3174f9d9eca33ea1aed0ab01f60d6c6308ce71952338c62280ef06ba19660c286590162197c3aa86ed19be3e747b282a919ba11448144fd7800e42ac65480ab01f6030c05d805100720724009823106a2155c8314b53800e42ac06180bb0c2e184c30a81a90b2600241a586cf1fb22d4c192828719ce32a42cd8ce51fae00bc1f0825b19be155c4b64fd7800e02ac63090ab01f6061405f80510412081c28782a919ba31141fd8fd696a7001c06185930012184c30b81a906963f6485586cf015618543068ff116a631c465b825b0dd12d4e0558007215603ec0c2805116a53fc60558007215603ec0c2805119ce2d4e873858116a53f66140828313512f8e7fd8cf707e633fa4fec65b01611bc639c8cde8dd30c9416e89fc8d9f33f41348ca88d3703ec62d81cd020919661fa83f919be3d9466e464d8c9a09d413b8c948c9b328c1398ce68c731ce4610462f8c5e33ea2c4d0d919d5160e1928b428a730c94182c48516850ade32282b6836b01c464b8c0f0076058404540f18aae2c3a003c0f1000e02ac0c280bb00a2183461c8c3d189e01c418290c7036a30fc11f802f0426413462982750a72041406880c92192310229cc0c3017e13d428183951891041608281fc836b001c061906d000e30f40788c4f218e02ac61c81b518960d7624283118aae2efa0dac0c3017601447b283dd07c231241f183510a06311c01d839d07021ba43b286e306e103c60038c3d0426001c61e81a5188a067c61d85c30b6e0b3c06180f11fde05e48368305015630e40388273019e06140618051036a1a7439086630c9a02c41e683fb2072312a0dac2730c1a07ec17f899c81e3001c61e8305015630e403881a5188a09cc0cf8c3b019e170c2db82cf030a030c02881b503fa13d418885971882314c2818c491eca312c1fb80b10cb619743b287670ca21a8c0788c3f05ba155c11a4311860a02ac61c8071188a061430b861304f20d2c82f904d18a6162431c4305817618340e281cd047e30fa0dac051000e069462280ab1872067c61d80cf00e2170c2db82cf030a030c30b86130d3a1c8433181b50696417c2c1906c836b001c0558c39187a06946228273030a1a7439086990eaa1b3c32c80f1187e0b7418740f1815630e4038819f1876033c05d860d047642dc12083051811001e07881b5000e0ac41098273030a01440e3831103f50c9e1fb83fb21890c4634c87550d9e0c42157c2dd1571001e0788007055e31ec1ae8217199e32ec19f832686bb02ac1578c61000e31ec078835b0d3606d48108ccf0a720d748268ce686bb02ac63080710ea60614028827507fa18e48618be303fa1a7439086630de202c41ae80c919be305c24290b7168230a62ab8ca897c7140c66e8f6519be12144d0463984ea014406880b10cbe1d5434c81fd0afe2d4a29cc0ab18c201c40c280bb00a2183419f90c301a2099c8268ce707fa3e3c120823b048632a2157c00706b61a6c07880ab202631541578fd9015631540388185018631e41998c7701a2424463b83fd206a3f2c63a42af816e085c63c90b918ed06d600380ab036a0d6c1578c61202631521adc19f034a31ea157c1b5064603c400380b7055e085c193901318510c9e05b829319750abe00381b50d360c8c07880c31fb214e415742b7871e0e5c03342afa0420adc157875301de01441ad81fd0d3a1c84378835d19be0fd4193435d818602ec7b283e119ba0d4422883f9070d0d6e06180bf09ea165c67384f90a0633948418cdc864f2f8c038818500a218143318639016203447f8832700261b5c1ad835d0ea31db43a885b4a0431d4c0c28051205a40840fd502d818614e613a85389fb303c400380c30c1a404c18d82a91fb209d48484fd980a206147ec90218d3a1c8433b90a28d37338c8098c84836b0c8c07880070156170c2db82fd05620b3c0da86b50d36265405b82170526331234dc2b104e60614028819f214619d43a0869b04263f627f6c241045d30a61498c768d6b31b40cf8c54836b0ac417e80ab093a069c0da80ab15ae111c2288c6918ca1ace061866f816e132c315c3af085106d617e80ab093a069c56f862b028e24240da8ae3093e2b5a315c60d157103c600380ab018602ec2e185b70c1a315c6399013033e0b3c64a8c9f01e205e42428c9b1eca0f8464c802f08a208fc64482dd161505e63068adf05fe2c42078c0c32166001c6399013192a)) (q (ReplayFast.packedGroup 6 0x3f246424fa78b12001c85580f3029202ac0d38c35015209c432c80fb030a12147eb8f6519023e9c6254fd781e602ac00390ab01f6061463f8fa7189116260558007215603ec0798659030a01440a481a7186a02a413880b10cba1d9c351815d028e3f5c2c48cf29faf051c0ae80ab000e42ac07d80f30cb206140288149034e30d40548271016219743b386a3090a3f5c7b28c8102be05846198c1b184a09048294fd7890a030c63f8cef188f058480f4c35823e001c05581a71f2a03cc0618d0519a119660618593219633cc8748f9c8b1332147b2815f02c233ec61a8c1d0aae30941208232896b33746718f65090a337a0a4d037090a32ca079c0ab000e42ac07d818500a241347fd80f318e2316c25a82710161050e2ab8cde81e705240a1860d162205240a180f3030a162432c81a506b60a34622465982923fec82680ab000e42ac07d818500a2069c0548659016209c485a80ef187d19662c48149188d16260a48ffb209a05147eb81a5216a418a0a4c0f3209a001c85581a9033a3fd46548ce70cb231142288cdf0aae12145cd4143828603cc7fd904d0156001c85580fb030a01440a48589016242ec0d390af01511626079811f0156001c85580fb030a19743b3867d029a03bc2c48c448293050c0798ffb209a02ac00390ab01f606140288149216602c485a90bb834a42e6654827119cd42d600390ab0156061406180bb00a2069c0548271187e32cc228848503b632bc33a83e10e820d44377837f073a32aa859c0f3030a196c3b2868d188e0e0c1ad4c478cbe1d54339865b0eca1a3408f800701560614028860d034e3e5463c8c471f9306bc7e490a2988f3fec00380c3017e02ec627848518960f848168c468cb302ac00390ab01f63fec0c2805101e641346738ca904e202c406180bf01760f848168cda828703cc82680ab000e42ac07d8051028e050c85981a9033a3fd46228ca919ce11441388b9b0aae1962859cfd7034a41347eb80a9000e42ac83190af84e2429e61f8cb3213711445ce50639fae047c0038f951ff602ac85580fb030a0144058865f0eaa19cc62181db08a2335a7ebc15d01e63fec82680ab000e42ac07d818500a232a46738c7b04e2057c0b080b1185e305c32e8c250ece090431686a31fad414e0558007215603ec0e4822e9fdb3cec16444b59ff6413400380ab018602fc05d907d07c240b4631445387c60f721ebc54f0aaa0ab21b9cc3f18120c3661281c91fd9076e028811881e702ac00390ab01f63fec0c28051209a40e405886610e821c7c32f87550ce619743b386f90cfa196c3b2868d0c0a1834229907d061a32dc5ef8caf06b2414c63a906303b64184659848507ae128c588814d094a154c2a684b505b603cc2278f2683b70d6432e87670df218b432d87650dc619147fd80ab000e42ac07d80b7017601440ae815f1856013401c809f19560f8c1ce83d106e6019c0a281db00250c36826845320fa02ac00390ab01f63fec0c28051207202c432e87670d460b74186822f0482426a186d04d08a641f416e80ab000e42ac07d8ffb030a014481c80b10cc21d04368811f016e02fc0e290ab2072081c15490d30619426e08f9091816e0a42841c60d16222c2c2428451189541f600390ab015641b68398f8718e141ae2ab83d6a0c302ac00390ab18b606140289060a0c7001c8558c750156316c0c280510c2e30440bf816120aa32cc830cc3f21460a3417f81aea0ab12144a35053830a067c61f8cb308a21214252503984de4382229cffb209a02ac00390ab01f6061406180bf017601441e183dd07c21ce41f18453196e32ac13b902d0161114e1a8802f1ff602ac00390ab01f6061405f805104de02c4229902d18c60b7430690d5188d40b632f87550dda0d440178051073a435c1c044538156001c85580fb1ff60614028826f0162197c3aa86ed017e40b40cf90d708a540b60558007215603ec7fd818500a209bc058865b0eca1b8c8168c7d00760e741b8502d84de3fec0558007215603ec028902d188e302461c803b200940b60558007215603ec7fd818500a209bc058865f0eaa19cc32d87650c8a02fc8168c6300760e74032502da146408615482069ff741341bc8007215602ac0c283fb07f22f8c6388cb70152341c39c8ce7033e308416e8c8718a605841464ff586b6338c0ce8c849fe33e5466b45899f2a310a08fc007015606140618051023e31742c48cbb034a00246208cc50b2e433c68280ef09ea332465f83a307f2114408c8f570709162608f80c30b123f8484d4589800e42ac08f8ca50156317416e80c30c1a162465f8f65198234146668f838aae2c821e7c26f05ba003c0088151079e08d22c4c0ab000e42ac07d811f194a09bc0c28051016219843a086d10156047c62e80072156329416e8185018602fc05d86170c2a162463b8f83198a3104146815d02be05846168c1304b630927c1d0ab194a09bc16e860d16220c4c24282a919820f845a9c02f040d1626306819f18824354662411f8186164c08f42b580a23fd208fc11f000e42ac00486cf16a60ad419385889ea70b7457a432787ee0c9a2c4c0ab000e42ac07d80090d9e061402880b10cb61d94322803906bb087403142b58156001c85580fb030a01446438cb7033e341c7c180b10cb61d94357821d04860a2208fc0072156) (ReplayFast.packedGroup 6 0xcdc66040f38c1a01ec11f802301e506e66608caf05fa185c30986150c1a038c06d8c810696306c12f8107848a1ba2079c6170c2a183403d823b1f7e0312078c025018902ae2058592800f183403d823f005e102c1f04005818602ac00280c9000e302c39c859320f9001e00280c901861834083819d033e03cc80f81b90b26001c0fb8ce319f6341c16e80f083ef06e43068b11000e030c00280f30b2606e4064901f020e067416e8c4519ce337c2ab81f7202e33820fbc107033a030c079800705ba19bc66e40078186001c07981b9020e067c85580bf195a30fc6598b9d088e32c41d78b6b0726143c65583a9196906e600280c9018603cc80f8107033e067400390ab0c1a12d40a481f705ba06e467d83d719f2111c58543d781e6041c06180050192407c0dc866f19dd06e60798107033e030c0038593051a42ac0a4819d096a0b742e185b70c1a12142ab8cf30d66340425581b703722bcc5898fef08ba0b241698b1e879f132c21440f3820e067c0ce80050192001c855860d209a03cc853848302850e36683845118a5050e6718c4519ce305c228873902862e6a079c107033e067400280c9000e42ac08f81f704660b741c680f307050e361c683c58e7230721c6c60d21a90e0e8418cfa81e7001c85580050192041c0cf811f033a08cc16e81f701de413405380ab01f60d642428d070aae03ca119cce3182e121437841f7864e1ce4604411f9966304424281f6820f001406880cf000e31dc0838f9518f1041e00280cf0192303439c8c81020e0d5463e4107800a033c0648c0d0e72320400390ab18ea41346438557014e02ac07d8c7b05ba30ec07780f380a200e40e490790469001600380ab018603cc0028c651eca341483e400581e602ac00390ab01f606140618051020e00140ce819f07061964058865d0cc21d9c3a0867d0d461be438f814f1a0a053c7b28233023e0f3c077815105ba0c4466f411f98a6047c67342338c0a2f7c6549037187e32cc65b844d177d053e6248cad19ba047e07782dd02a1001608380f30156001c85580fb030a030c028860d023e06941c1904d000a08cc7b2838d029e19f43b3865d07ae02c20a7c14d029e03bc16e8c44871b030c00380f3034a0e0c05590ab01f60614028854f078a02c2002d04d023e069408380f3018618341c68005061a3d941ebc48320b50c3663f8c4717c500161c6904d0186001c079811f034a0e0c08380ab215603ec0c280b700a202c432d865d0eca1d9c322867d0d461be41eb830d1eca0f3c077815105ba31ec66f851120d6001403243cf988a312c1e7906a861b337416e830c871b4134061800701e6047c0d283832156153c67a411f800e42ac1c6904d018603cc1c180a904e2047c7ca8ca6871b4134003811f01e6196405581a71f2a02a457f86491eca02ac00390ab01f6061402880b10cba1d9c37c865b0eca1914083838d20d6334a1c6c0c3017e01441a88005071a0e5c0324aff81e63342324c0072156329a2c4c60d09070b7458843d7990e339c7c482dd04820544006822e83b71994058410781e602ac00390ab01f6061406180bf01760144083819d033e12d41c181490cb20b74058865d0cc21d9c3a0867d0da241340ed8f65051a0c9c1eb80ef02950f5e16e8605092a156467d8be509063cf41eb83128ab30b742aac60d1f050c9e627848518950a3668384851ef9076e855814905ba33cc2428cef06260f841548b52820f03cc0038185018616240d281db0706041c2aa82331eca341482d82dd07920a3419343c998a60fdc6254233834a03cc0558007215603ec0c28c7f079208ca2aad0ab195a34142a74383870609bc1388cdd1a0a339a1c1d0ab195232b46829038820f076c2c481a501e602ac00390ab01f606140618051016219743b3867d0d4608cc7b28d05078a0e0c0a5800d01de08d40838c52870716240ed83c50cb61d9434681a5030a0b741c18c7a878b197c3aa86730cb61d9434681a5000e42ac654906118e908ce6248cad19ba03bc85441db83b641341198327864e321a119c007215603cc2a780af028a051c0ae80ab01f6030c05b80bf00a2057c0b0823307ee407c6198c1b19de30941208039039208bc35287550c621924009806506a20e5c1c6423382c202bc0a281470c1a3df47c48c21079a0f141208aff04663f3435285518eaa18c22a7d03707ee32da0edc589034a001c8558c3503b60dce81c90b883b716240d28c35028e057407980ab000e42ac07d8185016e02ec02880b10cb6197432f87650ece1d54322868d0cfa1a8c37c867319ea0c347b281db190e0d6c64083cf0aae0f4c11983e3010e09040518c0c83b7051424a814702ba069407980ab000e42ac07d818500a218140af816106e6076c851842f0552129c25981b30aa215642a785550aae337c5f282ac8ab302ac00390ab01f6014411a8fef000614440324551855218145f48ce71efa3fbc2ac855105590dce1b98c22861b057463f815f02c230c41868c1899eb02ac00390ab01f6061402880b10cbe1d5433980f3017e32b463a8c3f21460aa47ea8221041a143c65a4c3581e602ac00390ab01f6061406185971a0a31fc6248cad19ba09bc67a8fd48b1303cc0558007215603ec0c280510c1a052432c81a7186a02a413880b10cb6197c3b287550d1a19cc2c48fa7189e)))) (q (q (q (ReplayFast.packedGroup 6 0x32f64458cb981ca0312658c16120a93276202864d193a10046184c9d832201c402880b10cc21d0438f81450b7e16dc1bc851d1962327c65184a5177a11141bd84f7193a2dac1dc8ca0996305145f4819100e2014405881450c1a120c1194cab8ece1be264bc07b0189311e03e83dc986b16fc2db8cf70a3a40245de400380a202c432d87650c8a019c00181049863051464c82131385303e64490b7181d30965f28c198a3a2fa62818bbc97cf305c85b8ca896a7164c5f24b1f81621a8408c4af79e6e31ea41dc14120311ace03e83e08d5f340c062469d842e2742331cc81211a312a324c26b04ea323231cc2b10b33155c55b454f80b60312280cf3718ea42dc60644fd996e42dc6104411864a2bca1e3c4b1081a104467b43c581720a421c1c0050961051615a81448627196c3b2864500a200e410e903300cd0ade02885030426041215ac0050567100c25842ab88060a2626084ac8467196c3b28645196e01ec7e18113194507ae1588fa0837309a41398c8c836b104425841459fb606d40a28f6519e606e415581cf19c607ac0fdcd07046609c41fd807100a207340fd8503051204120e7c2ab00e206440e742ab81920f120e7cd0704e23d9467983fb00fa0144058865b0eca194431c8cc50e720ffc2298c1c83733f6c0da8d07028a3d9467983fb00fa01c46598fc3193e09d428182ab039e338c0c881b885570adc0a241b980fa3f0c64f81b91eca33cc31c82b50513085c66241b99eca33cc1ce8cea828b3f6c0da8d0719f6051406780d1019232146628c1d066e338c85b81b884ef13dc58d4235993e341c2df85b70c1a33cc28e82018a062c6a0a2cfdb036a341c67d83f7028a338c0e78cb30aae0804119cc9f1fe20022100c1b503f6331410b89d283f7001430686490639073e038800500a2183403d8fc31f32327c11f8321063a090413a81c505520c8c10981fb0d3a1a5c39087650cc61abc0588289030e331419b8c84828b3f6c0da8d07028a42ac0dcc559196505167ed81b51a0e0fdc038819100a209dc058865d0ece1a8c64f81451966155c16e81cd046905160da8c9f1fb6341c1fb80710322014413b80b10cc21d043688481090e2f9c3028145198a085c2cc81b906263cf415982ab0aa63c9a0dcc59900e2064413b82db039e140427e8f26828b01ec32e87670c5a196c3b28651036a01c4028860d216e08ec11f8c1d0482071401a838301120f1c0a28012836b3f6c00281b9040206d42a786b3019208cc07880088d6708047ed81b9036a153c5f2827100fa432c0c9807100a202c432d87650ca220ec0048cbb0d6608ca229c24508a5153e0c9807105ba153c002807d00b6031c7e9454f84de016c1138f6500fa432c00280510c2e185430680b10cc21d04368854f061e1ce41ff825f07ba0314504841b050632f457b839d197d1ace12283ff08a7114c1c1454fa196014405886610e821b4418783230c2e185414980d904c20a3a0dac1b9000a06d4226c0f1163d06d61008fdb0a9e2f9413881b91eca01f4865819300e2001402880b10cb6197c3b287550ca220ec359873907fe0f741f083e3004a0d44062844d01c6140c0da8c72963b419c64946b399ba32643598cbe907706e431cc00501e301f4078454f9fb616dc0dc8f650b7e1474100819300e2183416e854f1076032431c483b994609bc2db8f650b7e14748658051016219843a086d1107503c61ff80e501e20f8241dc60d163a0c4c0fc899c84033f6c002860d040220ec855814919520c8418e800905520c8c19b8c3f18ea03bc228908d028e2c2a41dcb53037201f4306883a97cb02a46734b53840206e47b28fdb2196064c0388051196e32246548275056e3fe433980050c1a0c841548cb9187d2c7e39c84aa95ff01446518cf7199a33b410b803b073a019a100c1b900fa3f6c865819300e2014415b820100b642ac0a4903901620ffc655902d07c10ade03e80050c1a031c064811f047e008c7e942019fb60bf432681b900fa432c0c9807100a21834058865b0eca194410082b7107708fc01786f187fe0f822a7cb210afe2c721c1c03501190ade7ed90cb00e2064c17e864d00a202c432d87650ca216dc0dc8f650b7e147403e860d029232242818b1d028e047c1ff803508a6022a100c07d00e2183465b823b047e090401783df07c60fac01c808d1841073e058865f0eaa1a640828201039e0acc2cc8f2683733f6c2428cff2196064c038800500a2183415b8caf04e20e0c0dc8cdf06420aa40fb80b10cbe1d54339854e83ef033c06881f7190106e6657860d05ba20fc41d80c501ca06e21c1cfdb090a33fc15b8caf04e2432c0c9807100a202e41c180b1019e03446408cc105260cfc6694383890a0adc6578193000a0144306865f0eaa19cc1c18cdf06420aa42a74383880233bc16e83828cdf02e4149465999fe16fc2db860d0cdd0ade7ed848519fe432c0c980710de2196415b46f181a2032466090b718351ace10b8fca8cdf14748088b1c856f0144306807b1f8608fc64d8023005e071413a80b1042600e432d81050eca13d415b90108cb302f47ed848519fe432c0c9807100a23f0c64d82750162084c01c8fab0cb519261998cd68a9f428c193451189ea163a255c0d10192304a226c0510dda1a641c0839d192e32f40e6821703f90f5e10b810483ef) (ReplayFast.packedGroup 6 0x10147d486ae83f7073c00680cf1939073e00680d1028a07ec3248145001a07ec7ed81cf000a0c4c02d8ce919e203240678af702850c4e0fd8145001a03247ed81cf182e2f9464a873919be155c18689c103f63f6c5f28145001a032460b873919be155c030821b16d20ec4672430d992a2f942df85b70a3a33742818bba84eb1d3437086df065d073e0e781fb828a00340688fdb03f612ac65280771f8632346818cbf13860034068814500c2086c0518b6a83f700140a2800d0192033c28081fb00b642ac65e90a719e907ee00680c9181e3f6c27e8005028a031c0fd8c19186a017467341fb828a3f6c2df85b7080214745f48c3081470ec4664400d828a07ec0068275014602a4004815115fe40ba13ac1450c1a09d4241830c86230c94578430d801a028c865905b17ca338c7b283fb06190b6e2588ce282f305e45a14275801a07ec0a280050146432c0a8822f07f60fdc41d862e845f185c3098be5196e341c03d8fc31e6e328c1a58c87042e0c944d041519fc23332051d04b001b07ec0a28311001a3f6c0048b1d13850046028821704e9003618881fb028a01c40288f7d001a42ac36780b10cba1d9c33e86a30df23f6c0a8822f0b122f9466e8f6519be30a42ab906b07aa003c00883e3029a08c40ae8241048a305c06d80a2845f05447ed8f7d00e2014418881fb001a42ac36780b10cba1d9c37c865b0eca19440a2822f17ca309466f807d0e720ffc2298c16845f05440e7c60d028a120a0a8cfdb062200348558145196e054467a8cad039e166c65a41cf80b642120a8c151001a051400290ab0962429a0a8c00d21562f7c6548fdb196e3df40388051062207ec36780b10cc21d0438f865d0ece1be40a286050c1a100c1ff81cf195e12941ac83d1089e112c5888bbf0946159c16d855319d900367be8311028a01c40288fdb0c9a02c432d865d0eca1d9c322867d0d461be41898f89001a33745f28f6519be3ee4835400d828a089c67a864d1efa01c430682dd161e0544006822f048a407c7ca863719453e567be8071028a0b740a8800100a2085c0314f89862607ec0028f891932322420080f29f130c440a28aff842e270a189cfdb1efa01c4028864d01620c441898fdb1efa19342db85bf06f214740a28be903f60de403880510162196c3b2864515fd3df60c8818715ee064a680c3e308490c460fd8145000a34047ed8ccd137e32fc60a840101e60c4465249bf8012323466685bf0b6e0de4281851d042626fa680c1fb1a0232fc2008145000a19240798ca49a0307ec7ed81451a0642ac6804f6185ba0ac45574b1d842e2c72681c3790b6e16fc28e8c8d17d23332680c60d215a2c42668ccc508a23102441c6f306fd19262c48cba85171934324828a84eb02f4306823f047607141208f6084db3f741368c8c83f70514002827500b607ec1f88cbc90773e0418641fb83f620ec19b8f37032507ee13a90ab00b605140a080050c2e18340fd8d01066e0c741908323055233442c980a91a06039407880c500ee220c0bf85570f1e32040b08c1a9a07001463a8c3f01ca03bc062908d00ee05846084cd180e201441198ceb04e202c432f87550ce610046684d0183f609d4855805b028a001467a8cbc99d32f9407280f119d133d6119858919e3100466e4ceb880a100467b4233880232b20fdc27521560514002823319e2164c0548ceb213612c40fd4cf1846609d48558145080a02a4675909b080607ea675c275000a42ac0a2807100a230fc0788271189602c46128cab0cb908ce13a90ab028a01c4002805119e2164c1b980b10cba1d9c37c8cf519d601c40288275215633c42c98373046533c613a90ab00e20144678840506e602c4680840319c5340632e87670df2101413a90ab0806073a678c27521560514038800500a210141b980b10cba1d9c37c8cf119eb32a45f280f1184a337a678c07100a208ce05881450c1a120c33087410e3e19743b386f904ea42ac0a28071000a1814306823317be12940788b11177e128c227844b195e0b6c2a9854d06b20f44676c4971e4d33ae32e87670df209d485580050962073e0a280711a0e32cc0e78c2519f533468518c489973422c0d94c2586b241aa0fdc1fb196521fe3068b1087bb114408c41938322064c6714275800a0f7413a83f10b2602a486583f701e22f8c7c08cfa84eb0f743068005063a0ccc681814504ea21fc07280f10b26031464d80a900f6220c2ab8c8890ff0f740a282750b2602a43068005063a0ccc681887f19a23d940728cd3018a01ec4418557194d21fe13a83dd0c1a001418e83331a0605142df85b706f2164c054851d0a0621fc65c427587ba0cdc13a8403184909d61ee860d000a0c7419982750802334264ec0050c1a0c74199833718f109d620283dd01521834002831d0666324c00283dd0c1a0c84154807100a209d428182130c87190c0584c258326061c64243dd87ba03940a28005184a164c5f28c9d19ba01747b28ce999be0314614c07b1852220a64ecbe5192a30662df85b706f23062612c3dd192a05142df85b7080210146128cdc87bb05140028c9d07e212c4675430d87e2001425681450282185c5f1807d07ba1ce479b84c1083205fc674830d19e20e9c4934ceba096432c68383fb07ee3e7461a4c9d856a05140028c9d01ca221c673c88b0189)) (q (ReplayFast.packedGroup 6 0x19143b2865b04ce01d402880b107e20fd416d4003814600140798003215603c405580611eca01f400680050c1a05440058c6482a301f4002860d00160034002805118ba30e407d8c7101a20fec058865f0eaa1bb41ff86b306a2318c1ce837f08a212c4636400381e6001400180619f7a0182001c0a3037203cc7b283c30006305464c80d1042e198a001c0a301e601f4002860d0006002e0ad802d0de1000e0dc8007078600340288c7118ba315c80583fb01a2085c631839d000618ec00581fc800f3d94006800500a2102c00386b3005a3dfc6318c5d18ca315c62d803b073a034410b80670c8a1d9434b858c81e741cc7ed80f32156114c7ed80f3215608cc3068079000a056c073802b014612ac81c805102a2312c6578073045e02c41f890cb096233ea117c05b039f014432f87550ce6073a0a8cfdb01e642ac119860d00f200140ad80f501ce00b401580a3095641cc2529039056a014403a815101620fc41fa83f71f21054683990ab00b6014432f87550ce605442ab90212055054632d87650c8a016c0288c3719ee00dc031806504460e5c685850f072103ce15a800501e606540308f81189103ce0518fdb056a19341eb84ab01e6192460a40f39fb6193405182b507ae01e4255860d000a056c01580e701e641cc1c1822706ba05441fa83f7079a08ba1aec0750c1a01e4002815b01ce12ac02880b10cb6197c3b287550c8a19cc24183d507ba43941ae43dd80ea014483982170afe071c08243d580a231042258c8c870718bc1c183d487af00340028c7118ba319c6328c5700ea0fdc1eb8f8100c10f5e06880510162196c3b28645042e0344006805100c600ec63142b59fb6028c83983d7215608cc255845320720ad41ee44fd864a06ba1eec2330c1a01e4002815b01ce0de45f1907300a213f403a80b10cbe1d54339844f07ba155c1c6811887bb01441ee8cb2889f113c62944fd80a232bc6258cfb00e6114458f44a5998232942ab8ccc87af0f5c03084030a010f5e0518fdb0c9a19f43068079000a056c073802b095603cc2588fdb0c9a028c33e807909561834002815b0056039c079837917c6014432180b10cbe1d5433986371fb6028c326867d0c86183403c800502b6039c2e185b7059e12ac1bc8be307ae129482c824109f9190e2db83790b7e147403a8cff189633ec808845110e113f610b83790b6e16fc28e805109fa3e3c2818fff05fe190a252ccc121863104668807520510f5e33e807909561834002815b0056039c079837917c6014425281fb07aa330403981cd20220f5a079c60d047e03ca33ec3790b6e16fc28e800d18e2315c281800d0d3a3172331c1eb1891192664d8c4b042e07aa280c00509620182255c005019e03447f184aa894b0d641f980750372183403c800502b6039c02880b10cb6197432f87650ece1d54322862d0ce61a6425285010c6f30f481281188a03183403c800502b603d40738051039a004c01b8c2d1846085c1588f92894b183403c800502b603d46528c2b0c663222078ccfd0d9e3292051c00d20e600143068fdb01e231845f2807902b600b40518557056f1bc466f40a3814603c67ed800501e212948558199056d1296078800d000a1834252850100fa3d941f08c65005a056a280c4a51fb61934078800503321402317c60d00f200140ad80e720e6014403a83f70aae322461f82b1022e19d43a086610162033c0648c751f8a30421eac0610c1a01e4002815b01ce014465b8d07090601cc86586750e8219841ea80b08a030034839800500a231946388c5718ce08cc03a83f7216e3e046058061038e084c064857f020912960788005096216dc7ed85bf06f2147432680f1001a00140288061094a0f0c03e83e1005a0d447bf8c6318e2402c1ce83fb070222a437687550cbe02c40648739181512967ed80f1000a066425244fd8c1a01e4002815b01ce0184629838d19460ac481483d5819e03241ea44a58b6e16fc1bc851d001a00146388c5704660394281807b114e03120ccc6170c1a0662119c00d20d903c611980c11fb642ac15b860d017a00140ad802b01ce3ec40ae85c30b6e081c15482c901e202e48398f3b05260c8c25184a50aae198a252cc53211a321a251cc3f211a31d215bc00d20e6001463880f11f0d08ce0068403017a41cc002860d056e33ac251815b005608fc119855701e2100467744a38802319215bc00501e201847ed864d017a41cc00285c30b6e183415b815b059e00ac073823f01e6033c06481fb07aa155c6408fc5183507ee2db85bf06f2147418981fa856f0fc405e800d20e618346388c5718ce3e1c03a90b7047e302c0e280c9056d03ce1f8907300a203cc03980b10cbe1d5433984830aae326c2258c4a89070144629844b194503ce1f880bd00a203cc6448c3f00ea0ac405886a12055114e0ca8c531896113e2ab8c3e88970ac408b41f783ee312a1eacc871f8a3082189ccb70a0632220fdcc89187e07de1588aea833301e47d8815b004203d40cc80c4839f408408b419981b203840c141459f761912051c00d000a18346308ca900f2028a079c00d000a18346338caf01473f940ad4061832a0664627400d800a051400680c7019e03440e781fb095631dc03b873903ee0c4c0548009137e323465f840101e632942ab89c100c2086c0518b688627) (ReplayFast.packedGroup 6 0x2e0388009030a030c7f9859317c619340058cdf192a2f9466e875306b2140c62280ef015a155c5f3803f002618b43b3865d0dd602c47f480cb1fe902b62db8c950186164c5f28cdd0a06000c5fe85bf0a3a185c306830d163612140a38ce312b2333c0cf8061824e05f2005c5b70012030c2c985bf0a3a170c0058c9b19fe40440fb400b8012030c2c9864d0b6e16fc28e8be31fe601c40c280bb0c2e170c30682cf02a2067c1198061044e42dc11d823f02fe09040e281490016326461e8c73181e0d640778161007e032c00980ad0111002e00182b117de312461d8c090016140c0658c51042a04120a4c003046a052464c8bf509ee002c6504149846a05240059022846b183455a8adb028e24120a4c00317fe2fac5f9850302c22412030c5b70b7e147430680f300c2002c0a48c991912328416e855704ed08ce2db85bf0a3a000c30b860d180a328c6298cf700160ac468584fb156a2b6c85e8147216e05fc48241518b8616dc16780090186164c2df851d02a2069c0058233033206dc0bc41f7859e07da0a4c2b102920b7461f40618c1a0184100c2dd0b3103ce0018bf705ba03ca004c60d001201ec11f8023046a0802136c0dd0046006c1db806a846b039420080c484031834004807b047e008c7ed820101ba170400d806b077610ea119c5b70b7e14741198ca31932327c650848509ee2b6a119c23315b62b44811838d19ed08ce2428d0720462baa100c15101ca100c06241518b6e16fc28e800317ea30145ff8f3917d102b62a88654801b400c046400980063f6c83680ad001205445fe8cdf17ca03742ab8ccf025a003425881fd80062ff41bc805d096a0ecc035804b00923ff46038942801b103400641518b8616dc167860d05ba054464d8c4b05622ae20a8c2dd06f2170c2db82cf0c1a05440fe8201161e113c2ab82b1194508061bc8151096206620fec40d039f16240ccc485064e0ac464f415185ba18345578ab7090a155c1e38d06801302b47ed906d0b6e000c2df860d0a3a00245fe8cdf192a33745f2805901ba140c2ab830d163612140a38ce312b23ff420b806a801316dc7ed85bf0a3a02b483685c3059e183416e80091936312c67f901105622ad2004c0ad1fb641b41598008829318341588c4918a6113c10040f3800618345fa8bef0c723012056cfdb20da170c2db82cf1952322461f82b100c20de47c080a28153012403540a382922b7a030c5bf0b6e32b428e831315d500462e185b7059e000c3068bf517de2ff479c8f6080130b743068f830012341a006c401001a337c16e8658801b00346718d0705ba155c11a400d890a1624186855717c9002e1de87470a8d002616e848510fd001e6698005890a335a001c60d000a000c003831d06420c8c154800d00120cdc80c80a308120662004c00d00160024001400d800607f4005c003000a1834030807d0016056c01683e108120c74190901306460aa4051400b80c201f40058007014a02b4001800d000a183462b8c5d0152316c18e8321047e0c8c154802f00220f82054c00b001a317462b821700c23d941e1800320e616fc2db80ab0152147480587dd12d61ce47e04061800a1834030807902b600ac11f8061000a002c001907301e602a425281511f8a3f0481e8284836b1d043364151800e41cc8228557208d03ce00180050c1a0c74190901306460aa40da80a38c1a01e4002815b01ce3ec40ae8007014642340cb8c84814730ec0c68c4e80c3002c00380a5015a000c006800500a2183462b8c5d042e073c03d8f99047e090418e8321038a3e8a003c00300c2028c00380f3001302ac00440f3800601840518007000a183419082a9063a0c8c855807d066e03cc7d8815b02a206640ae80e70816128c13880a881e700140308003014603cc00340a3800a1132003c06100fa0014306800b000e056c01683e107e2102c14580a2800f01840058f650006003402885bf0b6e315c6328c5d042e099c00380a90a3a0fec281869b0f7640d2030c00300c207f6002860d06420b0418e90ab0c2e184c0e78fb103fa08be0dd834e83fb18340e7800500060c8402f83371f49073e7ed823282a3183403c800502b6039c0158fb102ba000c19082a9063a0c8c855805b00a20cdc0cc84a301720fc40398fb50162073c61d40f38c1a0c84160800d18bd018600185c30b6e018407984ab213a3f3c86040f381a2033c001800d21023152030c003000a170c2db860d00c20c741908323055203cc03c8fb102b6404c165815d0056039c199823f04da128a079c60d0006001418e800d18ae099c82e8c5c80c30184001907301e6160405440f3a096018603080a38c1a01e4002815b01ce00ac7d8815d0006014418e8321202608fc19182a9094601cc058865b0cbe1d943aa868d0ce606bc08b8c3a80c3002c00182fd001a31746338c5700c20fc41fb8b5280c3085c0068c6700ea000c00280510c1a02c481a865f18b61d5434c900d0641002e00180051fa1000e00680050c1a000c630807902b600b415b800d00063114630860d00f200140ad80e7004200ac05184ab20e601d40058c95215632a4078855717ca01840798197209e338a079c051039e02c2030c3f107e6341466e400b80063114005819703122bdc671400b8146000c65d800d18c2183403c800502b603d461784ab0c66))) (q (q (ReplayFast.packedGroup 6 0xc602855917ed00468278009215603ec001819300222ff466f8ca918f6338c06e83f5090a3f6c5f283730aae22040fe8cdd184a1be43b3865d0162032c0a14011800607dc60080dd1fb60a4c00490ab195e32040018c010c2e184c30a83490022306c0bf826102c2091c47141f780123f6c0fb806181ba0a4c06e90ab0c2e184c30a834900220984148401181ba016c2df85b7009201ac16883bd0766144c106400b881e3412004c009001631740018bf11fb641b4638807b0022166c637400b8016018466781cd800604b45fe40618016002466f807118f6061c7ed905b0466333c65d8c7b01a6325402a8267016219743b386a317ca000c5fe805901be0ef4030806b1952005c008406184ce000c5fe8617039a155c1188241048a305c030900084672f9465d82018b363392008c0df00b2185c30a860d077a01ac00d804904c608f2005c00b1e6e00420e7c60d05ba08d2083c48709023c9a008c00b0022000c08340118022002c001828504da300a0a8c00317ee3ce42c440118c26002430b83470016170c2db82cf025a073a005c0090c2e170c2db86130696002c64d8cc119020c9416782af1895002e0a880bb0c26185c004834b0022170c2db860d00161274167820104760a2c1198c7318ee30ec1588211132908ce12085c30b6e0b3c0bc8481090e06e40c880710c0a08cc19280d320be0f3415985530a9a0a345ee8c3d055a2b02159cca3051b01541088f8e8467170c2db82cf02f2121c3068c8d17c2430c5608fef1e562ae40bc81471212026c56742018b8616dc16786130c2e0d2c0dc860d04660a346398c75190e30ec1588200851b05e40c88071064a034c82f83cd089e014c05886610e821b44146855719120abe1588ac0851b06446518cb705623f7a119c60d094a42b485f400b8c26185c004834b001608ca0c2c60d15e22bcc24285571a0d0546309861700120d2c00881b902a2326c6608c8100aa0c940698185056633ea0c2cc81032201c430690cb01622d0c57a865b028e1d9434681ae82a3002414682b30015028e25981b28017184c30b8009069600440058151030a028c1428c9e830b184c30b834b0b8616dc0c28c848147035402486130c2e0d2c15786130c2e0d2c142832500b2028c2df85b70a3a33cc2818b50855f14e4683415180062fcc79c85828017184c30b834b02fe0abc30b817f02a2321424290550016049c60342af864a0a1413b8c1c82a3000c5f9815118050a36309861706960a141598cc4851701ec30b86150c1a098c11d42858b8616dc0c2427782c2248a090c0030c1a30145fb8bf30aae0b742084011a09a0042083c1071801004630a86170012004403d860d047608fc131812101ae008c82441218012004482686150c2e01ec306823b047e098c0118241209606e40c8807104ee04840018bf517e640741088055064a3e3a13bc00317f2048606a90488023413400840a3876601aa008c0090006004460080a3020f04b466940a3995e0b7466086170c260d2c64083250c1a2bd2008c009020e048400880a31e6e1214136c12d19ad066630b8613025a0d1a008cf370021048679b8cb3090a002c001901a820f101400481b9032201c430b86130c1a0d2c0838c89191a31cc16e832501a620b45798af1079a12140588c9f0cb612b43b284b30d1a06ca083c4050962041a08fc6610161041e02a86130c2e00241a581b9032201c43068107023e0b741198121090a321419280d315e60f3405886610e821b440cc8fde8243184c30b834b0b8616dc09042338b8616dc6628185890a04861678178823f01fc30986170696329463a811f0b05041e30b86150c1a097c0bf812105ba06141198485190a041c60e42338c1a2bc45008325048a30320c2c60d18ee304c6628161090a243a090cca5182231d46598161064a121448e40ad800618345fb8bf917e63ce416e8310814704b4005c6170b8616dc30982c7068e05e2004c0030b8616dc3068009017606140058c6118ce2fc462b807500aa09cc826906d18e242dc11d83f71816090401f80a3001a032c35a8c55025e0b3c61c8c690562111c56b40a387ca318a005c0090176000c2df85b70c1a002c0518bfd015a08cc0908ca88467028c056905b17ca19340048c950ea6337c0018bfd0016061405b80bf0aae08cc1ad83b3015201540388c17019602c432e87670d46091c118423380062ff40d380f3825a333a051c00b001202ec00185c30b7e16dc30680ad0146300464d82cf18960ac40798caf024308fc017823281e7183415740a3815a193400580090176185c2e185bf0b6e183416780a3033e03cc85b823f02fe00bc119807100062fd45f78c0517e62fac02a82b107ee00fc0b080cb120e40141e588fe81e70024051819f0b8616dc16780ad001602dc05f80f3076602a409042358aae42fa090c5c30b6e0b3c07986170c1a05fc11a82dd04da155c7f7891115e60484603426d8c1a328c6438c2118a60ac40b088f8846b32246088c3f18ea0ac40b089088147170c2db82cf015a002c1bc8009017616fc30680a3047e00bc0e7823384da145479941cf80062fd45f78f3905622b7a051c0a305ba073c11940a3991230fc15880a28467183455b8aaf0aae0a320fbc0030c2e3ce46018bf30b122fdc85b817f02a332c45f5414986920a4a056d04d0011) (ReplayFast.packedGroup 6 0x22432987670cba02c41fa8f37180502b60018241048a41645fb4011800e00140018011215603c40708c4517fa337c63d8cbb00a60624093807501a630bc074813319c2039c0d18ce3029202b2073c005188a31ec0038cbb01a6337c03a800317fa03cc0c48053215603c402d80790c2e3ec40c180d500d60ecc1cb812119b6337405883550892220c33240e18022016c3098617000e0d2c002800301c230046608c811896049c0698325026633e407381a319f6133422384b7166d039e67c8c4b186603a40018c0100a603cc64090470c2e3ec40ae8183035e0354348806b0eaa19cc08c8447082e33ea070c007002242ac078805b0c26185c1a5800501f603cc09381330016014c0ca80e1016e068c0358397029203746138c83190a03a4223814e81bb184c2668195215603ec06e80d3064a039a0a4c3f521d1039e029807500f21834073815902ba3eca06eccc301ba3312073c05300ea016c01580e7040e082415484f5022e19d43a086610dde02c406983b31fd63312070c005000e184c30b834b215603c407d800b032a014c079805b00f218347d8815b0306039c06a806b072e04840708149029f046433a87410dde0ecc63e8c7f06aa0dfa0a4cc83088e105c642412180b60fc406240e1800a3ec40ae80070c26185c1a590ab01e203ec005819500a601d407080d3064a3eca070c05b000a03cc30b8fb1030603540358079000e42ac66180e1094a41a420b8cc481c3016c824400b80ea001c85580f10c26185c1a5800518763104192812101c20fcc1e4800b18910486855805710863124005844e81f701d40018bf9203a2fbc5f98053032a0c9407d8bed01d204840d18c0307ea02c432d865f0eca1d5434686730366045c08c82a9093e05e2090c00317de014c03a8fb102ba06bc34987410cc202c41f883f50962300a07dc00317ee2fe430b861520a22fac12f82451429004600180110e922ff2056c447163d004600185c10022410c6004011800a170c2db82cf0c26185c003834b02f206e4839801100ea0f34056813301c2065409080b7018e03ec0584121800a001c2e185b7059e184c30b834b015a04cc079805900d60ef42fd82d681f7004403c860d1f62056c0ae80e7032a196c32f87650eaa1a3433981170562323463983bf09f9038661d8c410316034c19280b10cb61d9434681b3035e313425b815d189e068c7d840ad82f241cc1e680750372004403c80030c1a2fd45fc901d17de2fcc1588195064a02c432d865f0eca1d54346867300122fb407a903102b100260748116800f001c02d800500f2170c2db860d0012066c0ad802b1fda081a004c0072156001430b86130c2a00241a4909302ad0026003805b000a16fc2db800920e6081c106801b005600bc7bf80b7015a01ac7988fdb077a144a06ec4b7088e2e8a056c007215603ea004c0e505a20a4a003c00500f21834004819b02b600ac003860d047d001e00280090b8616dc1678003000e183403c819b02b60064010802b1f6203847e290730b7e16dc30a8121028601ac0dd80a31fb60ef41d983ef0a2a0374056909719fe306c808824713e902a605481788147028c621414380062fea090c12d01f7000c6008bf70aae3f6c6024009800a002466f800317fa01e430b860d01f642dc11f802b02b2060c0938cce81f741cc65485571fb62f92030c06102f103ce02580790c2e183483840dd83f632b2056c179089e0f2c56782b11912155c65140618796310c0518ace801300142e185b7059e002406e86170c2601840a440a987962b3a051c2b1192501863a480088023014c02a8c3c801341cc0018bf518022fcc5f7805504e601d40c582b11fb630141fb855717ee416485b824117d6032c01f800d07962b7a002c005001242ac7ed906c800b00146678005039a0042003c0f317f9001603080110b8616dc0518005025a0b2400380a919b1001e2e185b7059205e48278006800b004405180050331028e008800921563cdc0a840058022170c2db8fdb00c2028c09682c919b20014054c1cf19a5001600880a3025a334c004805b002242ac03080a30b8616dc30b86150152098402480e1025a0b2410381c5041a01ac03b81bb036e027c2a783e307e20e2c00240a981c20a42051c0e101460a4a002c011025a09bc0c88009215603ec0e081bb094e400412090a10d4e1c8434186ff000a053c1ac83d08147000c19f8bfa80c30024008800321562fdc0968ca680230024855805b0006185c30a801100c22ff466f8cbb19523f6c5f2855701be028c035804b00923ff412d903d180e2382051cbe51976000c5fe83bd04010186309861700220d2c00490ab0c1a01846608c81195e0c947a94061801200443098617069601847ed80a3015201dc03082dd015a037c855805b0c2e1854035812104b6028420c84a682430b740c28f3d094a155c1928c86815342ac16e85550c2e185412f860d199a321c81e86e88147037c3098617069642ac078805b194a32dc63a832501460ecc0548c750c2e05fc13b8c10814742ac6528c75064a0c1465980d307ee064407d8cad00ae02c432d87650d1a028c25340ad8c2a183402580491ffa301c1f7890f12220f2c4864061a156000c5fc80ad209e0482008c009000600440a1806117f9050e00880090006050c0308c008287004400480612156)) (q (ReplayFast.packedGroup 6 0x364a376c07700f238cc6e881651b311ba631188ba8dcf09dc320859c88a7182c03d807905c6316422942e984ee0ba41c946e580ee01ec03c8d9b1c6a05946e946e181660a4a302c60507ad1b7e30582848d6b158c2b787e685bf182c16f46af80ee01e435a86af1bb2058c6d146b58d6a38da36ac56d05151b4e2b488228da30a6435d46cf9c9a396c0b08dbe869306ec1a446cd81660a42360c64104ed1ad66ea81651b3d1abe0af81611b1d1ab60e881ce85bf15a411487690d8a0b7a355c4af0d5302dc213423580aa071c11a46a781de19d2351c07507ea0de2350c2231d051a7619f828e8d37103c0a146999e4a0f1a2ccc59907ad1a5e2cf86938c821d7a345c2b70c9d1a2624283c88d071a0432b808a8297063c077814a8cfb0cdc145467b808a040a078c3a701e119d60298b1e8ce7137c203c5e30b9505e620381788cdb3da436c466b862a0a7c0ab46698136060a332c6230c3d198e07a81508cc315ac3b4465f887619762e284ea8cb7036c213417986be05e232cc5d104ed194e13b864d8c821682324c0db0141190e2fd85b909d918f624884ba8b6b15942da463b8d923da483246398a560f1a31bc723097118d63b085ea8c671d642f546318ada0f9a317c4dd09b600c2316d07f065518a6086843c8c2f0a0c127461385e6187a308c4690875181618682768bdb0bc430f45e9a0ea179a2e1c2ef0e3116de14c82e28b6b01d403985828b331d6c39d458da0ea17aa2c4c1ab02d5160e26983da8abf0b9482b450181c614022aec03d00a6032c1c080090ab70e24328438182ca02220a2c03b073a0e040a280648ab3155476183a71d7d15561ce83a11d81153e021854e8aa7012404f45518af60fba255c0b90b25112e04484ab03610d8e072829086870d8c1b085ca867b0a4c1a1833d0c3d095e12b844a8a9f078408044fda14a022a18ec31d063e0bd427e4539892209b2280c4c7038513f614f8f5e89d306947a544b586a60dfa256c1b1011612ae807868e894b10347ac44a3800e0532247c29905bd123606f8f42891700d4031448988023d62243c4010845120e05b831c88a71b143b443f187e206c2227c1b50479113620080a288970fb4050425d8806028a12cc25d0c3a096221ac56b05090fc61f8869081e303c4032441781b60272208c65507e30e0c08143e1824604c422142cd85160cdc25c42c5858a16f4166400d80de0032082c05502090f7e0c48fd480130624004420f8312083a1eec0031e71019e028806680c70144031406980a201a2032c05100c90f6e303855e87af181c2ae43d58c0e156a1e9c60909190f463048488829701c40a5408d80de0232048c06f01210536038814c8703015c1c0408980de02221e6c07507a50dfe02b837e870f015c1c3438580ae0e120ffc05503fd080e02a82028233014c08c411b80a6046a08ec0530239045e0298116879301d41e8408b80de022a047c06f011d0a9e2e882a6878f17342f442df8c160b7a1dfc609091d0b8e30582e285c3182c17043958b9a17b21c9c5cf09d10e463ae8712871f1d7439942858eda0a121c6c76d0d5108ee3aa823a87171d5438643838eaa19aa1bcc76513f908d63b2823486e71d9437b43698dc21b7a1aec6e10d990d6e37086c0869b1b8435643458dc21a2a19bc7290e4d0c9e394871a86271ca438443118e521a22186c74b0e790c163a5873485df1d2c38142eb8e961bd2174c74b0e5d09a63bb826885cf1ddc39b42db8eee1cc215bc6d50e210ad636a86e6847f1d0411f42b38e821c3a157c7410d2508e63b38238855b1d9c372428d8eea1842145c7730c210a163b5861084ef1dc4308426d8ede1842134c74f0b6908fe3828434802718f4009423d8c6a004a11dc631002508e63168012846b18a4009423381de014c7e342318c12122a106c5df1eed082e02e8f308413037c797420781c63d02050c0770141080602d820683fb01f41ed41fb80fa0f7a0fbc05b0415073e02d8208839b016c10641b980f608fa0ccc07b0471064e03d823c830b1834174417980ba0e3a04fc077013d027603b809c80d70164035415b8c1a0bba0acc60d05d5055e30682e682ab01e478d415380f205520a8c07902a5053e03c8158829301741c8414380ba0e4a096c35f1e9d04860018c0281f7000c5ff40f380062fba078c6470ece19a408140e789b60da2070c74b0d5503762bd825a816302c40b0815f1b2102c66d281631bb502b631280a985ee3c8a051c05d0729018639086d280230d3430d834480171b5438040078eca19ea002c01119a600140088cce800b0014008800b0336170c2db82c9000e183403c815b004202c2003c0050b8616dc00882c920e6184c0038617068e002c0cd8fc50c2a028c1f780a88017001c00881430b8616dc16490730c26185c1a380ad199e018400590ab01e1002e00280070022050c05680f300b2170c2db82c920e6184c30b834700f218543068179079a018485580e11efe056405b81a300d6096c05081830252002c06e8c7881c30164058c02b040d02b600280f300b2004405680b700d602c482883bb027102c630a83ee815b00140798059002201e430b860d1f62056c07a8183027203541dd806a8023001c0028003002204b46008bfd00ea066c7d8817102ba3f140018bf917de409c5f58bed04d2014c0ca803d015a) (ReplayFast.packedGroup 6 0x85c75546f1818202d4214410584ce0412376c5c50b92075a374c35307320dfa372c2f50c3d1b4e06a806a8cd70bc4335468580b2070409b416b8d0a05aa2f6c60d0bd914be2b8852e8d9318947ad444d889a0f0235ac46f08751a9e26983928a5f0db42978392833b067464b44bb89b212ea2f7c57f09aa0f522c8c2fb0af6026c12f40b18f9a1a9c0588591103607a43f845918102188c17b870f0dc902c6455808105ee01dc03d86b50161114e6a08e79073a39ea058c1f901621a9c36480bd0b2202c441f84530d4e009c10080bb005201ec05183210da617bc37688b30dd215fc73546ed9bfe3a347438e890afe112443946e980f20b7473f887b1bde112471e46d380f601e47348e3f05ba3a2a364c62305be17fc23785468d4f020417b807700f61a9c2a286b58af20982357ce671cfa155c74246a788a602c435387bd017a1f042c8857f1de51a9e22980b1017a01f403d86a71d4a3b9c2c888a30aae3bca353c453016202f42c8802704021a9c779857f10451a9e0fc8e828d3b229429387c488a7114c34e85350a461ef234ec4530f9a147c05885370a4e229442a847b1e91114e22985df117617f629a87cc88a7147c04085fd0a5614d422987b68bfb02c428f82df01021f14296889b08a715e41a4c4d909d50b7e31185fc8493188c23985fe810320fc04087ed0e0a1e7c058888b028e1c4c03d80791c810206124829d010202c4387807d00f60d243f4888508a6218416f88ac88a72234456888509221fa42b48229110a114c37481470f320be430f8577100607bc44d44bb8a7a13aa254c24b1b510d2643d84a905f202c431180bb06420d22254c0b1017a02ec03c84a90976391c44581470f3d12ee445849f11250d7605e80b308510c2601382008493092440a807700f20c243818786867f19f425d4309828e205c24887d30da6182c05e80bb00f212a44098231093e0c9c635828a849302c440a87050f0e051c12487d2810302c419f86f701021e1c40a8147049301ec03c8e410452208a040c0b1067e020437b85d706121a74124887d0ade1ff403e807706ba0fbc38f435d8b9a182c146828506b61d6483285eb01fa11640e081388493173403b807b004e01e424a8147053a182c7208d9d1be20924146835d05c20ac41008e3a8d3b0cfc05886f706120a7403b80790ac21a7424a814708a6091c6ce469d810221f40e0861d0c321c42184c78f0d3a175c058807d00f60c243c682df0f2d0c2618485cd0c1601f403d80790aee1e4c3cb852b04520f1c7208ea30eb21204142469d8f1e01f403b87830d3a124c1f7878c8d3b0c2414e85d70b9a182c146828506b61d6415381ef0bd60f1c07e879308b2147c32e843c897b07041a742df84520f2c751408180ee01e4381833f01020b7c3c784910b9a182c18482850eb20a341ad84bc8c9b0f2c59344bd8f06175c3909064861703f438c43098ad21e5a16fc4b30f0e0be437f4081867e1734305849901021b4c3b48f6d102a051c1188812810302c4040833e849f09e412740818bae12642e6860b00fa01dc036807b00f215bc1458285066e1d642f5845d10e60a7424c822905be39047038da91d460c2c184808102c21a9c1fa84bc867f02c403b802700f21f7c10087a1067e1f4c14e85d700f2051c6f88e3b05621b2231cc7590d72419219fc7030efd02c638782d511761ad4058833f0fa60a74013807904021e8432686f70efe18e4198833b0f9e1abc07e8127054e1adc3ef86c5028e0b843788e39043a34c231cc7a1053a175c30586390fc2189434e87df092a1c3231cc07d00ee126431c85610dda0fbc3ec46398bae173414286390eb21c8607e85eb0e33116422146f5854e0d6c3b185ea8c9b0d0419c869d0c991bb62b387e68d3b158430f464d867e1a7419c8333004e08043e9829d0c161c843bf86af01fa1f7c24a86398b9a09b47b482a70f9d0cfe415833f04f21bb437a85d70c16173438c85610af6193438f870d050a1edc3ac86388e3f126c24a885c8c9b175c3c9877d0a56193238cc2f700ee01ec13046ed867e0d0417b86e58af2187a357c6e50d5e0b74376433f80ee01ec12c40b18d6a1f5438c82d5117620342eb802704021ea4384875f0c821bd43c482f700fa01dc03d825904c209e4199833f0ac21b943768837016214d42ab859e8e330b5445d880d0d6a1f5437a878905ee175c38788330c1212543d4871f106a189438c861e8e3f03f438f87590d721fcc38dc297054d1ad635a871a8e4301dc03c810d03011c1617c807700f21c1238fcf1908ba20c238dc7a903c21fca38cc5610e191bfe30585cd0da61fc440b86ff20ca0d6c146849110291bb603b80790dda1aba364c6c905c11936384864d0ebd1ad637b86b50efa07843c146b585aa22ec35a87b303c21ff235ac495028e182c12086b50e361fc438c87a48e37090435a829903c21f0411484528e33175c386c5cd0e191b26364875b0e111c4e11488b28e2302ec059829106420d2a372c07b0dca1c440b081631bad1c46372807700f636340af8da08e1f02ec03e832100091c3683a87098a6a0f1a382c1bf02fd1c0e0dd810d02f51c061e583d08dff01dc03c80fd03011be603b807902fd1bde17c807700f206ec0bf46f585f201dc03d807904b20cfc0bf46f18562084c69146ed8dda0ac46e78ded02ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3d623a7c74f1e3118b63168f188eeb3da415347738ad60a323b8c0030fe91dbe14386528edb15ac5e8476ba0ea0e523b3c5d714c11d963038aaa8d5711742c645ef8ad6158c551444b835612b219cc0cb089502260698088841f032c19c411388061aaa01fc03f041d013e0278112870300f41c045018346054a1cfc03d073d092616a824884af158c2f74121833e140207dc0db04ad0026029800881e702fc02c805d01f6030407984b10241146e0d180f88a13142428d46d380921b4a3aac1a302a91d3603880730b6d1d2607e84408e830a7c16347378c321cbe21d85bb0bfd1c9e3a2859e8e43171c28c40af815e0e12389c5a10d260e52382c5c905951bfe2b1856d0ad62e32378cb730afe2dd236ec5e309b2144a33fc5230a6a26aa2a9c0d50aa505a624a81688cfb1384018432186420c7c1788f5e8c6b07440cc40f981f228ba2acc2130e6d15562aa855911a607a446f455983c207944794555917a23340f788be8a3716e42df85c5039f07540e7408982ca0222262c173013d0ce601e8338820b071c08244ad8cfa12fa22ac4c90c3d0f7619784bf066e1b720f5c19708a20462044c24b0111000e1ee81eb00051046141832e83d703f41cb81eb08850fa60ca851a8627175422a83130c690f761cb80c1016a10a400180fd00b20eae2368136873f0594065808a87070e0c33f433982ca12b2133c03d01961042122c5c50881000e1cb80c1016a10a4236800281e7127406080bf00b2009401080f30d663dfc22883dd10cd083e125808c83d7132c378413184523c52006c5d50bd5000e098800d073a0e84714800306720036001805d00b60034749820f1c010036098805d001a38b41d38e26801b000c006805d03d63b0c107c44710ed07ae1338131042e03440018197073e1d2424e8fa103d60aa4107824487470f1c7b982a6848b01746f48efb048a02fc312831e873f04c402e800d0006016c1cf8edd1c3239fc7568451042e1eba1cfc05d0006016c1d08e171cf61bfc107c4470f5d04c602e8059041e1d24001805d00b204c46c08d2d0673114443b413180060ce4006813086830e7c1d28d76826312741a08397018202d402e8059084a0e8c07d8d5b1a56111c098861f0af60fb43ed824b1a250e8e22288768263189409843418c36091219cc05d00b20ce2098c7210f5d003602e8059001a04c419ccd1d1a3e0e6468d4131801a04c41ce83a11bc904c602e80591bc23cec09b400d80ba01640068131041f35946b383991ac504c602e81311dba0e9c76a4131873a0e8476b400d800600341a087048227044c78183ab1e09044e1d383a91e1d013e1ce83a307423c2a006c49d024613343a440038e921d543898113001a0e5c1ce83a1098a000c06080b51dae421c19c8424801b04c43a487550e26044c00683a1073a016c0278e611dae38a47488555019e0624107821704ce07ac15487411ded013e26381231dd1003626283a1073a000c1cb80c1016a016c02780230c3e3c247148e910aaa131c1f480d104ce39842128f0703120f8c2bd83ed07e606646e1800d1d4d044e389875500ba15643a481310e4e131c73180cf00b63a4c3a6811300ba38b42638e630312033c02d8e93017e192c15781b30646421c761820f064a0aa418f8efa8ab31d2409887550e261c9c2638059027a1c4c1d3874902621d5439384c7098a000c3a68397018202d402e84251cbe1cbc2ac908706730ce479182908e5f01747138189019e016c74780b501821094001820f042e0aa41588ef50e5e0c8c19881b30c3e1a441f68fe709163702397c0bf063d003601a800c8e4f131402e82451dbd131602e86250eca1cbc26287268e5f18941d084c50e5d1d963b2839d07421314784476580ba016c3b284c51d291d9610b87c88ebb36141cc8d7c8e271d54389875c820b0844082475d80ba01646c48d83073235ea122c12309990036122800c87d3030405a83e908491d5623687488ea7169c153474f8eb21ae438d413180b201740988deb0e9213042638136826304c41ce8de70e27030405f84b0826301646908d151a321d343898d170262347c22484c710d11c4e02c81a9026e11b402c87131a411d3625987488e1f1c3c6a5474b8a96152426c84f08a3709cc0f545178a3616e428b4749872e1bc2208c16508211d1e1ac83c88e8302fc198831e8c7318e41ca44118822022a39ec2ad0c8d1ce6143832e828b0d4c0a24737843a39ba399c81903f22252398c21104263572394c35306e11c8e1a987308e3f1c4c38f82d508e61ca402d8e971c6221dc391871f017e0b4c39987a705620c7c7804733842e1cbe8438eca8e5311cc43b87290e5e1ccc39147358b8a10ea399c05d1c5e0e8402d8e03018202d48438e2b084e383c01d835307c6034408987318c8e0ab41b8472f85aa1c7a394c71f05aa016c02e887708923a5423987230e3e02fc16987290f4e0ac418f8efc8e53016c02e8e95042e1c9e8438ec48e47017402c8d891a5e11246c14721850e210238fc4730e26017402d8ee91dbe386c74084490e3e177c2f0886f102207e43d7471f9dd2017476f8e1b089217fc3118841210e1ebc1438eae8e27030405f84ae8e23030402e805b0bbe164c28d46138c1a184a387c2111abd19a617d86688e0b02d4149470380ba016c26c85188dff017402c8d650def) (q (ReplayFast.packedGroup 6 0x942b18a4e804b05d4177802512b202ac5a98bc081571edc30485d105ea09dc145830d066e21c425680ab16fe0f2c5d6862304ae2ea41068420815718243b48f6d05ea02aa256c6090ba209dc186833f16fe0f2c59d8a350506095c3298ba90a3e11fe26c84ee867f18243b48f6d0157127c118833f02823d42012c2ef004a15dc1f7847f092218242bb80ab0ba20bd4306828b066e217424f84ad0cca2eb2256c627021a17ca23fc09700ee15dc355440b88ba11845b342ef9126102c4ac82ee87cf127c31b8b2685df1edc30382ef126e208a177c7b70c0e0bd423f8b7f0796174413b82ef095a0f9c0d4807f119a060a23fc6071569102e2bb802507de2abc44986070ba209b43ad847f0baa102a23fc5e50156189c43b809700ee15dc3db847f10e613ac28f87f50bd12abe04b80770aee1244355c8870d55233607e877491272efc2488b1f0ba20a2c19b87530922276c438caf10971219e2b18af690bb15dc25c8459103710ec406c5c509e11ff62b18ad08f6f11644fe4753821a1c9e23884428b670434433447d885a16cc3db4175979229042b48607176a00942e88727179605d44ac8b8b04ee0f2c1868257178e136429d84ee82eb2f2452085690c0e15dc05583ef0f1e17cc2c78bc702ea15fc23e4727979229042b48607176a00942e8872712b22e2c13b83cb061a095c5e384d914822f2430385d10ad209b43ad8ba30baa2bfc1e34727911e224c2bb83ef012e1aae23f84f08cbf0c54438447f8b8a137426d87fd088111f623e82770c82167428f84f288fb11f4789847f1c9d11f623e84811ca517ce22184410be619722f5c42d0875102e2f583c708b2147c32f43678aee12ea055c5770dc9009601280ab0d5607ec017801d08e62032055c0ab119a009417a860d0786294451d8491081621744fd85d706ce07ec017801d101a116439385ea86cf28ec1e1857706ce13ac28f83c70e4f1d6438a8b271469102e52886270c3e15dc55781fa815723347b28ab90c0e17441e1856901561aac623840b0f1a256440d46ab85ea18342bb83670c3e13ac2f9881681572ae446680ab0ad2181c2e883c316ca0a343b4835b1eda1c9c5938bc115be175c355472796c607ec1b2844101fa1c6c56b40ab8ad23d9430385d1078621743a980ab0f1a1c9c40dc2770ed20c347b68257177a2c9c5d447279eca1e342b483c3092225645a18bbd0aee0d9c141857f04ae13ac31f851f0e4d1d4e42e856905ea181c2e8860d0786189c30f857703f60d9440d8b3704ee0c343a9825717b12e3607e84428f6f1edc2204b8595b2124c5654b6592b22d8e2bb836709e121763358b6310ba07ea5b1c57710e721cc3354b5388e627f259bc6270c3e15dc4ac4b1f8c122efa58ec47b1e8d2c6e299871295ff147c2774af78ade293257ac57709e12bce24c84971269293e2b78a4e95e3127c5d54ad18ada15bc5134ab997922efc55c8a4f0ade18242e883c315a12b6e2eb8aec95a30a2c1938b2717552ae62488bbe956b1754411436786ce1fca557c36506ce110421d80fd08b213c42b087758eea168c2d686f4952f013404e4a8f85fa21ba500c4990922250a4fec10d088527d6527857317a5276e22e846116c9271621783d0937f07bc4b3c1e912cd26ae0868440929f07bc0f4896e928b25145d98495129d25162488499128926865438493152d25ae31a815691f317142dd88f892c7258c4788495152d258e248849911dd1dd62e6877492b325642488497170916362e6858c92b32e2c2498bb49297252c59884931679252e2488497165d24de2ea8b9c91931244464491f88c22d8a488c5d30baa2ea2482c91d0922247a47cc2050a3917a62e685e88ea717341368f690876110422c80fd0ea6208a3c4c1ab0f11238e79285e691bf03f438d48cd948207844e448bd892e252a3bac82304da169c3ba48958ba62e42446c1e11389222e22f8a8e910b07944be410581a60412441c49b119521fe43f8b8b1103126c4a8487f892e126449b487d978a125c5c7487b90f62a1c24d88f090f7125c24c88ea90e721840cc487185a21d02437cf71078d1a662b286990d4d210613c884090d307bc0f4896290cf06ec0c1486189ba13c2319c2970ea218ca42ec02f033121660f4897090ab0a5c2ed82688dcb1834372484183520cba41dc1c1099920d62b4856713b520ce178829f062a0612418c27904b516262ea893e865b0d141b481ab05e60bb40ab814105fa1624196807f04f2097a416c0db013d208e2e8858c9037183414f8672902f0ffc21d84370d6520562ef851c9027419415382971565203603e843908751ff608580308feb175c56b47f387fe1aca3f8c49f1ef11f9e2e685cf15491f860d584be8fbf118422f8ba08fbb0bfc31647db8006216a3ecc00310b11d2e3a584f28fab11c421d47d38baa1aaa31bc7150c6d1f0606f806a8f7705042db47978ad61e5a3dbc0fd054d1ece17e82b88f4b106c0624025804a1e923d7c56b17491ea62ea8ba68b0715942c147a581821aca368c60b0ba21b42336c2870cd91e7e3ac83c68f330bf47b747978a561daa3c9c28504da1d647b48753078d1e3629d84d90f1905be0d5816e8f1f14ec1a4478d8bbe144a336c71b0cda0cba3c4c32f20fe0f1a3c3c56516891e0e1bd85048eff179c3bec5d515291dde28e85150a7e) (ReplayFast.packedGroup 6 0x8547364c3b8912260e00e806a92df27344c181ef12dd30e60f081e515491a4e34985a09137226c52f81e113e5226e0f481e513ad200e44d87e903de200a184c309018930ce01c8c32986f03bc08c417f85f205fa612c189184930d60c58df2986708740314c3188921192617c03500c930b605b80c308490b8614e82e0984f062465c811697d339ec1588ece911f037c1de84290da610841ff83ee910f07441004509876601aa25cc50909e10af61fe84b880ab014c02a82bc8c7b127c31e46338ba218ca0dbc1b7062e00423b5c4950509196e2e6849b0ed50f261f5865a83b7158c2b689b2811f066c03c80e31fa5002e1ac83f300ae01d40c781db2162002c803900f079242640a3808e90b715ec147479b9ec610a23ccc197088e2fe2374c3f90dd11c7e1f9835906fd1bd60758187029907f604f801d03f903c601b80f08ab70e7c2ad80088cdb0eec06f84c1084512de61686d6895f0b6c28242498af212ea006c00d000611c442d400d8492016409b81a9001a22dc5f4871e801b21dc447845d001a1d8419b8be90c7a221a124cc27100e12bc43b84b701fa223c02d810d0f36092445b85d50dea003414a82970ec620a41b482d1059e1e644244249911e0924169884910521f240d5866c896f223c02e845d116e1c7c0918447088a12dc6fb44af90ee309c4478059095e117445b8249021a3d1409e44af90ee030405f84af185e017470d8ee908923b7a617c05d1dba114470c485180062142616c6c7185130ae0a3823091bf237c21f4c2985320b82613c00310b616ec3ea4c25819e06bc611d01500c9008607980bf004217b430f82f902a11a4e34983c69843016c2e385b905953076305829904d1306e35c860b053211f41344c199a82140c6b242b9853a0bfc15c4c0980ba016c2f18c090b8e0b3a439c57910e5305e2f1851c811300f40444c158136154233ec5650cf9304e2bd84f08d4f1594353403f819a00fa1c0c0cb07011f9e2e887e69823178478e433d81b60cf2607c18917f13036249826c981711a4266468788da13320b4c1690d0e419241dc46d10752e4e2b1856d17252b260dc8260934301dc03e83ee8737013c6bc839b1b150c7617a807900f602ec18e8ac881ab0354050485d90ba2682275c4db09d530262f185188fa7125c3e94c0784860ca21f3c49107cd3016304860b16212c3621b844095fb3014586849315f93016248849715f5300e2ba85691665300603c807b1ebd2ffe30d8182895312a474c4bfd97fa3a7c1238db697fb090c1258dae97f70bfc5304bf981d204625fbc6b300090d961b281fc97eb11b42214bf39ace3ab410b8e7e87370e6c6c04bf1806e01925f5c995133a0bfc4d4422397d6088a211c40308451eae00187aa97df125c25f4bed9cfe084c6b34beb843a08446a04be9911e221c24f887697cf35a475882171d05088e73682131aa9086e1118e6d043635525f2c2d3058d2ac614c829715612f8e2ea8b7e97c317544dd42238432088c6a04a5383f2294a5eec46d08752ede5ba845f1755221621688848a5f134c2974a19844e286255ac5bb087528c651889fc954710dc21d4a3188da009250cc3c307b5259e05b831e8f07152c289467d89a60f5223ac5d510dd10762bf8782882b177c31084751ee90cfe20e84150189009619f8025178a0cfc5a980250cfa2f4450c896709222eda50cc45d1749259e012833f0cfa2e940128b53067e19f45e885d515462d944fa88228cfb0cfc012867d09222ee233ec33f004a19f42b48a488cfb19f4303833f004a1f4c5d3488581fa10f23e9c5cd0fa519f6012833f16a62f52055c607092602aa19fc885067e259c0f7888489bf137c33e4885867e22144f0433f97ba28c4230845d067e07bc3a98a1894632f8c19f8be117ba0094248860903de28c44fa8ab497c70cfc5f08bdd0aca124430481ef156a28d219fc7b715562f8417a85650922173c19f8a9497c32a6c5efc1e913852f765a9894f15592eee2b98565149925ae1b986508c67175c31947978b9e1e5a442c1ef11091d0614f896b0e812ece4d884931379025e04b818290b307bc42c49e9852e17741c8485990b227a25d0c6d7082127d62b189f4971707844e54a398c12181c51c427584ea16825b2c6090c0e2eda2edc4d50bb615fc0fc85068f4b104c3d24b638a6a0a1c3894b378502167a593c3ff188d2c7e304860717052bfe23d82d51e912bde0f089c28e870b4c30042db85b61d0a4f2c60717b521c614b86aa8d4b072411d86a5213120d641a887113c92bc630486071761101e26c840695d7181c58f4add95ba159c2b48a2495bb2e1c2ba8a3e8b3316641e34ad38aee007404b82ee95a30a5c2eb82b8959301e400f818495730a940ab4637892218da557c5d70ba62baa53dc45d14f518de118849f0c6d2a260858440949f13542bf83d692ef175c2f4402596a6009232ec43b0c3219723bfca9b093e2a52012c10d11261d4c2218459004a2a7c42e8aad0eca1ff42e682850eb21dfc299853512ed23362e6876a912715dc0868873901a1102438c5751511217624b8491150906160c2815900f60a9615182a500611aee24b84b88d57174435d46658c12181c5a045f38c12181c56e44ad892e124456442ef8fe60fba13bc3ef04af036c21441758baa175c56940ab8ed23db47904025894e))) (q (q (ReplayFast.packedGroup 6 0x22b4491448b8192122a459cbfb14d50236065808c85c30bfc17048ad85fe2422165c5c7059522ae54e88f3035629d23c3c787168d22962308a5691431774577483b8212043c0184289830e22820d2c1a5051120b60c4811c8e03124c38043ab83820eaa350c2170d411d1e1f987468e4311c441646f58c4a20ea374c0c9185d0f261ff83c88a331114374431d82be1bd20dbc2d1036d00a6014831c82e305c4390440f8a32103c2c947778bbe1dda318c5d113d10c7600b831c898b125c31840d781ae1312450c0cb1141228e0c78c368e0b16ec38246f98b72171c2df86f88eeb044408584de8e931d243ba42dd83560b72423c847004921362398f7a908f15ec372483f893209b241ccf5d1e7d20de16987ec905b043c21f482b8ada1672413c20503ad1a5e34b83c69017136457a48038af6184a316c2ff05c2057c31647ed8a7e2c723e6cbd90afe2f6a273c07320810c2627383091b29176e29385da8f8b126446b42cb839e0b2a09ac0d502691ef62eb873d8b9a41da13ac1ab04e91aa6305829d0ea1139e03f8309049638121a1c3431eb1088631285ec80d3088427380690e7a0dd2078c0eb01e11a261fa86888b53030c354439384da16a41c947958ae2159c5e9478d81ea054a3bcc04d10591c8607a819b02a51c3e026809e8df30d0c0a446838d0634ec1098e548d0708741088d38829b010406581610d060532370c2fb02f91b7631a82ce8c7718ec6dc82431b610d1e30c861d068d1a762dd85c905911a562bd84248d03158c52746638c32190e20b83ee858f171c2dc82c68bfb034c2fe463b8496091c7504629822e3e7c61940ad884a02b421441ff8afe274a033c1ff0072019a1eec0df07b917f61358ff68b2b10142ca4597819e01922abc679056e11921c2c6790de60e1223dc361088110f61d7812c87bb0ecc4c18f3280cf3e6c0334289880a0a22105c34304150d7e1af820a869318ec6144335887a18a4331433395d22d3c17f8b18864328544fd82ff1411097e179825e8613091c1218d9685bf0624224811c836b06d434a42dd89320f7213fc00f06fd085610a8e83042635a210ac2150442350212fc2ed0342055a10dc21b17cd087e52e89f103de2b8210ccb0b15ae0bfc59d417f92ea21a44d140cd8e1e087c11082151a7d02ae2b380aa801717f400540879e323dac78a407d845201f403b807b00f2021c6d68d9b0796051c41b40bd80ee01e40bf401f88d2110a005c219019a002c03e80770aa2047c401400b801602f4014801f014502ee03b807b0c32186c130401f817a00a40058f590176147c2378c550bbe180405e801f01660b4c18487350a29086600580bd005222ec7ac8415014505662bd8f2c8017002c11087cc810315e4364400b8102002c405851f0d3a17847b380cd023f15dc4d040cd817a02cc21340b180f601e414f82ec8103002c405851f18aa1b72005c51f1146002c366800b010201ec03c851f019a02c462f82ed066609fc2de82df11490336370800a810302cc00b806b0526147c57f869c8017147c0058081017602cc00b806b063e2bfc45d40818016020406680bb01620c62066c0810016202c05e80bb00ee01ec03c851f063e0c842ca827f05e216f462988a50aae0b7c19a87bd0df208643ca8d0f1a66058469d40818016009c28f8201017601ec03c8721064101b662d82470486343a005c80b00fa01dc036807b00f2147c040825f08f61de441388ad108e165c0ac883905ba0bfc69a8d511a2235c46ab8d29045608a411680cd07e60d640c780ef0016047c37e83cb0d0202140a6415980f601e40ac861d0691165e4058847104e01ec01380790a3e22940fb85971072056c0ac85c70c3a13b22cbc2dd05fe13ec6a1444b8932112a23dc80b04be11ec455827f817a165c01381f704fe315a23dc0bd0b261e3216ec07b00f2354c16e8d3684ff13ec2ab425f84be190c23d807700f620ac13f82590fd909fe17f88b300f608a474d827f0f9911ee28f883f00f601e40ac861d0c3611ea321c081109911ee059801700d611ec321425f81021f14423408180ee01ec62e80810af20bdc12f47c58f8a147c191801f017602f4059830905ae30f2451c0b3003e02ec05e83090b26145a390c5bd0e41155e05e8595004e07dc03e8d4700f6155c6a684f71145155e69e85571a9922860b081b0901722843e681e91015317603d807918b9317e03d807905e6056262ec2f102b1316e686824b1a9d0b7616e8d6e98b30a4c12c4c579b0e13e46a24c55817a164a629c07b1aa601f46bf8d870aae22b43c688a298a311bc2214245848a2bd2627c6070ace126c14248e391c61a9a59ec94709322ed2482c9050932125459e4c4d8d6a10dc1774c4b837604343344b0f8c1a2c3a5d8c57909e1036613080d9013d2806500894d092a2ec2624c6070ac616324f0c29b01fe0a9a4dfc4990509046e074811a83ff071c10981fe92fb25f454e81e513c122364df888d147931160ca8bf8859f178c16742e3853208a4171459989aa15fc2918598988715fc2ce483185fe3c54194822710612ae611b82ec883b149420e470f8e1e084c10e8e7285eb00bc013802300360bd455c442b8baa127c21543f181d206241f840d580920352380c42f0e0131062eb870889e715dc2794c3f8802050a61ecc3d1d6208447414c3d843e) (ReplayFast.packedGroup 6 0x15cc57247b191fa125c48047ad95e625323d5c49b11791e9e07e906e8f4b07844d647a38f46285c2b38a1e8f4715a42ba8b5e8f23051c17147858452021a3bdc60b0c0e281239ac00b0a3e13bc2e284db09ba0cec22045ed8e6a13ba299c5ed0a3e1dec29984ef0b8a1f523c0c60713a519fe2e98a4a8a6714cc33f477b8a3e11fc2f647759b9239440b08e64862f0b4418b82c48b670be42d9477180961f0232fc6350cbd1b7614f83150dba19aa399c55509321dfa055c14701551c4624b8a9e8e070264177468588761a0e21b833b088518be20083428bdb14ac2f640f581ea053a164c29f062a0b22314c56d0a4117b629a89ce8afb0c5c06245238afa148c49345c796e22a042c8c1e9135912f631284bc82d705ac1df457d892a126c5ac45238926249228ec51d093612645ad451d9252125c49244e98ad6158c5b744df8ada15ac5ae447d8e3603f421c447988fa18ca215c491085511de53d8a7e887319a4420831e883b124453e40bf85f602fa0bec0f902f90eae0868bf4869f175439e4001800230ba19fc00117750cee000883a866300043ba43298002137a184c0010c5d023e000808e859f000419f42b180021e92152c001054906160008184833b00040ce4261800213a2062c001018908560008f1e806300040184193800210e20c8c1ab082103ce194822704f21642060c1ef143502fe2bd809b04c102d63038b7480bb152427640598c123ca2006c0d10c51000600080bf05aa000423c800c8007135420e4001801a000402c851f0006148c05f82d10f561e8c40887a708ee0a5c02dc0fd0745016600082b10f55008e76e8e7f0a063bb2010c5710a41000e3e180018002000c3ec40158ac62332001c00110a200042ea800d017e016429183ab05a203f40018771101e0a5c29a83a28003003405f800105a2000405f862501e6008417b861f0af20052010c0b500b601641488222802b3084060805d00b601642c98215182e1512000c57d104a00043c28015103207a43f74015817e0be429a862501e602d400a80230c3e15e42bb82910fa2028440f819905020b3c40e853d0c7500062be8001004202fc17b862501e61fbc0f4861f0af22062010c5c70a39000605a805b00b20a44111805b00b202d4148834f002a057404e857d017e1894259839701e6008c30f85ed00420cec19881930d06064434280bf064601640368309019e309c0d9800118451a1605f82d10fa111de23b80be869f1c0c1a7447788ee1a12381c1c1017d0d3e30e80b5052215f405f8625069e20a42e3c2d1017d15f623b80bf0d0a03f445b8c410eb21ae438d88068a3b11dc28e447988f21472291c46d0a3b02fc02c81c1027911d61098dfa85fb148c16742938af23cb209dc2ff180e3c5205fc7c9017e212414385350526229c16788ae817f04ec05f82d3116d0b3e2e9871085271f6c05f85e3052614f43814293827602fc16782d310920a4c44c87b50a6a0a1c43785d510d90a4e42487c9050e1f2409d80bf05a60a4c0f488008527016c02c80b505261f24066851f10921f2416781e908ea1fe2167c7c910920a1c02d80bf0bc6017417e82cf0b8e14742be87db181214f428f813b05a61dec40087ff0ff215ac399477b817e0bf43ed8c090a7a07a444e47338baa1a5a05fc0bf0fb51c462b1857f0d2d14863048c0c87832f9c71140bf817e0ac602e805908e20f0205fc0bf0276150416b40bf817e106400641c3852e248a05fc13b016a016c02c8293017e147c06687b50a420b5c38887b8817f04ec43b80bf00b211c409b82d70e2203f441481c30b9e21245f48733050e0ac43d687a30f62126c14b86090d551cce2d087450d721c6c3c087f70ff6126c3048652838702d4149805b0f221dec3ff885f0f6a1ccc14b8be90936322c35540bf90ee04ec09180bf016a007c0e14be98ad615b442f487780b211c40868137037a0032388c53f0e211dee42482870f690c7e17d809b0af6098a158c2870ef50296052806482770ac43ed80bf016a0164238813b027a04340e142b190ee01643ed8477027a06f418f81210562017470b8e19088a386a158c05b058a0ac4414431f817e016c18f870508750ac661e805d00b62fa415884491cfd30f661e8e1508923b4261ec05d00b62fa470f4c378ac6310a61ac21d1a91263e5f38e20902317542eb8810909b174c2eb898e8277016409d465d8a8211bc32e85fa8bb71784426459d8bb60b6c2cf45818b0216724bec5bb0d692236025806a8eff22344be44098efe2a7a1c2cdbd02ca396208ec449070a04721b2c40906c930ce17981568feb17543fa4c2f88721102614ceb908923ad259dcb3b050e26ea5fdc449088e3b125f3cbe708a2111c77d4be79dfa1124780443f8b8a10fa5ddc83b087d2d3e0c48116870b0fec1c24b1d801e0dd22ccc5d30b31220e24b88829633182c59141918322063c0c481951c6d064658c8187032237d258ccc351bd92c2e22388a295ff02dc0618428915b22b448a4a57893e2d9a527c18d032e37e20f3c859130a07940f3471f88921c7a504c037019e018a4fdc0e5085127a622284471c3d260e5dd8a470ad22f424bac43b0b8a2bd2195c14106551b7e2e7856b0dbd248e2eb83a28f2717343c945298ba614a41e348d79d5a084473f44b789b22ec2195c4b7065522ee2b18aaa915b)) (q (ReplayFast.packedGroup 6 0x175c29982b9075603ba15cc5330c0e0ae423b875310f6113a15cc46111150a7614e846108be2dea14ecb5708ba2d6a0f9c0550a6606d622c85d7078e1d6435c8b8d0e35021e2f2854880ab004c299808700aa11b41d589750bae03be1e380ef0eb10416475849311dd03be2e688f7189e2a2a02ac0870026015429980ef153e158c303886916c622fa077c8930ac6175c299860710ba1cf2043c5d70a660f1c3ac86b90e3603f45fa8013010e1fbc2eb8533078e1d6435c871b01fa091443f40878bae015429983c70eb21ae438d80fd0026091427185e502ba021c3f7810501de183401281318af2189c796410580aa175c29983c70eb21ae438d80fd048a138c0ae80870fde183c3af86410d8e181c082802502621f4c3e141319e2e27fa082c5d70a660f1c3ac86b90e3603f412284e302ba021c3f785e50af22bf431386e481df2be424b8b04810f175c1e387590d721c6c02182970eae1b0c363878505fe0b840438929057603bc0e481f3036a040a009c5d70a660f1c3ad86070b9a04143db8013026217bc479826d092a2a62098c5d70a660f1c3ac86b90c0e1c6c07e87510e4e171c22f893b092a2e62009c53300aa04143db84590bae0f1c3ab86070b9a159400985eb052a0a7421d8443086e04c408a87bd057212544ef81e512f50ae62eb83c70ebe190478b88d28263239c4148a62820b04c408283ab0bae08fe4248c488263041423685d700aa14cc1e387590d721d5c30385e50b9a159426985eb0c660a5421d8443086e043443681150f7a0b5c14785551d5a125414189de822b04341798c0109460cea082c5d700aa14cc1e3876306d2181c11f89f50f7a11e4082811513c622ac20841158bae0f1c3b183690eb21ae438d87d112921fe451e410588f2015411f89f50a66175c1e387570d861d7c32083050eb21b1c01281310ea6171c2c0882500061f8c4f18a03052e1f7415c8b1b022a041223cc23f0a661ccc29980250d5108fe299823f08f22a74548842b153111e602a8533047e181c23c85630bae208c183c7d10fb2252208ac307022a0aea23cc5d7078e1d6435c876306d2181c23e856310fa208a11fc5d7078e1d6435c860711c611e411f89630f2d08fe2eb85650c0e0f1c3ac86b911c611e4269863f0e5a220c3a9823f0b8e248c29788bd0fe22a12399c6070aca1ccc3de46a98c0e159435487bc90db181c3de85d7078e1d5c2e685eb10da0a74473849514c518ce38d88850c6521de43b891f173d21de22f8b708d53175c1e387590b9a134c43689ab085a1aa4532849114c508fe436885c80ab015443b823f0a66241423685d7078e1d6448b89751266117c537891b116e2cb2499c5d7078e1d6c3ac85cd0ac624cc4a08c4f092a2cba4a0c9190a422472499c5630c0e25da482c72701fa181c2eb83c70eb21ae42b1873d0e362414474491794da245c45b89751649241e17984a280ab21dc11f80548bd7181c26985eb04d10156299846d171a175c1e387590d72181c2e680550e3615944748285120b125453845698c0e15a2462c563050921de11f8533120a175c3c3c6070ea3158c39e44a3854608dc7af825f0f1908fe1d5823e86af128c333423f847e1d4c562423f847e043412286070bae158c4a5858c847f14cc2eb85e70eb218fc3968753047e2ca45a2878709a614bc5988883120d08fe299823f0bae181c2b1858d09222cfa11fc6070bae1594436858d092229c211ec607103903b65c6879280ab1c6c53a40138bae0f1c3ac86b90e36010c3ab86c3052e015431f86070b9a159426985b50d32077c07687bd0ea2278445b849506ae08f4009823f056a117c1b8444f8ac61ef2076c043078e1d6431f86070b9a134c2da869903be1d440768357089e19ea3d9c1930b92231411b81f50f6630ca09dc533027624a40f08876827725b409d8998907f26344b081ef12e51f6e1ca875b0c0e173441f88cd0fb607a44c58869118124c607e82449253175c437821115a107de01781f6924b0a04505410b8222042c184492394fe14bc54348698932233240fc86902fe07944ec47b58b9a1ed414287db103e07bc41f4915947e2fbc51347c3804a1f0c520490794e607bc50649038afe20aa47ec39d1ad120fe472883f14b904c65168131160d15a62b489be918b064c11b86ec917b2a442978a828ff3059c20844e58ff224c223cc4e508f10d860a48361087522de2e88c4e915f174460e48a18baa2282215c45d085516662b18598914f174460d46058c0e18121c9c5cf07250cb60288f8c842712641964069807201a2033c21300cd0cd607c833490ab174442a40038bb2000a44ec5cd03de134c4f789eb0baa306a44cc56b0ac62b92441c0bf1432305243bc2ff140921b61ca87590d72181c269847890bf12545424851959e126c484484992ae12545dc4841922a1254588483b967a124424a8950905312543de48258bae179c3af86411e2d207e46a849913e120763fa873c9033125424d8b8290232bcc3d6849b170d203e08686e0900f182c3038ab690032e3c3ffc49b12ad1fee30c861b04b51fe624889328fef1c0454d47ef8bae31223edcae10932240a3ecc495175d1f46248849912811f262e28a8906111f0e0988b148f8323f42b389068f631ec424c849b15951ee644189b1093223123dac7b513e615944fb47b58ad2) (ReplayFast.packedGroup 6 0x1bd42018c2d09610c0e181845f0a451996493845f127118f63ad87590b9a14846278b6908be2e6a256cb1f095a0a12319cc370f5518b62e68b1f050918a635690948c1f01ec03b80b318b1036603d80d88ab315646a282111ab5171e2e38bb28bdf15bc2b5896884eb0a1c13a45c78922125c4d745838ade15b451445818ac61db2230c45f08c221aa2bacf5f0f1a15560ab81a11ebd128e2ba8555094515d677a8d6d07423bda2aac3a7073235ba297cb1516920bfc571439b87362f1a06cc0d904b513ee31085fe895b125424c8b80894735cc1ce8efa89431f34778447da13e2ee223cc57f179d0e6e5de849f17510d065e58bc1093e2eb218fc0e508061092027c39b009e0d0418f4477880210a2227cc2d0f1910fe21f84f909f63b8a21fce7b09ee3a1221cc731186a39c203ec857109e20bc3eb878b00fa214a1b3cb6b14ae2db21abc0cf03650c7e027875c8613100c26640ad815a0a4208fc11f0f910c0e5bc8495125d0a7614e82e3892e220214ec60f053a1394434849517010416082849b10bd0b86170849b0926236a170c8d9092a288a15ec2bd0936124c48742bd95f61254486423d8baa24dc24a8493125d03be0778b2f092a2462114c8f7092a2a6a10fc8cb092a26f20c8c21d065904c62ea845d0bd100562b68acc8027004c5768131002600541d5846d12ea214429987f50f0d04c6098801315d104c600981310fea14cc0098191002a11b41d585cd078e1d5c221843b0bd6172421b811510820a645304191802614cc00a846d0c0e226439e85d501da296200ac21f002a06440098893063e126424888fe8213047c1228af50212043c184421f802a004c15e823d002a004c3038533072a1d643ab875b0f6a009410f815d04520b8210fc491043d08a636386b906ce297c4f98ab310260b8c0f6822901d6123c081830306ad0d9e44e8a5a85c32afc44e8a54847b00540c880130a6608f415ec2bd05c20c7e480849515b10b86248849911fe0af63a98ac2847b183c3ed823d072a1d8c1b4810d087108f61ca87590c7e183c55e8abf0932134c44188fa802b004c0c8823d0c0e14cc00a8ac306ce2abc3a842b9821a305458687f2847b004c3038533057208f4570856502ea1cf211ec45d047a159456a42b98026181c299889911990646009813b03210056299860700290646299801303220ae4565845d158d0ae630385671039064629980130322181c46683950ace1f043b08abb15960cdc3f041918c0e1d4c5618014827712b45c24131913620fa009c1910026175c2998aab052e0e8c07e8245002614cc09885d7078e1d6c09d85cd0756206415e4131826204ec0c8824d88da25d2098c1310ffa14cc57587bc8277093400981311556175c29983c70eb21d8c1b487570d861b1c09d8a1303c22692126c01302622aac2eb8533052e0e8c07e8191004a09341228810849b004c09881911556175c29983c70eb60a5c1d180fd004a0ae43b0833705c20c7c2ba824d048a14cc56e878912690c7e2b08a3f11c206ac122831f0f46118448a42e18bae004c29983c7155604c40c88297074603f43b08337004a1d6c15c87bd05c2078430489c085c328fc4708245144e1c9c17042b98b9a284c1228b33180614845a041918bae14cc0098aab052e0e8c07e8bf5002604c415c8aab087e0a5c29985d7074603f41e3876306d200942278953148a06445e1444f8bae14cc1e38761066e07bc51f88e1093206ac39389db097d10fe2eb8533078e1d6436387570d861d8c1b4813a8573004c15c8b4a87270f1c3ac875b0e5a0e4a15cc0130262284c0f78aaa82630ae40098aab02620a5c2eb853312620e8a098c01302620ae422785d70a662aac14b83a301fa1c9c23b8bf515560a5c2eb8533078e1d8419b87590d8e0e8c23c85c70fbe18b421f8b1288f3175c29983c70ec20cdc5558a0108f215ac5e188770fc111e629987bd016a1f7c299880301760a5c2eb83a301fa2c341e387570d8615ec3a487030f6511de4a981e9119d113e5558b4b03d2269215cc2b90bae14cc1e387590d72004c555871b082303f45fa42bd926a18a44a142b9857214cc0098aab0bae0f1c3ac86b90e3603f415e8579063e1d8419b8131082224d45c3829d087f12643f04411857214cc0098aab0bae0f1c3ac86b90e3603f415e8579063e04c43b0833712ba2f24170c1ab05c10c7e238843f09e10b864ed8bee857b04c400982b90dfe175c29983c70ec20cdc15e8935170e2df40d5845d0c7a2e0a15ec2bd09361eb215ec5d70a660f1c3ad85cd0a42250c2eb8533078e1ef43ad85cd0a421d8419b8b9b15e211743f042b98262004c2eb8921166615b4299849b0cca1cf2098c0130bae14cc15c83c70eb21d8c35c8369026211f4555413187560ae400982bd0af2175c29983c70ec60da43ac86c70eb60bec4188b950ada17942e68521161e04c215ec013172a004c2eb8533078e1d6c2e687950a422efa15dc56d10562fbc35d85a1057a09ac0c68fb68573004c59c82b907562d1a15cc013108a210c0ae85d70a6611742f3875f0ec2190419b82b9166604341228013169615ac29985d70d2609e418f42b997de1aec2b6882b031a1684250826b1f6d09c63698d4083e7134c44140ef8936124c48e4055879616d433e858304e21a92009c01300aa11644ba81f300aa)))) (q (q (q (ReplayFast.packedGroup 6 0xeac0cc41b78eb2229c3ab4199833206dc08541bf97c21cf20dbc56b03d226dc3c088d1093606d63c9830b1199066600689cf075600345c7879516ca20043d4870c826304c44dd419783d226da0bec131174d042e0068aa7130a2a2c298810b02fa2a7c24b815d100a2024191877d152a0f1c22e81858ebe1d843208337057505f6085800d154e26145458625037e2aac3be85310d321c241b6875915021c5454a8c0b093a1fda09ac1311529042e54588f7093600345538571130a14c4077c76501db1df439e40298cbe19aa00ac127088500464b889cf03de2612006c00d096e003423f85330ffa0044085801508b227f4181823d01da0f1a00ac73d0baa26ec51a81e1152900463fe8533072a1d6c0088c05119a04d423683ab08860af40148104802314cc00a8011001a13643fe860d053e101c21b8aeb119a13c430e80ef004a0a72077c46d08860434087844f01de0b8411e818505062a3a014c0fd0c7100360148753001904d62e688cd10ba0a4c0f085c680531794008800d026a189c014857905f615241784029826a0044299800d12220f1c3ac8029180a17343fe813b92b20a12014c029004904d61d5800c805300a435d410b8c0e2eda076c5cd0eb618f42908664801b14cc2e6800d01da24441e38759026a2bac39e82e3021504d600885610ffa05f409d40ed801a00442998911078e1d7c320819701da18442e28aeb17621cf409a82e081db00340cb853312220664076860706061cf20ccc911078e1d7c18287590b9a2edc3038c4f0e7a148c49f800312b5065e2b0813b101a184209dc56d0ac603b65be845f16bd003629983950eb203b4006813b032e21fc3164197802215843fe817d89e2183c2e284dd09b60cfa09dc0ed0a660e543af8641122215b409d86070c66233209dc81115d61632076c0110a660e543af8641001a18442e2891115d62ec43fe85e901da04d678b80ee801b14cc1ca875f060a00345ca8b7f1722000c5b0400d802a14cc1ca87590ebe190415485cd0ada00346278c4312b500362b68911072a1d5c383875f0c820bac3ac86b915562eac4ae8bd716ea04d41bd89e10b560eb422b83130b42065c00641358cb62572085c4ad09c903b61708a3903b503662b1856d16f901f621788ae802300443a9807c81ab05f422040bb8b8a042c220407d802211fc00a80d5062a01f429982d101b215e448880bb0f3d036627885b90b8a16fc16540bb980a173443f80ba81ab004423f807d002a14cc16884710bda035413c80d901da21fc11740ed8af207045d840d98cd61ab416240d5868e206a05dc7fd050901f600886110b8a2ec403e90910d9a085203ec0110c221714278861d02760052008c5e5036a0d8c06c8459002a004403e80bb036e04340dd83350dc101f606c8459002a0b4408681bb0b66035409f40118bca06d4008405d881603b45b64011802a036422c80110bca01747cb813509b20a8403e8684826b179422c85490bd901f6230807c80bb06dc168860d053e20cc02e8155080d0046168801081b317940da80d9002a0be4168810d037604d40c140d9833213645d8801503321b743fe8533180a12f416380d8833317940da801501b20b1c29987fd10fe09243358833033218d4015831702a50b1e18f86f4845f173460287fd0ca5070625c82c681b3070417c85e501b21d2c30c822e8383070426c8bb1002a070429986dd180a0d2c3fe84bd90fe23321a5c0150bca1d2c30e813a85430a8441341c18bca070430c874a8383070417c80d9045d07062f281b501b200442f287fd01b20054299805d10fe0922008c1c108da1bd4201801085e313b42df861e8493301448885e880bb0bc418a8741068e16e402e41db8cfe17a20dac5790e9504ee16884bc81db117c5d140d985a2005606c80ed036a0eac2f980150a66173409d82850e7a1d64557824903b502ee2bc860d017503b60da80d9002a14cc1a58025100e04ec466845901da29743a988a483b72b0c1ca40bb81763cb20dac1b50696175c29985cd078e1d642e381db0f020a12149c6a5092e124451141b58a6614f40da834b01b214f429986a90ad20a4c05dc0bb0d772ec408588728d53175c2f3875b03c217343fe80250ef61a943548a2309221c32354c4970e191a9651b8521144915a62df8bb08a7b14cc2eb834b15161c4435440158ac6005206cc6a5002603641a586a50a7a11fc2f987b10ad21ff4557870c8a7b175c2b4853d08b20d2c29983c70eb21ae435d86c30bae07843fe82e114721cf235dc5d70a6621ec354caab0eca1d422b4c53d08b21a9423f834b0a6621341e387590ebe19042b486a90d7214cc35d86c39762171446f453d8d4a004c29e80d985ee15e45d885c509b6137406c46a9930e230445b899081b31c8406c833e8ad325e45558903130114f6299834b0ad21aec3fe86a903c20b8451c88cc88ff14f423f45698b9a0e543ac86e50d8615a40f089f711aa22dc4f6456993ae23942b48aaa8dcb25844c588c10ad2264219fc471067d1b0e2e686c303c228fc46e88b714491b0e4788a87189e2aaa35dc5d70ffa1ee43c0873c8d5320d443d876511991a961a584208cfb359c10e8eac80231894266903b00210d2e00986250a661bd423681c1080619f430885ed0b8a14f45d884f1155e1ff430e869304f240ec1a5467d8026) (ReplayFast.packedGroup 6 0x3de0258508815b00d408687550875023601d8596807339e401a8e7f021a01042598399087603dc6fe844918621c2c1c4827f11460cac74040359cf2064402081291a8200e46d380350192052c25984cb0982100472b8e81031a046473e81611c7602341ab8323021a1e340d08e77064a3eb4736408d819200d40b08e3b00f20f940c68051007e324c348868f0d1a3f9c80786a321c6122c046827b1d0603140568e6c82c305841734119829604640964191848200fc020810d0252350401c8da7006a052c25984cb0982132420083af1cae3a0434a818d0672184c0b080f51c7500e601f8041021a04a46a08c93152e1c3c2bd8039099613041f584551cae3a0473e825504a6033c0c683f500ea39b473382650321052e73c80410996395c2608e81025235040678e7b073a00ec032826b0c890466234804080a71ba406484fc800f100c01d8e7b0016014c01f80cf0312309487181450c8a10fc0038379034a39dc06283010346052c71d400f9f760e241bf800f023103b64468d40808300fc0768e790082121c2118e81044604a4229836684473a0473d8e7f073211145b340419cf2088c73e835501da00fc1cb84711cfe04343878da700820f941b886e3056a3eec32786e91a820ecc73d871f1bf9088e076803f07fe109a092c341017a0522076c3e301da04941118e5681db04341f18e7f154639e421d82cf072e0c7c1d98d41007639fc6fe8705027a3cdc0b88e811c76111c45186710cf20ab415b80ed06ed0c7e73f8aa31cf20b3c1cb843b021a0f8c73d83531bfa1c1422484a71d0209fc371870b06de03b60768466859f122473d839916ce11246fe4223807e04a46a08e79019e088c167847708a50b3e06782230076019432382ad0e520dc473d83510911088e01d8397075e01943918e7a8187161c742403f818e036c06f8da71a8200d401f806508a6088c74280e51cda037c6a080db1b4e00fc24586a1006a031c0328397018500fe0728e6d01b6369c323900f059e0c7c01f432b8a0238ea18fc3e3062f02e462342cf8c8e403c06d8da701ca39b473e8e7907ca00fa135c27f1bf9088e1678e7f062e038c72b818d01b6369c06f83fd018e0394736826b04450b3e73c80e51cda09ac06f8d4100a2036c6d3803500de038c72b80c7074e165c32282cf1d020ff40c68378859f037c06d8da701c6395c73c8d41006a0e9c2cb864501ca39b413580df1a82014406d8da700de038c72b80c7059e0de40c48dfc859f02dc05983fb07ee39ec73e83d9059e3d72111c06f1a8200d4111832c862f3a042608f5c85ff173c33041818302089c3dd40f385fe03ca18ac5f91d850c4e2f08be48617103c28a43038bbe17ea17cc5630c090bc62df8c1285d715b422540f385d603f483286b70d721b1436b80f3091d0bae04d82fb0cd206040d4832a85d3158c2b68b5e843b087421c42938526263a173c35507ca1a244b5808a85c70b8c4b741118222064a170c94f05c10b8e1708c39129e279a170c9cd1872291a114c22913460a04507415b854a056a150c2a11d8505fe02b807507e63fda06ac0d502fe29d40f08a0e85b73ae474482171ae50b2e1988440829311f45d3404f8292013a163c7a70d550af60f28992800b0c6c00240c38a161a6a056c0c3016e421c1dc80ac85772bd4006427f87123eec22883f904fe07aa150cbfb1c1e1114706421d85420874108855908923492150c559089211d4693429d98523822149c9e90781092612489650506267a124c287124908f62f084fa845f163c2538341094108a6143828312d108860f88610843f08dc0be42158af221820f8c5c51761076e084800c8383175454841998a4a06620dfc2471d3906de2b786c1166d06660cc8c36836b04b41f7419985b6000a06ac4e3103d02f6009809781da042c62580ed037603b451880ed05f21794271809703321d4c4d580d50b7617042e285c9018641341a18782812f042c07680bd05f2066404b800108823e5c0e686ec833304340764197877210ea082c4710d061f52076c0130a5603b408281990aca181c41d81b481db015408285650c0e18940db8803032e159430381b5108203b42eb8937092a24220cbc767032d06de42c8199820a1d9c2b28607032f08a439e410580aa04142bd895d032e08845e4856b093206620cbcadb1642065c5e483c7093207020cbd0730d91041655581ef03d225b207fc21f0932232202ac00d01de01545c740ef80aa00343ff800d00aa14cc2b68ba70baa2d9439e405b8b0a141a02ac055032e2a2a02ac0550926126c4a3405580b614cc07785330ae20b642e681ef030a076c0f8836b15d61cf43b485d505ce24fc43a8bab173a03fc02a40ef8ae203ba076c3c709a606da02dc0ed0a6606fc24d82bd00b625742c4869881db14cc2b88a6b020a03b202dc36d10fe0a64291823d00b6007a0dfc57103d214cc60281be81db182c07641db8b9a0e4c2d285a305d1070636f875883331fd4575873c830b1e4c2d185ad074505f627082a082d725f432e414d892a05aa034c3a900d104c60c3814c821714cc085800d033204c40be819702ba0c8c0f487cb0f8e27240c2845d1375061624b8185072905f65c78b65178a21f40be41318332042c00681c110fe26dc3c089c90f2a04c20e0c00d03d221fc5c78b65178a05f63ca817c8333)) (q (ReplayFast.packedGroup 6 0x6a4154805f019e018c09b8e110c8a03f40c48389105a045c2ea829b074500e6008822905c6035419786d90eb60f1c2ea86db0c823c5c5164035806a0cbc36c875b078e174c5218b8b154100d615480350072272c2f7803c807300e452181e1154100e67588d5f024e377c70880090ce23e2c0748cc70ba600dc2ae8db90e4e1b4a01bc56f0a9e059c39e403583523ac422c805f00a2033c09b8e1101fa062401a81f505821ab475e8ea100e609bc01b803913c62a842b7803d8ba61a4a01cc1c903c2290c2e9852905fa0e8c3af84e70b620c1402d4037939617bc1ef85d30b0a1a5a01ac05f019a39cc4e583e90ba621ba016c22905c600444fa871280230b8c29a8010801f269c53b81e91699002e005807700f61b3431d87e8800f39e400380391a82003c01b8e7d06aa0ec40348e82800f001c72b8035005a052a01ac03d1cf200e46a080071cae00fc1d383cf1cfd00b6007803d1eb2007401a8ddd007235040038e57007e324c0168bf10dd203446d38e6d00a60cf2016c0371cfa010c007803d1eb200b473c8355000e395c32283730d1238ec0cd8153037a0d9a021c00f007e029a01ec401001d00e60988007025e395a007ce7b000e395c6fe8039001e11240978e7e801f00e46fe8e7b001e3a040038e57006a37740978e7f01e239e2007ce7b006e39f41ac83f31bfa003c02283870a2239ec01b8e7d06b20fcc6fe800f008a0e1c01e867119560f3426a87470cee018401a8ddd01d2015c03a8c8f19223a14357858b09fe153402182390396023c0838e3a811f015c01b8e7d00ea00d46ee80e906b2010c11c81c5000e395c0cf808f1cee065404e8121006a37740218f8b201e001c72b815d02e604046d381dd01210276191830f05b206ec7d7408f85ca06e201ec0371cfa39ec6fe800f06b20fcc01a8ddd01d2015c03a811b03d6228c62282a91d0238ec73b8043007a0f3437d823b0392157c733403d807e01e413080370079011601a8ddd01d200dc73e835907e600fc37586ef19563d541e6811b03d6228c62282a91d0238ec73b807904c200f62af86ae807300d46ee8d411bfa03a401b8e7d1cf60fcc0038e571cf2114c0b880391d0211240cf8e7f09863cd2007c0351bba37f407480371cfa39ec1f980071cae00fc1f18e7907ca369c007845302e23a0420181608073011425a86ef0de63d5432780a517f1003e01a8ddd01d200dc73e83f3000e395c024855301ae04bc0ae8e3b1cfe063c1cc84490cf6003c3334007800e063401b8e7d006a377473c80450072031401e839707760ebc6a08e7b019e01947f3817e80a70fb434a8648807b00d46ee8e79008a001c01b8e7d00a638ec075815f090a00f40814053818a39e4003818d006e39f401a8ddd1926014c259809d1b4e023c06780d31a8239b402480fb08aa0954061408f811e37f204ec3e5041d023e0628053099212cc01c80351bba39e402280371cfa001c1fa818d00ea00fc07483f1011e19d40ae8da708a239ec244802d003a053c04f88030139014e01c80371cfa00d46ee800707ea063403a803f0852100473d805700a63fdc7c280f6818705dc81f40a78802340201ec383063900e6003803f007a029c6a080c3007230ec73d40398072001a061c3b3077639ec2228e7e814f029c01a8ddd1cf2011400380c901860e5c032864501da09ac73d40ed806a37741d78e7f0f3237f2061c0351cf2001c0618e7b08f61222061c0a7006e39f41fa814509ea1654061403d9bfa39e401a8ddd000e303c0648d41007a369c36980351bba03a401b8e7d07ea0e5c1d981711cf503267aa864b1f0a1a4405380351bba39e40228007031a00fc02f80651412114c1cb8401085212cc0d9832304fa421c73640c5806a06a409c408f87ca099a003c131000e3a02029c0cb019e09c46d34007807e100c00384c10851001e1cb80371cfa014c73d83f300ea00d46ee803f1cf2100c1dd83b91a823a0c00580c5034638ec6fe815f000d014e01f840d098218aa01bc131087a03246d3808f1cae00d46ee81651cf20114098803707c603b46a0845300a503261f5808f1cae00dc098408f826200fc0478da707fe0fac08c408f826204bc0478397025a114a047c035026237740478e3b02c604bc6a08e79008a014c1f180c882e307ac22886790de612d20b0c4c7084d052e1038e80826300d422140f18f323d5c28c40c9806a377471d81631a82032401f8e7901e239fc1ff81198996109a01ec0351bba03a40b2803d211e303a076c3e307860fac0768e791b4e195432b8f85055e04c471d835f023104c601a8ddd08b203ac144813107ce228c6fe41198232068c15541199cf600d46ee8e8101ef063401c8bf91bf900de1ff803f006e35041dd8424806f0ffc01a8ddd007e033c01b864b055e03dc0ae816503fa369a07bc3ff007e109c25984c1036206347404037819e00d46ee803707fe00fc0328397084903b601a8ddd07c60fac1cf8da6815b061c038805707f617f2020c0e903d500e62288dfc806b37f473c80351cfe00fc01c8397074e03b201cc0391cf600d46498041015a350421d85bb0b92082a056c03500be04f2020c041015a131c74040ad815a38ec01a8e7f008212cc2238557161502b60b880ad1d0200d473f8447007239ec73c8041096600fc72b80f71a82023432582b308c9) (ReplayFast.packedGroup 6 0x3b1a020ca9b00822bdc51d404197be2ee40208b6b03e21f52020c9c300b601040ed8bc0808311cc03889c30082188402b805a8083270c02e8b4300e214dc143804b072e2ed416e894700f602246618ecd0a7617d42108bb902b20102044c05d210d01ee8438eac80bf017c6ae4071973a2ef40cc8bbe80d70034569811f0575012e0258bc108be2e72025c9c30096016e5dc81e91535012e4e1845900ba2d0c0258adf173a116c5da862100ae2ef40088bbe809730445da845b1739010654d81ef147500ce2b781ab00e1006612384a8802f037c3698dbd00d6012c76d8de3002e3bbc61d8ee10082195434880191dd604bc5278e59070a032c0448381035e4344758401981e2387200bc6d300d600640258033002e1c64775812f0cda13045ff817b108e068c51740339bc636f40ae838502c6067c0a98e48802f01ac00e8403002e3d64770401780d6006400b85011c91005e03786d31b7a01ac00d80171db6012c6f1807b1cb2032c1a98403006603ac02d8eeb0cda38741f1855b01160aa432882350402001a02dc45907321e6c133805b125501ee097868480833e140208e1c80eb067409e40738bc21d0a01ec0fd007901c64df8ba080df03343ac80d5116201c4299806f0e761d6c062406f8c0e01c404b85cd00ea01bc0398563113e0f6c2d285b10f9602443ac8763071a1ae41b4807b0fd620241538739050a059c034879c81a7181c462409780e2025c04880710baa21e204bc84b01a601c404b875901ae227c31f807300ea158c1ed84cf057601c206bc071012e1d6435c8821112e2aac042871a81a71d6406980d58c7e16d455581e90f7d034e3ac889f11621b1c03880730b3222a440487cb0e9a078441e87eb01a3183414f81f1080d033603880c78a660316016839480e3031444880c70f3a222424a807100ea01bc43c842f077e1c741a2841102d90316063879d018a01c403a806f1112212c0d5814d085e21e2064c5cf0ee5031e06283ab01920094064806f00e6212c3f5883d018e2022064c2b911222194038807500de222443c84c50b8608c2063c74d0d96038403d40c5818222e2061c46f00b90306239805c817f15cc29981ef153e02fc2488a9a817f2a6c3048134813f027c54f40058c1a0012018c031054a2ae2054c6ab0532266c0f08a06814f22845d640a5894a103412e853f1e99023e5298a6680bb0b54311872e805b1164016808f00ba158c3d7405d80ba116429980a4805b01740538aeb0059029e22f80a708b202a427480af92ea0ba2054c4190dfe08843fe40a780ba1164299871901fa029c5558185015211742ea83a3052a0a640478b1517862a8c08a8573147d02a602e80fd0a66061422c856b174a25d406c40a78e3203f402e85330c0e029c2b2873d030a1df2053c0a70c0e1c6407e805d0a66158c39e81850381029e22c808e814b110c07e81851529017605283ab00b90296053805d014a117c0548055083224b2054c495177e125402a845f015210640608a7c815311642ea84430a660f1c3ac843b086e17343ab85eb052a134c08a8a9b03d2229c4cb40a5814e116429980a509a602a424a893715460f1c3ac87570876110c2e48a8d03de229c5158115160502a605388ed03d2231a053c05d00aa093442440a5927a12545cd405d80ba20ea04fd065162901763a9805c813b173c21a40918a660f1a008c5630a4e0042047c9750019023610c84a316cd021607e8245001900e62ec803881070e9c04640538ba6014a00ac133002901ee2b7861680f3125c36a40778aca07ca034c2b90019019e17880a880c70f2c2b3814702d20d24832818b0d7a1adc35f830d1eda1b141888f2107a616dc0b685af086210cc115822d010a020c1ea83fd0df901862938eb080bf35542fc8d5e808b01144fc405b87c603ba02bc53b0605014e2ec8bac80a3079c4e78a4903c22a9a022c2bd15cd010e16181ce807f14cc215403d85f6026c0c080be80730df426b8504806f35ac10b8eb2806b30646b5402d8a660d3a008c57f050e1672004c1e705c60044004854b005a08a406a832f0dae1b6435c875b078e169c2ea872701fa0a9c548402d8012152c2a2802d04520044171828f006a00dc06a803903c625a40f6897e807306a422c81370072031c06580cf035a343c3bf804d0832028201cc39709ea00e401e803f1a4e35846ad850d05be112469f86770cf2071c35886f3015e080a01fc4f50b2e019c3228389007e143476482df1c2500fe6fd82df1cdd00f627a850b0a1e35840338e7480730e5c27a80391a4e062408e83b11ab500e61cb84f50b2e19141c4803d076200e201ec3fb05be051470540398b2e191c156864507123afc7068b1d169d00de0d484590552175c16b83c7027e1d7c06a80fd0c82070c78b89e2806b00241de854a801300b4114801105c60a3c7588cc701aa0b5c1548035007200f47088037024e00246ef40379d6238440f18d5f019a0afc10280cf0552116401b80650c8a0e241198e4500f21a1201bc5e319920e5c1d0862f1d8d00260f181a909ea11643f380e9001204dc338867700be3e2c358803f00860f1c01b875f13c61a7c0ec886f044a09cc10140438baa194c2b78a2c807b0aa46638eb108b225a44bf85ef03da00f46af81271bbe384407480090ce23e2c4dc85d50e7a00fe0b38102807b))) (q (q (ReplayFast.packedGroup 6 0xa041438a108003000c0068000801f013c034400380060006007802d00022e9c2ea823f17a5003e00083ab178a0104248807717a5000e00480868003173400080c70eb600840204001800600040854003801e000454584d30006000458080c70eb21d5c0008be3114d000e0f38001018e003c29587590e5a1a9c009875f060a1d5c020804709a6181c29580010b9a2dfc4318a8b112a2e4421781df04d2000c2bf829b0072022a009c055002602c414f860d0bc600fc01e8b34807f0b2c2e5403d843e015405880c70ec60da41798111032602540c181a90e7226da007c001155607a44d9400183ce003c179860d001215ec05e8001007e026c022400183ce15ec007860d05e602f414f80b1001214cc27185e504c6037404c82370326000421d8129067601a4339812b187e00f2022c57b053e0bcc306803f04a20bb42aa81550aea110201fc3ef07fe205c22a89fa807b150c038400f801e301406c400f807e031c3ac86b9008a07a436381e7001e01043ab849500b200f40638759007e1b1c35c81e7001e24fa02cc041092a134c4674045807e07a40f38045180a01644cc85650195016602084951185011604d82fb0af62b2401782ee80032684000403f818e1d6431f8aab0aca079c26988830b9a159447b80cd008100f62ea807c80331484020400f807a4192004c419001e2d4c007846f00ba1ad421b85c9085a31440b58009021e006439b87ed007e045462683c90c8500fe02280410c1203d401f840902920e6c17f84d110aa07a44ca403f894e010402c81cd007d016618d84a700b22fac769405986363b4c0f48332808b258c18381e901fd00fe18d8ed31c8e001c4568beb028e023a00cc00f18a211bc35a84370b9217142dd8127003217ec226861b007e15d408a8635061500fe007846f0d6a16ec00c85fb0c322684628812300ba129c00480448033003c628812308de0174253816b001217d420d8019134200fc3098045863603d40d382b0807f003c6288a97189900662bd8050801f10643a9801900820024238800f0ac215dc2bd803f128a1f9c304828b0ed20c9c362805900ea07bc03980450bba28ca03aca9f11ea29a46158a9280e71da40f78045149a0a5c2f5405997a22a944aa8b170f22291a01fc0410c1201d2007c72701fa106400c8009001e016401f8ab102ea14cc1d1403f80b2002420c800f017a1d4c393810f00e6190c1e1801908e210ec21680fd0082124401f812507a21c5c7b48812807f003c020805900e600242998085007e27bc0f0898880b3003c3938419153e1d4c4b185cd021e01cc32183c308e210ec2168041081201642b78090801f2ab400782e100e72684082821508e210ec216872701fa10643a98019008218240048073017a1fd40168533060e2ba42f4874f117501ce3f380410c12029c4a28bdb0b022f542698f27155a0a6459140198ea610640208609001200642b0857700e601d605e802d0a660c1c4664073928a002400c85770ac20104304847108761f9c216826d17aa2ab45d68bdb15de134c3184019808218244d08019128a0d0400784710e4e043c082843b120e10b432183c307a20c9c4c187e70515006600487f5017a17344d080410c1200b429985e70eb6003c1838727020a241c4fa826c801f11c44ba400988e210ec2dd8727021e1d4c4ba800f0836104c20b88170cc6176c00482d105923e5c34e857d052200643d087cf03d21f92007c09f017e11c4551857b05de024c03f89a10d0a1d4c393843b0b9204544ba810f01fa104c20c8073001e0b44117407388e2030c2ed80730c36123431482d30b920c4c03a86ec813f02fc2388aa30af60bbc049807f13421a14393843b0b9204543a9897501fa0814209841901ae20dc007c0410c121f9c2c0894501aa09b4145800f1ed20c440b7809e81af0b442be82c4817f11c455187270876172408a80fd0082173429980c70eb21d6c35c8419013e10ac05f88bb0ac6419458440d3836a100412b40879016021c27940c58a4a01a205ac57f17a502be23c8bcc80e711cc039409d813a1ce2037c491008101a654080d7015e01bc3c78068815f2dcc5ba84d5016a02bc27a806f150217444d686f10a4e158c06982f90e8a089c2cf8279050e2cac17b825a813b027436b40b5818a28841418323015e13d405a858f0de226b429381b7051e332a062cb2b018201a2057c041092a124449683ab16d901be4d6806f0af22dc40f48a8080df26b454081e1144101a65bb85cd016a01bc0628b7700d201bc0708b7108da02ba070c0b501b3031c04e875880df2a0403780d78b222dc2037c06f16ee2a044d681e1001a0ae4510406f925a01ae24a804080d301bc5b8806b16ee01a40378b7101b2042428e406b80de2dc406c8b7701c201ac3d280d681c3036420e8a9e810b02140e140d980de2dc45bb85cd016a031c3ac828502120ba203bc5cd01a61d64063406f96ee02d40638759013a03645bb806f018e1d6431f8b6d16ea126403b892c81b32ddc063875909c6173405a84df0275035e3e28a1c81ab23d43688912803312a400c82431b650336304876a81971734062d075018d02fe3048538812f10dc073409193ba00fc4ef406f817e2882031c06f00c5022e037872481133f6450a828712e101ee2c9851280e33b6c47e8ee080b706ec407404b862a) (ReplayFast.packedGroup 6 0x2462fa80008117188400040878be20002042c5e1000102062ef800080ff11bc000407d807223a203cc039063501de01c831880eb00e453c40738a760002038c53f000101be2a0800080d717e400040678c020002032c5ff0001018e01c8b5080bb17dc000405b8072242a02cc2d3000101560b5800080a70194345808a809f00e459d404d807218a2023c43b006711cc0004019800200645a988d0803300e401e8971130a17444d48019139201043048032807b274c2b18781137626142e88019139200f44db8079064e1934020403d807226ec4c285d1003227244d480090572031c22588d08033011c4e7803d136e15c400c8984808f00040b580010c42011402b89d1018a26ec2ec80cb13a607fc26a80d2808b11ac000403d849a273c01c8001130a30444ca86211352079c401899d17ea03cc07e88d10e3601ac1ad80410c12032200cc0010c42176c4ca84110ba21c6c7b4801880432d4c000401d807200045a48ba308e600744e48287004214ec5e383610196000401c847315fe3cd484382a0804313cc010401d953e2f140f489c8802300e453c8001002200f42398a95130a007403f8a9f0c42015c55385cf0ad601ac3b2876e807b000401c816b082a2a7c53c8985007a2a9a008c039000229e454a8045154e05ac0088a9f093206ac06384bf0e560da439c89848023000401c8aa9002229e2022c00100722aa453c804503562a7c008cc1114c226140088aaa808b00e453c80410c12125404e8984807f00042398bf50246002a00ec287003900f62b5852d04e900e60608000805b09dc2104029805200b46b780d71df500b606a80691ae500a677b8d6d01b23bd2012cd5501ae3aa2010c00102d61082005c0010c4230b407b4001804a0174073802901860134000803900b201cc010846d12ea01d42b68001009a00e404f85d1001610b402080ab007900a6076804c804b0134076804d01ce0004012800900ea00e403b8059004207c404f85d108761164175402581ce00940848074804b0004026803900ee01c402c809f018e00842e882ea803b031c16e400b85320b1a000c041003a009400583ab018600f401086250822024402c807d00e607a4031800100ce01d200ec0250016008430680810039002e01680450016009401f85e30052030c304841100420254054403f804202540618609004a104401f40458756009201fc1e1008900960388047007e01040708025013e008402e85d1018e124407a82cd0282051c04a805b00b1011e0128072807f00240208025007e00f404280e1013e00842e8876900ea3db41e589c500e10096023800b0042013c0208099007a174401280c3014e202c000809309a602fc0778f26809f00fc04c803d0042174401280c30ed23db40388075008203843804047808e039c2bc804d81e20082023c04105a2011c02680e1094e015401e83cb164e3b92026c047001612ec21040478016202c073401f9ace3b5c0348edc803b03a4000400b8016039c075801d0012165404d8053003e039c00580eb003a00245938096803f039c00580eb003a15e400f84eb076a2a8a00fc00b01ce03ac00e809b0b1e01ba00ec54909e61082005c00b0e6a039a005c09b0b1e002c02780e7008e021c00e8009003e0134324401d8012014c004801d012e0c5c05040878762013a023c00b009e0ec4023406f8012014e020803d03f603842538f13079601d2023c02d0162039c01e84d5009e00240578053008e0f5c39d863f071e1d14283806f0496167a037c03d001202bc1eb873f069a307c1278dbb042201bc302404789c6091c6e28dc7008e090c1a980dd1b761b8c84883c51f7612c46e6851908e2372a005c04f001202bc07380990b1e026c684800b09de02ec06186e6809f039c2a4858f0136013c37c84ee809f02c4062854900fa3c44065808703c2013a078c02d03c201f2069c4af186d034606984208073039c010803d0ac60264076805900ee15e406185d10cb200e4146830d053e03440f880b10d02089c1098bdd00b900e607680210ba2030c01c8297013209b402080f1099e2ec2022c871008902fe14b803880db2ff403680d9017d03a60f4807c80ab03a402a40f7899a0c2425840f5818e18da012c0ed004903c630480a7072203be217807081db0eac15c8753084103ae07382210162152406280e70af2026c2c78d0b0d91039e00080e700f903a600080e783d20082070c05d093e01c2042c4910926021206ec39706e901961cb8064811f0e5c047408b872e022a034c39d00d103661d0806881af0e9c03440d5873201a2066c3a500d1032e1bd8068818f116c034407f8a6e01a2021c043039901be063806f00fd031e1d580c380d6016205fc0bf1b56090c6da40bf849606fa05eceb71c86121475d40b5889a003a000c00117a9029e00080a681530004054400b8002002a058c00117b102be0008582813f000458c409b80021f3204cc00113c902560008866812700042c04091800222d2047c00108c5022e0008466810f0004549408580022e2203fc001138d01f600089d480ef00045aa407580022e5a039c001164501c60008bac80bb00045e540598002257a02ac0011369013e0008a32808b00044c9403f80022e4a01ec00117b500e60008aee805b0004528402180022ab2009c0b5015d00361438ac08007)) (q (ReplayFast.packedGroup 6 0xbc15182370062097c0108152800b001401680010006003400f8803001500160008003001a200c2104003803a007c002907b000601fc0048005096601e4003800f002e065c04e85a9008210dc07c849f03f6013c05e400f800e0014060849f0081001e0018055000a01e400380bb004e07a4069400780fe12cc7808e5d000e35d40678ef900760094029400780fe00341de8012800700cc0068013006a001425980790876110c2e085c90082000c25380070182031c24f8d891e1201a43178f0c800f18bc0144005801a001c0618045004e003c02b8001000a02ea007c0070186007c022801117ea01b40078771013a01e40e6808c8023001c0618045001a004404985bb0c21004600380c1001a026c061801f008a01b400783bd01a603dc06481cd0439001e00f801100f2001c022806d17ea003c00a4007800e2e8a008c00d013601e400380191746107c03f8443032e0ef41d8800900461a1c1d580f70a361c3c0e680c90b2a00dc0478011071637cc6fa8e1f1c1202b471240378d9e0b6c4634011811e1c2c15983890c96228c69a806d0a3638dc0418e4a800f01e40038011004b002403f80190762044c149401980fe005a008c0110066005e0068013956a024a008c079005a00d421d84430b8217243178014800f011403c801f00da003c221843b00820274012801500aa10641b28595008a01e414e80fd0756004437f860900f2004c00b849510e2001c00c40138da20d24249848100263bfa008c011050e00e2012c0450886003404d8015800600a2007c045001a2a8c052400d80020034004861b0c3200940108443013a1de4131400d8c32007400080370116009400a842101a22a8c007800d0852101428b80b48007049c00140378122000a01ac087000500b60358002804b017400140238246000a00fc3e10005007602c8002802f230c143805a800b07a401e400180060d8c01980170a3e007c0028443024e022400040058006005c00f803300b204b40028087087617243174017803e005a00ac0150005005e0198017156a02ba00bc01d002e0424028401780a2015400b401f80aa014200bc4b30841003e0048033001d004e5c8857f1729000e0198002801b186c30c888701cd001e53081e915d1000e04e80070102025c03880650116000a003c019000e018c00682871d5a004c75583dd0049004e06a8ea8801b00340038aa9003201bc0f48bce801b001c55480190132000c0f48055179d001e0038013039a0214062806700a201bc00140078032001c0fc801700ce02140068060802f005c1de8019000e07e400180c515ae003406583611d55005e2c7801917e6086c00381f9002e007c1d88024803f00640068085018a019430c83b10059005e0038037006a140c37b40138d5a073404287fb00c9000e21080130006082400b88390da6035476c8ea901be111421480e107fe154200bc01306ba000c76a80cd002e123400d8684801f02cc00786848027004c0018c3f007d004e04080650c32034401f80038006020404b806500e2186444780d1003d000e04e80190cfa004c01186ad00323ab400182590ff6012424680948047235c00c40138b1e01d476e80231dda01cc775804b0026186403280850399004e02880190d5a3bb466a804d00ca16ec2de808500863b44619801303d2009a025c06f0196012a026c61b009901d677680731dd601dc04280650c32186c200814300ea01bc026c04d00a101de77680731dd60734200807582860edc5f681fe80e7147c033808500e6163c77684f709f23b7400381f7014501ce06e8ead0b36163c776402d880205e4016406d81161332025c57f175500fe01f8d6501ae3b5201fc0d501b2358a013c8b300e9003e06f800e800301f4076804b0001003e01f8027005e003a01fc0e3016e00fc21080270a8e02e42bb802f0d6600b2025c069009500fe04580f6804f009c0e9809e804f01cc01f857b00ee3e5c03d80ab0142009c015801b065205f40eb850f01b601b4058802880ef01cc050861d004e00ac00d8329017200bc152815703a201da01fc08100e61864032803f08410286054808100e600bc00d8615004e00ac19480b9054a172c7ac80a70172164c47c407380e6081404fc02f0172009c015801b065201de25580a080e702e40178f5901c602e405b802b01ca036c03982630c360bec179815100ee00a402080c1017e03dc25880e90eea031c061407381d601ec03980a70052027c06980bb03ca02c2036c88700d9027e05380270056006c19480b7005e12ac04f888702b60bd40aa40ed81aa035c6ad407d9ab23afc06c8ec08023004403e40eb804e00ac00d8329010202e401780a717ee07542c980a0811b0234014821d01a501ee04080270056006c19480b9005e3d6403d40e9893e007201cc10d002222fa006c0390019039e01c909480bf00e430740038072000a000c05f0001038601c82488097012c00040a5814a000202bc0570001001601c8004811300e4044408d8072023206ec0390cdd034e01c8bea819300e484440c5847a0002061c0390a5d030601c8218817f00e445640bb80720cca058c039064102be7b38000815700e442d40a98072120a053c03912cd02863bb8000813f2054000409d8072421a04dc20d000102667b18000812f3d1c00040958c060002049c5fb0001) (ReplayFast.packedGroup 0 0x47000200342dd80330125000600180050002017c082801b0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29384 : (runProg 6 (evenMask 217) (s29384,get4 s29384 0) p29384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h18 h28 h30 h40 h56 h63 h64 h75 h76 h84 h87 h90 h98 h104 h106 h107 h109 h110 h117 h120 h127
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s29384 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4306 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,(R Z5227 u109 109),Z942,Z942⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6008,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z3121 u122 122),(R Z7220 u75 75),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z261,(R (R Z4633 u109 109) u117 117),Z261,Z261⟩,⟨(R u56 Z1195 56),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2304,Z6328,Z2304,Z2304⟩,⟨Z3446,(R Z7594 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z461 u12 12),Z4959,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1555,(R (R Z5541 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2631,Z6692,Z2631,Z2631⟩,⟨Z3670,Z7791,Z3670,Z3670⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5083 u84 84) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1788,(R Z5725 u109 109),Z1788,Z1788⟩,⟨(R u56 Z2828 56),Z6865,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4355 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z986 18),(R (R Z5257 u63 63) u127 127),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R (R u104 Z2077 104) u120 120),Z6100,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u126 Z3302 126),(R Z7261 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z296,(R (R Z4692 u63 63) u127 127),Z296,Z296⟩,⟨(R u121 Z1276 121),(R Z5403 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2406,Z6444,Z2406,Z2406⟩,⟨Z3517,Z7641,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z583 76),(R Z4987 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u56 Z2667 56),Z6745,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R (R Z5119 u84 84) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,(R (R Z5798 u107 107) u117 117),Z1827,Z1827⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6934,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4434 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R (R Z5297 u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z6192 u75 75),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3335,(R Z7333 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z329 71),(R Z4906 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R (R Z5442 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u104 Z2485 104),Z6512,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3570,(R Z7708 u98 98),Z3570,Z3570⟩⟩,⟨⟨Z599,(R Z5030 u109 109),Z599,Z599⟩,⟨Z1650,(R (R Z5628 u109 109) u117 117),Z1650,Z1650⟩,⟨Z2706,(R Z6808 u28 28),Z2706,Z2706⟩,Z3823⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1868 u98 98),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u121 Z2959 121),(R Z7009 u98 98),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨Z160,Z4548,Z160,Z160⟩,⟨(R Z1127 u82 82),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2259,Z6260,Z2259,Z2259⟩,⟨Z3386,(R Z7464 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z368 71),(R Z4933 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1470 u30 30),Z5488,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2548 121),Z6588,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7752 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z654,(R Z5058 u84 84),Z654,Z654⟩,⟨(R u65 Z1700 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2772,Z6838,Z2772,Z2772⟩,Z3863⟩,⟨⟨(R u18 Z875 18),(R Z5201 u90 90),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5910,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3048 121),(R Z7130 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5234 u63 63) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2018 71),(R Z6036 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7239 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z268,(R (R (R Z4647 u63 63) u109 109) u127 127),Z268,Z268⟩,⟨Z1203,(R (R Z5369 u90 90) u117 117),Z1203,Z1203⟩,⟨Z2316,Z6404,Z2316,Z2316⟩,⟨Z3456,Z7601,Z3456,Z3456⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4965 u63 63) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1564,(R (R Z5555 u107 107) u117 117),Z1564,Z1564⟩,⟨Z2643,Z6709,Z2643,Z2643⟩,⟨Z3722,(R Z7812 u98 98),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5093 u84 84) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1794,Z5736,Z1794,Z1794⟩,⟨Z2837,Z6878,Z2837,Z2837⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4366 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z5266,Z1032,Z1032⟩,⟨(R (R u104 Z2081 104) u120 120),Z6120,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3317,(R (R Z7268 u75 75) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4707 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1341,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1341,Z1341⟩,⟨(R (R Z2449 u107 107) u109 109),Z6460,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3528,(R (R Z7689 u28 28) u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z587 76),Z4995,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2675,(R Z6755 u75 75),Z2675,Z2675⟩,Z3763⟩,⟨⟨Z758,(R (R (R Z5126 u63 63) u84 84) u127 127),Z758,Z758⟩,⟨Z1834,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1834,Z1834⟩,⟨(R u57 Z2942 57),(R Z6972 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4466 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,(R (R Z5302 u63 63) u127 127),Z1086,Z1086⟩,⟨Z2198,(R Z6208 u75 75),Z2198,Z2198⟩,⟨Z3353,(R Z7360 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4913 u84 84) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u75 75),(R Z5456 u109 109),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u104 Z2497 104),Z6528,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3593,Z7717,Z3593,Z3593⟩⟩,⟨⟨Z618,Z5036,Z618,Z618⟩,⟨Z1655,(R (R Z5637 u63 63) u127 127),Z1655,Z1655⟩,⟨(R (R Z2717 u84 84) u120 120),Z6814,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3829⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1877,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1877,Z1877⟩,⟨(R u121 Z2963 121),Z7031,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4594 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5338 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2279 106),Z6280,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3413,Z7576,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z389 1),(R Z4939 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,(R (R Z5498 u63 63) u127 127),Z1496,Z1496⟩,⟨Z2581,(R Z6604 u98 98),Z2581,Z2581⟩,⟨Z3642,(R Z7763 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z675 u30 30),(R Z5067 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1706 u98 98),(R (R Z5683 u109 109) u117 117),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u62 Z2781 62),(R Z6846 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩,⟨⟨(R u18 Z879 18),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u104 Z1953 104),Z5950,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7154,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4334 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u18 Z971 18),Z5242,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u71 Z2023 71),Z6056,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7246 u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z272,(R (R Z4671 u63 63) u127 127),Z272,Z272⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5384 u90 90) u107 107),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2351 62),(R Z6411 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3471,(R Z7608 u98 98),Z3471,Z3471⟩⟩,⟨⟨(R u106 Z484 106),(R Z4975 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1578 u63 63),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2658,Z6722,Z2658,Z2658⟩,⟨Z3732,Z7832,Z3732,Z3732⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5098 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1815 u107 107),(R (R Z5746 u63 63) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6895,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4388 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5281 u107 107) u117 117),Z1046,Z1046⟩,⟨(R u57 Z2100 57),Z6144,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3321,(R Z7287 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5424,Z1358,Z1358⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6480,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3546,(R Z7695 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z591 76),(R Z5004 u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1633,Z5601,Z1633,Z1633⟩,⟨Z2681,Z6766,Z2681,Z2681⟩,Z3784⟩,⟨⟨(R Z780 u12 12),(R Z5141 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1850 104),(R (R Z5819 u109 109) u117 117),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2946 57),Z6980,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4158 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5312 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2207,(R Z6228 u75 75),Z2207,Z2207⟩,⟨Z3372,Z7392,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1426 76),(R (R Z5473 u107 107) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2509 57),(R Z6544 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7737 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z625,(R (R Z5041 u63 63) u127 127),Z625,Z625⟩,⟨Z1659,(R (R Z5646 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2729,Z6820,Z2729,Z2729⟩,Z3835⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5858 u117 117),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7055,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4194⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5344 u90 90) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6292,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3424,Z7584,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z401 1),(R Z4945 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u126 Z1530 126),(R Z5513 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2611 u82 82) u98 98) u122 122),Z6640,(R (R (R Z2611 u82 82) u98 98) u122 122),(R (R (R Z2611 u82 82) u98 98) u122 122)⟩,⟨Z3649,(R Z7767 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z679,(R (R (R Z5072 u63 63) u84 84) u127 127),Z679,Z679⟩,⟨(R Z1734 u42 42),(R (R Z5697 u63 63) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 Z2789 62),Z6850,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩,⟨⟨(R u18 Z884 18),Z5215,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨Z3106,(R (R Z7178 u28 28) u75 75),Z3106,Z3106⟩,(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4346,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,(R Z5249 u107 107),Z977,Z977⟩,⟨(R u104 Z2067 104),Z6076,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3201 126),(R (R Z7253 u28 28) u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z292,Z4686,Z292,Z292⟩,⟨(R u57 Z1242 57),(R (R Z5391 u90 90) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2364 62),Z6424,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3501,(R Z7633 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z515 u12 12),Z4980,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1600 u87 87),(R (R Z5576 u63 63) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2663,(R Z6738 u28 28),Z2663,Z2663⟩,Z3738⟩,⟨⟨(R u7 Z725 7),(R (R Z5111 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R (R Z5790 u107 107) u109 109),Z1820,Z1820⟩,⟨(R u56 Z2882 56),Z6919,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z4116⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4416,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5288 u109 109) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6172 u75 75),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3325,Z7321,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4731 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R (R Z5430 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6496 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3564,Z7701,Z3564,Z3564⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R (R Z5021 u107 107) u109 109),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z1643,(R (R Z5621 u107 107) u117 117),Z1643,Z1643⟩,⟨Z2686,Z6780,Z2686,Z2686⟩,Z3803⟩,⟨⟨(R u76 Z791 76),(R (R Z5159 u84 84) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u104 Z1861 104),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u121 Z2955 121),Z6990,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4506,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u82 82),(R (R Z5318 u90 90) u107 107),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z2242,Z6245,Z2242,Z2242⟩,⟨Z3378,(R Z7451 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z363 71),Z4926,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R Z5481 u109 109),Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z6568 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R (R Z7745 u28 28) u98 98),Z3616,Z3616⟩⟩,⟨⟨(R Z650 u109 109),(R Z5047 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1672 1),(R Z5655 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2738,(R Z6831 u98 98),Z2738,Z2738⟩,Z3859⟩,⟨⟨(R u18 Z866 18),(R Z5195 u90 90),(R u18 Z866 18),(R u18 Z866 18)⟩,⟨(R Z1919 u109 109),(R (R Z5868 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3032 57),Z7073,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1182,Z1182⟩,⟨(R u76 Z2287 76),(R Z6312 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3430,(R (R Z7589 u28 28) u98 98),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z431 65),Z4952,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R Z5533 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2620,Z6660,Z2620,Z2620⟩,⟨Z3663,(R Z7773 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z689,(R (R Z5077 u84 84) u90 90),Z689,Z689⟩,⟨Z1765,(R (R Z5717 u107 107) u109 109),Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z6859 u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3966⟩,⟨⟨Z926,Z5220,Z926,Z926⟩,⟨(R u7 Z1995 7),Z5988,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3117,(R Z7200 u75 75),Z3117,Z3117⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4308 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,Z5229,Z943,Z943⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6020,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3123 u122 122),(R Z7224 u75 75),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z262,(R (R Z4636 u109 109) u117 117),Z262,Z262⟩,⟨(R u56 Z1197 56),(R (R Z5364 u90 90) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2308,Z6336,Z2308,Z2308⟩,⟨Z3447,(R Z7595 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4960,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1556,(R (R Z5551 u107 107) u109 109),Z1556,Z1556⟩,⟨Z2632,Z6700,Z2632,Z2632⟩,⟨Z3675,(R Z7799 u98 98),Z3675,Z3675⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5086 u84 84) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1789,(R (R Z5728 u109 109) u117 117),Z1789,Z1789⟩,⟨(R u56 Z2829 56),Z6866,(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4356 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R Z5260 u109 109),Z989,Z989⟩,⟨(R u104 Z2078 104),(R Z6104 u75 75),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3303 126),(R Z7262 u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z297,(R Z4696 u117 117),Z297,Z297⟩,⟨(R u121 Z1279 121),(R (R Z5404 u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2425 u63 63),Z6448,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3519,(R Z7646 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4990 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,(R (R Z5586 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u56 Z2671 56),(R Z6748 u75 75),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3759⟩,⟨⟨(R u71 Z746 71),(R Z5121 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1828,Z1828⟩,⟨(R u57 Z2938 57),Z6937,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4453 u117 117),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1077 18),Z5298,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R Z6196 u28 28) u75 75),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3341,Z7344,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z331 71),(R Z4907 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,(R Z5445 u107 107),Z1385,Z1385⟩,⟨Z2487,Z6520,Z2487,Z2487⟩,⟨Z3572,Z7714,Z3572,Z3572⟩⟩,⟨⟨Z605,(R (R Z5032 u109 109) u117 117),Z605,Z605⟩,⟨Z1652,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1652,Z1652⟩,⟨(R Z2713 u120 120),Z6809,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3826⟩,⟨⟨Z808,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z808,Z808⟩,⟨Z1871,(R Z5839 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z7012 u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4549 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1128 u82 82),(R (R Z5332 u90 90) u109 109),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R Z2263 u42 42),(R Z6264 u98 98),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3388,Z7470,Z3388,Z3388⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4936 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1472 u30 30),(R (R Z5493 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2560,Z6592,Z2560,Z2560⟩,⟨Z3632,(R Z7753 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z657,(R Z5060 u84 84),Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5674 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6840 u28 28) u98 98),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3864⟩,⟨⟨(R u18 Z876 18),(R Z5202 u90 90),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z1924,Z5918,Z1924,Z1924⟩,⟨(R u121 Z3059 121),(R Z7135 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R Z5238 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z6040,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7240 u75 75) u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z269,(R (R (R Z4648 u63 63) u109 109) u127 127),Z269,Z269⟩,⟨Z1222,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1222,Z1222⟩,⟨Z2318,Z6407,Z2318,Z2318⟩,⟨Z3458,Z7603,Z3458,Z3458⟩⟩,⟨⟨(R u106 Z473 106),Z4966,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1565,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1565,Z1565⟩,⟨Z2645,Z6712,Z2645,Z2645⟩,⟨Z3725,(R Z7813 u98 98),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z713 7),(R Z5095 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1797,(R (R Z5737 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2838,Z6879,Z2838,Z2838⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4368 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R Z5277 u107 107) u109 109),Z1038,Z1038⟩,⟨(R (R u104 Z2082 104) u120 120),Z6124,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3318,(R (R Z7269 u75 75) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4708 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1352,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1352,Z1352⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6464 u98 98),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3531,(R Z7690 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z588 76),Z5000,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5597 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2677 56),(R Z6757 u75 75),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3764⟩,⟨⟨Z774,(R Z5133 u84 84),Z774,Z774⟩,⟨Z1838,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1838,Z1838⟩,⟨(R u57 Z2943 57),Z6975,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4467 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1088 18),(R (R Z5306 u63 63) u127 127),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2200,(R Z6212 u75 75),Z2200,Z2200⟩,⟨Z3355,(R Z7362 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z336 7),(R Z4914 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1391 u75 75),Z5457,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u104 Z2498 104),Z6529,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3594,Z7727,Z3594,Z3594⟩⟩,⟨⟨Z620,Z5037,Z620,Z620⟩,⟨Z1656,(R Z5639 u117 117),Z1656,Z1656⟩,⟨(R (R Z2718 u84 84) u120 120),Z6816,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3830⟩,⟨⟨(R u18 (R u1 Z819 1) 18),(R Z5178 u84 84),(R u18 (R u1 Z819 1) 18),(R u18 (R u1 Z819 1) 18)⟩,⟨Z1879,(R (R Z5852 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R u121 Z2964 121) u122 122),Z7033,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4596 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2280 106),Z6281,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3415,Z7577,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z392 1),(R Z4941 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,(R (R Z5502 u63 63) u127 127),Z1497,Z1497⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z6620 u98 98),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3644,(R Z7764 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z676 u30 30),(R Z5068 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1718,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1718,Z1718⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6847 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3874⟩,⟨⟨(R u18 Z880 18),Z5208,(R u18 Z880 18),(R u18 Z880 18)⟩,⟨(R u104 Z1954 104),Z5956,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7155,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4336 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u18 Z973 18),(R Z5243 u117 117),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u104 Z2057 104),Z6060,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 Z3195 126),(R Z7247 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z289,(R (R Z4672 u63 63) u127 127),Z289,Z289⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5388 u90 90) u107 107),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2356 62),(R Z6412 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3472,Z7614,Z3472,Z3472⟩⟩,⟨⟨Z509,Z4977,Z509,Z509⟩,⟨(R Z1579 u63 63),(R Z5568 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2660,Z6724,Z2660,Z2660⟩,⟨Z3733,Z7841,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z720 7),(R Z5100 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1816 u107 107),(R Z5748 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6901 u75 75),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z4100⟩⟩,⟨⟨⟨Z35,(R Z4392 u109 109),Z35,Z35⟩,⟨Z1047,(R Z5283 u107 107),Z1047,Z1047⟩,⟨(R u57 Z2102 57),Z6148,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3322,Z7294,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1359,Z5425,Z1359,Z1359⟩,⟨Z2454,Z6484,Z2454,Z2454⟩,⟨Z3547,(R Z7696 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z592 76),Z5005,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1637,(R Z5604 u117 117),Z1637,Z1637⟩,⟨(R u56 Z2683 56),Z6768,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3787⟩,⟨⟨(R Z783 u12 12),(R (R Z5144 u84 84) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u104 Z1851 104),(R Z5821 u109 109),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2947 57),(R Z6982 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4484 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,(R Z5313 u90 90),Z1110,Z1110⟩,⟨Z2208,(R Z6232 u75 75),Z2208,Z2208⟩,⟨Z3373,Z7396,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z342 7),(R Z4921 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1430 76),(R Z5474 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2512 57),(R Z6548 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R Z7738 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z646,(R Z5043 u117 117),Z646,Z646⟩,⟨(R u1 Z1663 1),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2731,Z6822,Z2731,Z2731⟩,Z3837⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1894,Z1894⟩,⟨(R u57 Z3020 57),Z7056,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4608 u107 107) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5345 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6300,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3425,Z7586,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z405 1),(R Z4946 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1535 126),(R Z5517 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2612 u82 82) u98 98) u122 122),Z6644,(R (R (R Z2612 u82 82) u98 98) u122 122),(R (R (R Z2612 u82 82) u98 98) u122 122)⟩,⟨Z3651,(R Z7768 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z680,(R (R Z5073 u84 84) u90 90),Z680,Z680⟩,⟨Z1735,(R (R Z5701 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u62 Z2790 62),Z6852,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩,⟨⟨(R u18 Z887 18),Z5216,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u7 Z1990 7),Z5972,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3114,(R Z7179 u75 75),Z3114,Z3114⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4348,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R Z5250 u109 109),Z980,Z980⟩,⟨(R u104 Z2069 104),Z6080,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3203 126),(R (R Z7254 u28 28) u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z293,Z4688,Z293,Z293⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2368 62),Z6428,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3503,Z7634,Z3503,Z3503⟩⟩,⟨⟨(R Z517 u12 12),(R Z4982 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5577 u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2664,(R Z6740 u98 98),Z2664,Z2664⟩,Z3739⟩,⟨⟨(R u71 Z733 71),(R Z5113 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1821,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1821,Z1821⟩,⟨(R u56 Z2885 56),Z6920,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4418 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R Z6176 u75 75),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4732 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z5432,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2477 u64 64),Z6500,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5023 u107 107),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1644,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1644,Z1644⟩,⟨Z2694,Z6782,Z2694,Z2694⟩,Z3805⟩,⟨⟨(R u76 Z796 76),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u104 Z1862 104),(R (R Z5828 u109 109) u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2956 121),Z6991,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4510 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u82 82),(R (R Z5319 u90 90) u109 109),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2247,Z6248,Z2247,Z2247⟩,⟨Z3382,Z7457,Z3382,Z3382⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4929 u109 109),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1459,(R Z5483 u109 109),Z1459,Z1459⟩,⟨(R u121 Z2541 121),(R Z6572 u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,(R (R Z7746 u28 28) u98 98),Z3617,Z3617⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5050 u63 63) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1677 1),Z5656,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2740,Z6832,Z2740,Z2740⟩,Z3860⟩,⟨⟨(R u18 Z868 18),(R Z5197 u90 90),(R u18 Z868 18),(R u18 Z868 18)⟩,⟨(R Z1920 u117 117),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3033 57),Z7076,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1183,(R (R Z5354 u90 90) u107 107),Z1183,Z1183⟩,⟨(R u76 Z2288 76),Z6316,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3441,(R Z7590 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z436 u75 75),Z4953,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u126 Z1546 126),(R Z5534 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2623,Z6664,Z2623,Z2623⟩,⟨Z3665,Z7778,Z3665,Z3665⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1773,(R Z5718 u107 107),Z1773,Z1773⟩,⟨(R u126 Z2818 126),(R Z6860 u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4050 u84 84)⟩,⟨⟨Z938,(R (R Z5221 u63 63) u127 127),Z938,Z938⟩,⟨(R u7 Z1996 7),(R Z5992 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u122 122),(R Z7216 u75 75),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R (R Z4282 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R Z5231 u117 117),Z958,Z958⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6028,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3124,(R Z7227 u75 75),Z3124,Z3124⟩⟩,⟨⟨Z265,(R Z4644 u109 109),Z265,Z265⟩,⟨Z1199,(R (R Z5365 u90 90) u109 109),Z1199,Z1199⟩,⟨Z2310,Z6340,Z2310,Z2310⟩,⟨Z3451,(R Z7596 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z465 u42 42),Z4961,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1558,(R Z5552 u107 107),Z1558,Z1558⟩,⟨Z2634,Z6704,Z2634,Z2634⟩,⟨Z3703,(R Z7801 u98 98),Z3703,Z3703⟩⟩,⟨⟨Z705,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z705,Z705⟩,⟨Z1790,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1790,Z1790⟩,⟨(R u56 Z2831 56),Z6867,(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4362,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z995 u28 28),Z5261,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6108,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u126 Z3306 126),(R Z7264 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4704,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R Z5406 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2427 u63 63),Z6452,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3521,(R Z7650 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z585 76),Z4991,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1614,Z5587,Z1614,Z1614⟩,⟨(R u56 Z2672 56),(R Z6751 u75 75),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3760⟩,⟨⟨(R u71 Z751 71),(R (R Z5123 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1832,(R (R Z5803 u107 107) u117 117),Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z6940,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4455 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨Z2194,(R Z6200 u75 75),Z2194,Z2194⟩,⟨Z3351,Z7351,Z3351,Z3351⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4910 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1388 u75 75),Z5447,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u104 Z2488 104),Z6524,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3589,Z7715,Z3589,Z3589⟩⟩,⟨⟨Z606,(R Z5034 u109 109),Z606,Z606⟩,⟨Z1653,Z5632,Z1653,Z1653⟩,⟨(R (R Z2714 u84 84) u120 120),Z6811,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3827⟩,⟨⟨Z811,(R Z5172 u84 84),Z811,Z811⟩,⟨Z1873,(R (R Z5842 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u121 Z2961 121),(R Z7015 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4551 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5333 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6268,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3390,Z7483,Z3390,Z3390⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4937 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1487,(R Z5495 u117 117),Z1487,Z1487⟩,⟨(R u18 Z2570 18),Z6596,(R u18 Z2570 18),(R u18 Z2570 18)⟩,⟨Z3633,(R Z7756 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z663,(R (R Z5064 u84 84) u107 107),Z663,Z663⟩,⟨(R u65 Z1703 65),(R (R Z5676 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2777 62),(R Z6841 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩,⟨⟨(R u18 Z877 18),(R (R Z5204 u90 90) u117 117),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1931,Z5930,Z1931,Z1931⟩,⟨Z3071,(R Z7148 u98 98),Z3071,Z3071⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5240,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),Z6044,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7241 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z270,Z4668,Z270,Z270⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2319,Z6408,Z2319,Z2319⟩,⟨Z3469,Z7604,Z3469,Z3469⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4968,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1574,(R Z5559 u109 109),Z1574,Z1574⟩,⟨Z2646,Z6719,Z2646,Z2646⟩,⟨Z3727,Z7827,Z3727,Z3727⟩⟩,⟨⟨(R u7 Z714 7),(R Z5096 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1813 u107 107),(R Z5739 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6889,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4369,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R Z5279 u107 107),Z1041,Z1041⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨Z3319,(R Z7274 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z314 7),(R Z4716 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1353,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1353,Z1353⟩,⟨(R (R Z2451 u109 109) u127 127),Z6468,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3534,(R Z7693 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5001 u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5599 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 Z2679 56),(R Z6760 u75 75),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3776⟩,⟨⟨Z778,(R (R (R Z5137 u63 63) u84 84) u127 127),Z778,Z778⟩,⟨(R Z1843 u40 40),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2944 57),Z6976,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4468 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1089 18),(R Z5308 u117 117),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2202,(R Z6220 u75 75),Z2202,Z2202⟩,⟨Z3357,Z7366,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z337 7),(R Z4915 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1392 u75 75),(R Z5460 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2503 u110 110),Z6532,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3596,Z7728,Z3596,Z3596⟩⟩,⟨⟨Z621,(R Z5038 u117 117),Z621,Z621⟩,⟨Z1657,Z5641,Z1657,Z1657⟩,⟨Z2722,Z6817,Z2722,Z2722⟩,Z3832⟩,⟨⟨(R u1 Z823 1),(R Z5181 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z5853 u117 117),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7035,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4598 u107 107),Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5340 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6284,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3417,(R Z7578 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4943 u90 90) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1498,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1498,Z1498⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z6628 u98 98),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3645,(R Z7765 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5069 u84 84) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1724,(R (R Z5692 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6848 u98 98),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3875⟩,⟨⟨(R u18 Z881 18),Z5211,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u104 Z1966 104),Z5960,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7173 u75 75),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4340 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z974 18),(R (R Z5246 u63 63) u127 127),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u104 Z2058 104),(R Z6064 u28 28),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3197 126),(R (R Z7248 u28 28) u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z290,Z4674,Z290,Z290⟩,⟨Z1235,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1235,Z1235⟩,⟨(R u62 Z2358 62),Z6416,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3493,Z7615,Z3493,Z3493⟩⟩,⟨⟨Z512,(R (R Z4978 u63 63) u127 127),Z512,Z512⟩,⟨Z1580,(R (R Z5571 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2661,(R Z6731 u75 75),Z2661,Z2661⟩,Z3735⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6905 u75 75),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4396,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1049,Z1049⟩,⟨(R Z2105 u42 42),Z6160,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3323,Z7295,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4729 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨Z2458,Z6488,Z2458,Z2458⟩,⟨Z3548,Z7698,Z3548,Z3548⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R Z5008 u117 117),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1638,(R (R Z5607 u63 63) u127 127),Z1638,Z1638⟩,⟨(R u56 Z2684 56),Z6770,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3789⟩,⟨⟨Z788,(R Z5146 u84 84),Z788,Z788⟩,⟨Z1852,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1852,Z1852⟩,⟨(R u57 Z2948 57),Z6985,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4496,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R Z5314 u90 90),Z1116,Z1116⟩,⟨Z2210,Z6236,Z2210,Z2210⟩,⟨Z3375,Z7412,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z361 71),Z4922,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1439 76),(R Z5475 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2518 57),(R Z6556 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R (R Z7741 u28 28) u98 98),Z3613,Z3613⟩⟩,⟨⟨(R Z647 u109 109),Z5045,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,(R Z6829 u28 28),Z2732,Z2732⟩,Z3854⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,(R (R Z5862 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u57 Z3021 57),Z7059,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5346 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2285,Z6304,Z2285,Z2285⟩,⟨Z3427,Z7587,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R Z4950 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),(R (R Z5520 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2613,Z6648,Z2613,Z2613⟩,⟨Z3656,(R Z7769 u98 98),Z3656,Z3656⟩⟩,⟨⟨Z683,(R (R Z5075 u84 84) u90 90),Z683,Z683⟩,⟨(R Z1736 u42 42),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u62 Z2792 62),Z6853,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩,⟨⟨Z917,Z5217,Z917,Z917⟩,⟨(R u7 Z1992 7),Z5980,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3115,(R Z7193 u75 75),Z3115,Z3115⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z982 18),Z5251,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u104 Z2071 104),Z6092,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3208 126),(R (R Z7255 u28 28) u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z294,(R (R Z4690 u63 63) u127 127),Z294,Z294⟩,⟨(R u57 Z1248 57),(R Z5397 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,Z6436,Z2401,Z2401⟩,⟨Z3505,Z7636,Z3505,Z3505⟩⟩,⟨⟨(R Z518 u12 12),(R Z4983 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5580 u63 63) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2665,Z6741,Z2665,Z2665⟩,Z3741⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1822,Z1822⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6922 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4419 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u117 117),Z5292,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6184 u75 75),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3327,Z7325,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z326 71),(R Z4904 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),Z5436,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6504 u98 98),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3568,Z7703,Z3568,Z3568⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R (R Z5025 u107 107) u117 117),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1646,(R Z5625 u109 109),Z1646,Z1646⟩,⟨Z2695,Z6806,Z2695,Z2695⟩,Z3806⟩,⟨⟨(R u76 Z797 76),(R (R Z5165 u84 84) u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 Z1863 104),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2957 121),(R Z6999 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4524 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u82 82),(R Z5320 u90 90),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z2248,Z6252,Z2248,Z2248⟩,⟨Z3384,Z7458,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z366 71),Z4930,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R (R Z5484 u109 109) u117 117),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z6576,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,(R Z7750 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z652,(R (R (R Z5053 u63 63) u117 117) u127 127),Z652,Z652⟩,⟨(R u1 Z1678 1),Z5657,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2741,Z6835,Z2741,Z2741⟩,Z3861⟩,⟨⟨(R u18 Z869 18),(R (R Z5199 u90 90) u107 107),(R u18 Z869 18),(R u18 Z869 18)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5902,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3034 57),(R Z7097 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4624 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,(R (R Z5355 u90 90) u109 109),Z1187,Z1187⟩,⟨Z2297,(R Z6320 u98 98),Z2297,Z2297⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z440,Z4955,Z440,Z440⟩,⟨Z1553,Z5535,Z1553,Z1553⟩,⟨Z2626,Z6668,Z2626,Z2626⟩,⟨Z3666,Z7779,Z3666,Z3666⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5081 u84 84) u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1779,(R (R Z5721 u107 107) u117 117),Z1779,Z1779⟩,⟨Z2825,(R Z6861 u98 98),Z2825,Z2825⟩,(R Z4052 u84 84)⟩,⟨⟨Z940,Z5222,Z940,Z940⟩,⟨(R u7 Z1997 7),Z5996,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u122 122),(R (R Z7217 u28 28) u75 75),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4284 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5233,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),Z6032,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7228 u28 28) u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z267,(R (R (R Z4646 u63 63) u109 109) u127 127),Z267,Z267⟩,⟨(R u56 Z1200 56),(R Z5366 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2313,Z6348,Z2313,Z2313⟩,⟨Z3454,Z7598,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z467 76),(R Z4962 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1559,(R Z5553 u107 107),Z1559,Z1559⟩,⟨Z2635,Z6708,Z2635,Z2635⟩,⟨Z3716,(R Z7804 u98 98),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z707 7),(R Z5091 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,(R Z5734 u117 117),Z1791,Z1791⟩,⟨(R u56 Z2832 56),Z6868,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4364,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5264 u117 117),Z1023,Z1023⟩,⟨(R (R u104 Z2080 104) u120 120),Z6112,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7265 u75 75) u98 98),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4706 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6456 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3524,(R Z7663 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z586 76),(R Z4994 u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5589 u107 107),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u56 Z2673 56),(R Z6753 u75 75),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3762⟩,⟨⟨(R Z754 u75 75),(R Z5125 u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1833,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1833,Z1833⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4464,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1082 18),Z5301,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2196,(R (R Z6204 u75 75) u98 98),Z2196,Z2196⟩,⟨Z3352,(R Z7359 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z334,(R (R Z4912 u84 84) u107 107),Z334,Z334⟩,⟨Z1389,(R Z5455 u107 107),Z1389,Z1389⟩,⟨(R u104 Z2489 104),Z6527,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3591,Z7716,Z3591,Z3591⟩⟩,⟨⟨Z609,(R (R (R Z5035 u63 63) u109 109) u127 127),Z609,Z609⟩,⟨Z1654,(R Z5634 u117 117),Z1654,Z1654⟩,⟨(R (R Z2715 u84 84) u120 120),Z6812,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3828⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5176 u84 84),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1876,(R (R Z5846 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z7021,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z4590 u107 107) u109 109),Z164,Z164⟩,⟨(R u7 Z1135 7),(R Z5335 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6272,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3412,(R Z7568 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z387,(R Z4938 u90 90),Z387,Z387⟩,⟨Z1495,Z5497,Z1495,Z1495⟩,⟨(R u18 Z2576 18),Z6600,(R u18 Z2576 18),(R u18 Z2576 18)⟩,⟨Z3641,(R Z7757 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z665,(R Z5066 u84 84),Z665,Z665⟩,⟨(R u65 Z1704 65),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2780 62),(R Z6844 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3868⟩,⟨⟨(R u18 Z878 18),(R Z5206 u90 90),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R Z1948 u40 40),Z5942,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z3092 u64 64),(R Z7149 u98 98),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4322,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u87 87),Z5241,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),Z6052,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),(R Z7245 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z271,(R (R Z4670 u63 63) u127 127),Z271,Z271⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5383 u90 90) u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2320,(R Z6409 u28 28),Z2320,Z2320⟩,⟨Z3470,(R Z7605 u98 98),Z3470,Z3470⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4971 u109 109),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1577 u63 63),(R (R Z5562 u109 109) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2649,Z6720,Z2649,Z2649⟩,⟨Z3729,Z7828,Z3729,Z3729⟩⟩,⟨⟨(R u7 Z716 7),(R Z5097 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,(R (R Z5742 u63 63) u127 127),Z1814,Z1814⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6892,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z5280 u107 107),Z1044,Z1044⟩,⟨(R u57 Z2095 57),Z6136,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,(R Z7275 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1355,(R Z5423 u109 109),Z1355,Z1355⟩,⟨(R (R Z2452 u107 107) u127 127),Z6472,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3545,(R Z7694 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z590 76),(R Z5003 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5600 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2680,(R Z6761 u75 75),Z2680,Z2680⟩,Z3780⟩,⟨⟨(R Z779 u12 12),(R (R Z5140 u84 84) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 Z1849 104),(R Z5817 u109 109),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2945 57),Z6978,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨Z88,Z4472,Z88,Z88⟩,⟨(R Z1100 u30 30),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2206,(R Z6224 u75 75),Z2206,Z2206⟩,⟨Z3359,Z7387,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4917 u84 84) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1393 u75 75),(R (R Z5463 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2507,(R Z6536 u28 28),Z2507,Z2507⟩,⟨Z3609,(R Z7734 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z623,Z5040,Z623,Z623⟩,⟨Z1658,(R (R Z5642 u63 63) u127 127),Z1658,Z1658⟩,⟨Z2723,Z6818,Z2723,Z2723⟩,Z3833⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1888,(R (R Z5856 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7037 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2282 106),Z6288,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3422,Z7581,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4944 u90 90) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,(R (R Z5508 u63 63) u127 127),Z1499,Z1499⟩,⟨(R (R (R Z2610 u82 82) u98 98) u122 122),Z6632,(R (R (R Z2610 u82 82) u98 98) u122 122),(R (R (R Z2610 u82 82) u98 98) u122 122)⟩,⟨Z3647,(R Z7766 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z678 u30 30),(R Z5071 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1733 u42 42),(R Z5694 u117 117),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6849,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3876⟩,⟨⟨(R u18 Z882 18),(R Z5213 u107 107),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5964 u75 75),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z3105,(R Z7175 u75 75),Z3105,Z3105⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4344,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,Z5247,Z976,Z976⟩,⟨(R u104 Z2061 104),Z6068,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3199 126),(R (R Z7250 u28 28) u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z291,(R Z4679 u117 117),Z291,Z291⟩,⟨(R u57 Z1239 57),(R (R Z5390 u90 90) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2362 62),(R Z6420 u98 98),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3498,Z7627,Z3498,Z3498⟩⟩,⟨⟨(R Z514 u12 12),Z4979,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1585,Z5575,Z1585,Z1585⟩,⟨Z2662,Z6733,Z2662,Z2662⟩,Z3737⟩,⟨⟨(R u7 Z723 7),(R (R Z5107 u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R (R Z5752 u63 63) u127 127),Z1818,Z1818⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6906 u75 75),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4408 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R Z5285 u109 109),Z1054,Z1054⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6168,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3324,Z7298,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4730 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,(R Z5427 u117 117),Z1361,Z1361⟩,⟨Z2461,Z6492,Z2461,Z2461⟩,⟨Z3563,Z7699,Z3563,Z3563⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R (R Z5011 u63 63) u127 127),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1640,(R Z5618 u107 107),Z1640,Z1640⟩,⟨(R u56 Z2685 56),Z6772,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3801⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1854,(R (R Z5824 u109 109) u117 117),Z1854,Z1854⟩,⟨(R u121 Z2954 121),Z6988,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4500 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5315 u90 90),Z1118,Z1118⟩,⟨Z2213,Z6244,Z2213,Z2213⟩,⟨Z3376,(R Z7413 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z362 71),Z4925,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2521 57),(R Z6560 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3615,(R (R Z7744 u28 28) u98 98),Z3615,Z3615⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5046 u63 63) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1668 1),(R Z5654 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2735,Z6830,Z2735,Z2735⟩,Z3858⟩,⟨⟨(R Z859 u82 82),(R Z5193 u90 90),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1897,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1897,Z1897⟩,⟨(R u57 Z3022 57),Z7070,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4208⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5350 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2286 76),Z6308,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3428,(R Z7588 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R (R Z5531 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2619,Z6652,Z2619,Z2619⟩,⟨Z3661,(R Z7772 u98 98),Z3661,Z3661⟩⟩,⟨⟨Z686,(R (R Z5076 u84 84) u90 90),Z686,Z686⟩,⟨(R Z1738 u42 42),(R (R Z5707 u63 63) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u126 Z2815 126),(R Z6856 u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3881⟩,⟨⟨Z919,(R Z5218 u117 117),Z919,Z919⟩,⟨(R u7 Z1993 7),Z5984,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3116,(R Z7195 u75 75),Z3116,Z3116⟩,(R Z4270 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4354 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z983 18),(R Z5254 u117 117),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u104 Z2074 104),Z6097,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7258 u75 75),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z295,(R (R Z4691 u63 63) u127 127),Z295,Z295⟩,⟨(R u121 Z1274 121),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2402,Z6440,Z2402,Z2402⟩,⟨Z3512,Z7639,Z3512,Z3512⟩⟩,⟨⟨Z519,Z4984,Z519,Z519⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5582 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2666,Z6744,Z2666,Z2666⟩,Z3754⟩,⟨⟨(R u71 Z740 71),(R (R Z5118 u84 84) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1826,(R Z5796 u107 107),Z1826,Z1826⟩,⟨(R (R u56 Z2900 56) u64 64),Z6923,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4420 u63 63) u127 127),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5294 u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z6188 u75 75),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3333,Z7330,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4905 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,Z5437,Z1369,Z1369⟩,⟨(R (R Z2480 u40 40) u64 64),Z6508,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3569,(R Z7705 u98 98),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1649,(R Z5626 u109 109),Z1649,Z1649⟩,⟨Z2700,Z6807,Z2700,Z2700⟩,Z3809⟩,⟨⟨Z800,(R (R Z5167 u84 84) u109 109),Z800,Z800⟩,⟨Z1864,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1864,Z1864⟩,⟨(R u121 Z2958 121),Z7005,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨Z141,Z4530,Z141,Z141⟩,⟨Z1126,(R Z5321 u90 90),Z1126,Z1126⟩,⟨Z2250,(R Z6256 u28 28),Z2250,Z2250⟩,⟨Z3385,(R Z7461 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4931,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1469 u30 30),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2547 121),Z6580,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7751 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z653,(R (R Z5056 u63 63) u127 127),Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z5659 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2744,Z6837,Z2744,Z2744⟩,Z3862⟩,⟨⟨(R u18 Z873 18),(R (R Z5200 u90 90) u109 109),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5906,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z3046 121),Z7126,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z4632 u109 109),Z247,Z247⟩,⟨Z1193,(R Z5356 u90 90),Z1193,Z1193⟩,⟨Z2299,Z6324,Z2299,Z2299⟩,⟨Z3445,(R Z7593 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z446,(R Z4958 u109 109),Z446,Z446⟩,⟨Z1554,(R Z5538 u117 117),Z1554,Z1554⟩,⟨Z2630,Z6672,Z2630,Z2630⟩,⟨Z3668,Z7786,Z3668,Z3668⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5082 u84 84) u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1787,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1787,Z1787⟩,⟨(R u56 Z2826 56),Z6863,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4056⟩,⟨⟨Z941,Z5224,Z941,Z941⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6004,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z3120 u122 122),(R Z7218 u75 75),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4290 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29384 ok29384)
