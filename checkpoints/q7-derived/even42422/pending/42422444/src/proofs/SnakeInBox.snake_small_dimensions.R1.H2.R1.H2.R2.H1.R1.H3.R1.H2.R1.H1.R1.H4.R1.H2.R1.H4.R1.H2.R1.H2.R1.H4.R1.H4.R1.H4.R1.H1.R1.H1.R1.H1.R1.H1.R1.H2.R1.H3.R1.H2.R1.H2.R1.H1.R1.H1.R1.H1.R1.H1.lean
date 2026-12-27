import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31345 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102263641784378) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1026915279752052780) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1130534357481406472) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 206716307161204) (lf 7305631311597431685142) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1400971) (lf 100066027552796) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 837769592289312822) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586579) (lf 1130511269347491872) (lf 6107586579) (lf 6107586579)) (node (lf 3162391) (lf 111061412429856) (lf 3162391) (lf 3162391))) (node (node (lf 29139004465157) (lf 1026906484061798428) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307680279) (lf 1008908577555562554) (lf 34638307680279) (lf 34638307680279)) (node (lf 1153045214564909216) (lf 16845946950) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3342663) (lf 107763951239216) (lf 3342663) (lf 3342663))) (node (node (lf 51129505521677) (lf 136352864600136) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 1035940071327088716) (lf 1581121) (lf 1581121)) (node (lf 15906676941) (lf 7969903241739952013320) (lf 15906676941) (lf 15906676941)) (lf 3539325))) (node (node (node (lf 1597575) (lf 109960223211592) (lf 1597575) (lf 1597575)) (node (lf 125355869642914) (lf 900819985864507444) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147913) (lf 1130485979774369812) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105595) (lf 12349259798) (lf 2105595) (lf 2105595))) (node (node (lf 7527046280383705464964) (lf 864776894657495068) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 900819986804178998) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 138001058676774) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 122058140057636) (lf 3178789) (lf 3178789))) (node (node (lf 819742003734659206) (lf 136350985551916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 8412634137495366893632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 55531981545509) (lf 130856782831726) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391835) (lf 1071961177267748926) (lf 3391835) (lf 3391835))) (node (node (lf 1302559) (lf 15435874394) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1117015860944044118) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040902830) (lf 7305604284502109274124) (lf 16040902830) (lf 16040902830)) (lf 85769020735499))) (node (node (node (lf 9463472261) (lf 125353386082390) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1116998268757737524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 1130491477466808342) (lf 113813212455107) (lf 113813212455107)) (node (lf 3162371) (lf 7305631313796454940698) (lf 3162371) (lf 3162371))) (node (node (lf 1695879) (lf 837755298638151708) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1008906378532306998) (lf 16040452263) (lf 16040452263)) (node (lf 16711885001) (lf 16845717546) (lf 16711885001) (lf 16711885001)) (node (lf 3457325) (lf 855785095410728998) (lf 3457325) (lf 3457325))) (node (node (lf 12416458889) (lf 112162400469046) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 1008911876761583680) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808365607) (lf 7305586267904576503816) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359083) (lf 108864402407486) (lf 3359083) (lf 3359083))) (node (node (lf 14966841503) (lf 1008900880973856812) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1026943867457142880) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 12349177868) (lf 679987) (lf 679987)) (lf 1106006))) (node (node (node (lf 1237127) (lf 136347495645195) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 136347495612468) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129756131049612) (lf 1130500273828397082) (lf 129756131049612) (lf 129756131049612)) (node (lf 3326217) (lf 999889287967440928) (lf 3326217) (lf 3326217))) (node (node (lf 11879456905) (lf 918820091930968092) (lf 11879456905) (lf 11879456905)) (node (lf 105564995944592) (lf 864793388808405050) (lf 105564995944592) (lf 105564995944592)) (node (lf 15034212510) (lf 2056376) (lf 15034212510) (lf 15034212510)) (node (lf 3473723) (lf 12349423658) (lf 3473723) (lf 3473723))) (node (node (lf 85232590957989897477251082) (lf 136351925076026) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592303) (lf 109958277054536) (lf 4362592303) (lf 4362592303)) (node (lf 128108608659657) (lf 828759097586614280) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 999917877820325958) (lf 3252619) (lf 3252619))) (node (node (lf 15100813469) (lf 864785692227010604) (lf 15100813469) (lf 15100813469)) (node (lf 13758963909) (lf 138004682154094) (lf 13758963909) (lf 13758963909)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543)) (lf 105562176487476)))) (node (node (node (node (lf 286739) (lf 102261695397895) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1026915279752085548) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 1130491476795719692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905775456441) (lf 7305649325995941199894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 42334217805837) (lf 10469687324) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 837769593363054646) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564352149) (lf 138003608764448) (lf 14564352149) (lf 14564352149)) (node (lf 3293463) (lf 1071978767843180576) (lf 3293463) (lf 3293463))) (node (node (lf 10537312389) (lf 11543150636) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 9150611983537613340730) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 16845979722) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 111062486171696) (lf 3342667) (lf 3342667))) (node (node (lf 10478164980977407000588) (lf 125358016593996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047604256) (lf 8486511192379956658252) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1957999) (lf 130851011411976) (lf 1957999) (lf 1957999)) (lf 3441023))) (node (node (node (lf 1597587) (lf 112159246434380) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1008906378532012084) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 1130494775867523092) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2105533) (lf 7969849206241004863510) (lf 2105533) (lf 2105533))) (node (node (lf 647215) (lf 1008892084880834588) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 900819988146356278) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 1130514568285077542) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 999903581887250468) (lf 3162407) (lf 3162407))) (node (node (lf 14563860629) (lf 13422362676) (lf 14563860629) (lf 14563860629)) (node (lf 136902151184567) (lf 105559156768832) (lf 136902151184567) (lf 136902151184567)) (node (lf 1603345245796859940) (lf 6051162634893771505672) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3539291) (lf 122059079745606) (lf 3539291) (lf 3539291))) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 136347495776342) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 3014766) (lf 6051252709085342334988) (lf 3014766) (lf 3014766)) (lf 11543830572))) (node (node (node (lf 10000375941) (lf 136348502523990) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1026930672914726964) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 1130500273559961622) (lf 113263322349706) (lf 113263322349706)) (node (lf 3227907) (lf 7305649328194964455450) (lf 3227907) (lf 3227907))) (node (node (lf 7600842271574581133446) (lf 7379562406379015110684) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 1116992771199811638) (lf 35737416622125) (lf 35737416622125)) (node (lf 1558296054712647706) (lf 1130507971886301232) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3260721) (lf 104464745218086) (lf 3260721) (lf 3260721))) (node (node (lf 828750302433935496) (lf 125356540198966) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227823600260169882) (lf 1035933474525855808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777095) (lf 7010456377123196321800) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506539) (lf 15570812990) (lf 3506539) (lf 3506539))) (node (node (lf 53328528777233) (lf 6863008545114027376684) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 1117015860944126048) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 999910177346502668) (lf 2023635) (lf 2023635)) (lf 1106026))) (node (node (node (lf 1188959098322862084) (lf 123154362876000) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 7114276916) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1130512368456482842) (lf 5302214727) (lf 5302214727)) (node (lf 3260685) (lf 93469226123296) (lf 3260685) (lf 3260685))) (node (node (lf 1812111379) (lf 918820093004709916) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 8486367067296275890234) (lf 3557187603) (lf 3557187603)) (node (lf 1843297) (lf 1130511271360757822) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 882806693846089776) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 123158187999296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 9150593976835685220424) (lf 4228341791) (lf 4228341791)) (node (lf 136355080093924) (lf 7969786148149640167432) (lf 136355080093924) (lf 136355080093924)) (node (lf 3449251) (lf 15570911306) (lf 3449251) (lf 3449251))) (node (node (lf 8265006124671624773776) (lf 9150449846254446313516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571875973) (lf 1130493675550572552) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121147447) (lf 12349243412) (lf 8121147447) (lf 8121147447)) (lf 6040223755)))) (node (node (node (node (lf 1106053) (lf 105562176667712) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 8486511174787770613804) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964805) (lf 1130500272888872972) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835801273) (lf 7231916392896497319958) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 864791189785149494) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14497235092) (lf 1130500274499485732) (lf 14497235092) (lf 14497235092)) (node (lf 3277083) (lf 828759099465662500) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 900825484362317888) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181459523) (lf 16846094424) (lf 7181459523) (lf 7181459523)) (node (lf 3490125) (lf 130853695766576) (lf 3490125) (lf 3490125))) (node (node (lf 86322065875085) (lf 737366) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 1026932872340865100) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449960495) (lf 6051198665889813790732) (lf 7449960495) (lf 7449960495)) (lf 1105931))) (node (node (node (lf 872488965) (lf 1008918473160097803) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 102260621656116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1130511268542185492) (lf 1663051) (lf 1663051)) (node (lf 25636552814) (lf 999907978994302998) (lf 25636552814) (lf 25636552814))) (node (node (lf 1302673) (lf 7084369465202851627036) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 8412634131997808754742) (lf 11879702699) (lf 11879702699)) (node (lf 16711950553) (lf 138003608813606) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 15570599972) (lf 3309863) (lf 3309863))) (node (node (lf 12416376969) (lf 15033172020) (lf 12416376969) (lf 12416376969)) (node (lf 1531963) (lf 1116998268757917760) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 76974940848136) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490145) (lf 1818808) (lf 3490145) (lf 3490145))) (node (node (lf 10805829783) (lf 15301689444) (lf 10805829783) (lf 10805829783)) (node (lf 9445602263833815416992) (lf 1117015860944044122) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 974965) (lf 828755799320117260) (lf 974965) (lf 974965)) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 125351037190155) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 112156226453556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495245658989871172) (lf 1130514567211335702) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 3449251) (lf 108861986488346) (lf 3449251) (lf 3449251))) (node (node (lf 3288473613) (lf 8412580074508629049372) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 9150593966940080570422) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321755) (lf 16845766704) (lf 6510321755) (lf 6510321755)) (node (lf 3424565) (lf 118758396592166) (lf 3424565) (lf 3424565))) (node (node (lf 972878685320429704) (lf 105565599039546) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559213) (lf 8265060189303468556360) (lf 12953559213) (lf 12953559213)) (node (lf 131407143297191) (lf 6272631650169745866760) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 15570862148) (lf 3408241) (lf 3408241))) (node (node (lf 87046201075363972919820304) (lf 819749696221659180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505150531) (lf 137999447662624) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056371) (lf 1071978766501003276) (lf 2056371) (lf 2056371)) (lf 837764092583575563))) (node (node (node (lf 1188989885118226438) (lf 125351439925259) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1351106279510458380) (lf 1117015860944044084) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 138004279803930) (lf 14966972619) (lf 14966972619)) (node (lf 3244303) (lf 891813892027105312) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 1116978477548617756) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 9150485882748046737466) (lf 12282388627) (lf 12282388627)) (node (lf 193520556802080) (lf 122058542325822) (lf 193520556802080) (lf 193520556802080)) (node (lf 3473729) (lf 972878686393663536) (lf 3473729) (lf 3473729))) (node (node (lf 837756402512576650) (lf 136352327729216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911309487) (lf 1117002666804592712) (lf 105015911309487) (lf 105015911309487)) (node (lf 61030076801099) (lf 12349145096) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 130856380121176) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 138001058430984) (lf 15369543813) (lf 15369543813)) (node (lf 7986798679) (lf 111060607123476) (lf 7986798679) (lf 7986798679)) (lf 136348502523956)))) (node (node (node (node (lf 1597573) (lf 105560230330379) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 9150611975841031946284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477229061188665412) (lf 1130514566540247052) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1121531562716496056) (lf 999895884366217238) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 112711552835717) (lf 7527046286976412385308) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 8486367065097252634678) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 16845668388) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 7969786163542802956324) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044239291965446) (lf 123156845821996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 9150485886046581620800) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 15972868206) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 12752191550) (lf 3490135) (lf 3490135))) (node (node (lf 846764701413228692) (lf 868438) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197744817) (lf 7114276950) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449960551) (lf 82472767504396) (lf 7449960551) (lf 7449960551)) (lf 85770967367708))) (node (node (node (lf 1409392645) (lf 9060434006) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427555) (lf 105559156588596) (lf 127005338427555) (lf 127005338427555)) (node (lf 99739700883462732043010058) (lf 16845537300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17249018081) (lf 15570485270) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433739) (lf 8264961085922410414108) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 100061598629942) (lf 11745452199) (lf 11745452199)) (node (lf 2040025) (lf 138001058709546) (lf 2040025) (lf 2040025)) (node (lf 3260715) (lf 7305703377987562766374) (lf 3260715) (lf 3260715))) (node (node (lf 12416458901) (lf 16643981364) (lf 12416458901) (lf 12416458901)) (node (lf 1414164371814629402) (lf 105560230543424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1044961022799544484) (lf 5682272789415183171592) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424613) (lf 127557845844056) (lf 3424613) (lf 3424613))) (node (node (lf 12819095707) (lf 16643981418) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 126450951569498) (lf 5033746499) (lf 5033746499)) (node (lf 974931) (lf 96766418878476) (lf 974931) (lf 974931)) (lf 12885426187))) (node (node (node (lf 188423) (lf 7114276875) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 6040502324) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713566560397) (lf 1130491477735243802) (lf 112713566560397) (lf 112713566560397)) (node (lf 3211529) (lf 999917874867535898) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 900805693421453340) (lf 9731940489) (lf 9731940489)) (node (lf 105564995961004) (lf 1035927976967716918) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321693) (lf 138001461477438) (lf 6510321693) (lf 6510321693)) (node (lf 3424567) (lf 999917875672842278) (lf 3424567) (lf 3424567))) (node (node (lf 50029725442067) (lf 123157785346106) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 109958277021768) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076843046387410583718) (lf 91268592222216) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539313) (lf 118760544075846) (lf 3539313) (lf 3539313))) (node (node (lf 12953329823) (lf 9150404810258172526636) (lf 12953329823) (lf 12953329823)) (node (lf 13490495683) (lf 138001997799494) (lf 13490495683) (lf 13490495683)) (node (lf 1126035161941164210) (lf 84672327663636) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 94567328858156))) (node (node (node (lf 352267) (lf 136348502524010) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 7084387493895012302902) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845519) (lf 1130496975696117792) (lf 16040845519) (lf 16040845519)) (node (lf 3178773) (lf 7305793446681575456800) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 1116978477548650524) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703188) (lf 918836585679126586) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 141302345490593) (lf 16845930564) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227973) (lf 7305766433879904206896) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 123158724870216) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327646) (lf 112157300277324) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1630363545429098570) (lf 107761266884616) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3416479)) (node (node (lf 6644129827) (lf 918828889097732140) (lf 6644129827) (lf 6644129827)) (node (lf 56629748359235) (lf 16845438984) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577781943) (lf 130851816718356) (lf 16577781943) (lf 16577781943)) (lf 100064886997046))))) (node (node (node (node (node (lf 286725) (lf 102263641817146) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 94565114232876) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 1130484879725854732) (lf 127007486189767) (lf 127007486189767)) (node (lf 1693419988264583256) (lf 999887088273063958) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1663115) (lf 102265050841116) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 8264979114614571089974) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 1130512368859136032) (lf 1728707) (lf 1728707)) (node (lf 3211543) (lf 118757993938976) (lf 3211543) (lf 3211543))) (node (node (lf 1243008891726479364) (lf 9150611967044938924060) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 34638307581975) (lf 1026922976333479994) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668512) (lf 138003609075782) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457353) (lf 108863462883376) (lf 3457353) (lf 3457353))) (node (node (lf 51129237020685) (lf 13690912844) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738356162593) (lf 112157300310092) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 118756383326216) (lf 15906676909) (lf 15906676909)) (lf 3359103))) (node (node (node (lf 1335435) (lf 109960491647048) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 918834384642424884) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502109321) (lf 1130488178797658132) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056429) (lf 122058139942934) (lf 2056429) (lf 2056429))) (node (node (lf 7527046286980976582794) (lf 900805692213329948) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 900819987072614454) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 1130507971215212582) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195173) (lf 127555698196516) (lf 3195173) (lf 3195173))) (node (node (lf 10805764245) (lf 12214255668) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651826838) (lf 8486421113790339317824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603345245797105732) (lf 138004683014254) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3440987) (lf 13154844740) (lf 3440987) (lf 3440987))) (node (node (lf 2214846491) (lf 868442) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 125351439925334) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040706222) (lf 7453178237092054122508) (lf 16040706222) (lf 16040706222)) (lf 85771235967004))) (node (node (node (lf 10000343173) (lf 126452897726550) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 109956934729780) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 927853687049044106) (lf 1130493676490096662) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3187075) (lf 87971265249306) (lf 3187075) (lf 3187075))) (node (node (lf 1433759) (lf 8412553052910864777244) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 1026920777310224438) (lf 16040583343) (lf 16040583343)) (node (lf 51133398212635) (lf 138003608846378) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522861) (lf 891813892429758502) (lf 3522861) (lf 3522861))) (node (node (lf 14563942537) (lf 12214517814) (lf 14563942537) (lf 14563942537)) (node (lf 9224227824150620029082) (lf 9150593972437638709312) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 65428391780391) (lf 7453160220494521352200) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391851) (lf 999907981678657598) (lf 3391851) (lf 3391851))) (node (node (lf 8191210140627843104918) (lf 1026915279751774252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 9150612004428334268512) (lf 13624729795) (lf 13624729795)) (node (lf 13651122103079349665842) (lf 7453340366678639755276) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 704523))) (node (node (node (lf 1368199) (lf 136348770959450) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 123151745499188) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 138001058578458) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3178765) (lf 7305658338692754096160) (lf 3178765) (lf 3178765))) (node (node (lf 11879587985) (lf 8265060165114212745244) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 864793389076840506) (lf 1466419) (lf 1466419)) (node (lf 123160269275294) (lf 138003206307928) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522875) (lf 108863060230186) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897410068490) (lf 112163071557696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592287) (lf 1117002666804461640) (lf 4362592287) (lf 4362592287)) (node (lf 136904835915977) (lf 7010555456314998652936) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 8781623065464292442182) (lf 3375481) (lf 3375481))) (node (node (lf 123708011454621) (lf 864785692495446060) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840344261) (lf 1130484879457419272) (lf 125907840344261) (lf 125907840344261)) (node (lf 991351) (lf 91269397528596) (lf 991351) (lf 991351)) (lf 109960223064116)))) (node (node (node (node (lf 548883) (lf 102261695397899) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1035922479141044268) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1130493675819008012) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 141303956185305) (lf 90170020102166) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 80999653353768227677749252) (lf 10469720092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 9150422830154240180278) (lf 103915460010125) (lf 103915460010125)) (node (lf 14161584277) (lf 1130534359092019232) (lf 14161584277) (lf 14161584277)) (node (lf 3326231) (lf 91270471270436) (lf 3326231) (lf 3326231))) (node (node (lf 1286293) (lf 100067101294636) (lf 1286293) (lf 1286293)) (node (lf 105015777091763) (lf 1035930175990972474) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181475939) (lf 138003609108554) (lf 7181475939) (lf 7181475939)) (node (lf 3375437) (lf 118759067680816) (lf 3375437) (lf 3375437))) (node (node (lf 10478164982626875768844) (lf 126457528238156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926222913568) (lf 1008918473831350348) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449960551) (lf 999917873659576328) (lf 7449960551) (lf 7449960551)) (lf 3473791))) (node (node (node (lf 1597603) (lf 112159246467148) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 1026920777309929524) (lf 56628540203047) (lf 56628540203047)) (node (lf 972888033719779464) (lf 1130496974890811412) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941693) (lf 999903580947726358) (lf 1941693) (lf 1941693))) (node (node (lf 81605370723245044590002182) (lf 1026906483658752028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150485880549023481910) (lf 4228243495) (lf 4228243495)) (node (lf 1549304248486510664) (lf 11141029926) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3211559) (lf 108862657576996) (lf 3211559) (lf 3211559))) (node (node (lf 10805764233) (lf 13690830900) (lf 10805764233) (lf 10805764233)) (node (lf 16711622839) (lf 1008911876090413120) (lf 16711622839) (lf 16711622839)) (node (lf 128108474425541) (lf 6272523563778688778248) (lf 128108474425541) (lf 128108474425541)) (node (lf 3318163) (lf 127556637884486) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 15033253984) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 1026943867054456922) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 24696963120) (lf 7305631306099873546252) (lf 24696963120) (lf 24696963120)) (lf 11543085067))) (node (node (node (lf 11074117765) (lf 136347495612427) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 109958276907060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 138001058545686) (lf 1679437) (lf 1679437)) (node (lf 3252619) (lf 91269800181786) (lf 3252619) (lf 3252619))) (node (node (lf 1187857) (lf 7527136358968959959068) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 8412724203990356328502) (lf 4362477615) (lf 4362477615)) (node (lf 1558296054712582170) (lf 1130512369932877872) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3309873) (lf 107763280150566) (lf 3309873) (lf 3309873))) (node (node (lf 972865490509791368) (lf 126456051843126) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559227) (lf 1116998268758081600) (lf 12953559227) (lf 12953559227)) (node (lf 131407277777063) (lf 7305604282303086018568) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539307) (lf 999917877283455038) (lf 3539307) (lf 3539307))) (node (node (lf 53330676293661) (lf 7084369473998944649260) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1117018059967381604) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 118756651761676) (lf 2023603) (lf 2023603)) (lf 1138794))) (node (node (node (lf 9740205138888510980100) (lf 123152416636939) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 136347495645236) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1130514567479771162) (lf 7449731147) (lf 7449731147)) (node (lf 3293453) (lf 828759099197227040) (lf 3293453) (lf 3293453))) (node (node (lf 1812127763) (lf 9150503880653881835548) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 864793390150582330) (lf 3959873587) (lf 3959873587)) (node (lf 53332555800609) (lf 1130512370872401982) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375425) (lf 891813893100847152) (lf 3375425) (lf 3375425))) (node (node (lf 711654513434574986) (lf 125357211287616) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96111964126363120197550110) (lf 1026930673317609544) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108541542600) (lf 1044931879700398088) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473785) (lf 999917878088761418) (lf 3473785) (lf 3473785))) (node (node (lf 1335331) (lf 900814489246040108) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 1130494775062216712) (lf 15369609413) (lf 15369609413)) (node (lf 974951) (lf 107762072190996) (lf 974951) (lf 974951)) (lf 9328869428)))) (node (node (node (node (lf 1138821) (lf 105559156588555) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 1008900881645305900) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1130507969470382092) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153058410315186392) (lf 7305703369191469744150) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 112710479126669) (lf 10469851164) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 864791190053584950) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118761350267028) (lf 1130507971080994852) (lf 118761350267028) (lf 118761350267028)) (node (lf 3375389) (lf 7305703376888051138596) (lf 3375389) (lf 3375389))) (node (node (lf 10256632915856606773254) (lf 112161729380396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 8265042170506912530496) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181459491) (lf 1818741) (lf 7181459491) (lf 7181459491)) (node (lf 3359063) (lf 999917876343930928) (lf 3359063) (lf 3359063))) (node (node (lf 88521223348365) (lf 15033172054) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 1117004865827848268) (lf 106115691389089) (lf 106115691389089)) (node (lf 909415) (lf 81373255860236) (lf 909415) (lf 909415)) (lf 10470121500))) (node (node (node (lf 1409359877) (lf 1008918476045942860) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1116994970222805044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 1130512368053829652) (lf 58829979623499) (lf 58829979623499)) (node (lf 210014640652350) (lf 111060741341206) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1433745) (lf 7379517370382741323804) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 8486421108292781178934) (lf 11879702695) (lf 11879702695)) (node (lf 1843417) (lf 138004279902246) (lf 1843417) (lf 1843417)) (node (lf 3162411) (lf 130852890460196) (lf 3162411) (lf 3162411))) (node (node (lf 14563860617) (lf 15301640244) (lf 14563860617) (lf 14563860617)) (node (lf 34638576115739) (lf 1008911876090445888) (lf 34638576115739) (lf 34638576115739)) (node (lf 130307497435301) (lf 5534689829625983565832) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 1900728) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1035953265466703962) (lf 1597507) (lf 1597507)) (node (lf 958563) (lf 7453250294686092181516) (lf 958563) (lf 958563)) (lf 12483354682))) (node (node (node (lf 13221798021) (lf 125353654517850) (lf 13221798021) (lf 13221798021)) (node (lf 96218878664867) (lf 1008918473160097844) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495245658989871116) (lf 16845553686) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 3482023) (lf 111061009776666) (lf 3482023) (lf 3482023))) (node (node (lf 2214731785) (lf 864776897476165660) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 8486529194683838267446) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869901) (lf 122057602801712) (lf 6241869901) (lf 6241869901)) (node (lf 3473717) (lf 14899527718) (lf 3473717) (lf 3473717))) (node (node (lf 972878685320413320) (lf 109963645616186) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559197) (lf 8486421118188385828936) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266394310) (lf 6493992579054663139336) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441009) (lf 130855037943876) (lf 3441009) (lf 3441009))) (node (node (lf 10625756967207516225552) (lf 8264961094718503436332) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530505183301) (lf 137999716098084) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859795) (lf 82473304375316) (lf 1859795) (lf 1859795)) (lf 864785690750451723))) (node (node (node (lf 900799099506311300) (lf 126450951569419) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351104630041640972) (lf 125351439925300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 1130534358689366042) (lf 16040714443) (lf 16040714443)) (node (lf 3260687) (lf 12349341728) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 1026906483659063324) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 918836584605384762) (lf 12550824099) (lf 12550824099)) (node (lf 193520556769312) (lf 138003609010238) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522881) (lf 122058140155952) (lf 3522881) (lf 3522881))) (node (node (lf 1286173) (lf 112163608428616) (lf 1286173) (lf 1286173)) (node (lf 105015911309471) (lf 112156226535500) (lf 105015911309471) (lf 105015911309471)) (node (lf 61030076801067) (lf 127555697967112) (lf 61030076801067) (lf 61030076801067)) (node (lf 3219847) (lf 1900766) (lf 3219847) (lf 3219847))) (node (node (lf 3422871587) (lf 918828887755554860) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 1130507969201946632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986667575) (lf 118757188632596) (lf 7986667575) (lf 7986667575)) (lf 136348770959412)))) (node (node (node (node (lf 1138823) (lf 1116998269764829248) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 1035922479409578028) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147973) (lf 16845471756) (lf 128106595147973) (lf 128106595147973)) (node (lf 1153058409375531192) (lf 1044931880639922198) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 112711552966797) (lf 774704903854850076) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 864791191127326774) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 138003608797220) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211553) (lf 999895885305741348) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279781031942) (lf 125355869110316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 918839882871832640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 16846274670) (lf 15504007363) (lf 15504007363)) (node (lf 3277145) (lf 972881985465417790) (lf 3277145) (lf 3277145))) (node (node (lf 846764701413228684) (lf 16643981398) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744801) (lf 1026943867054456918) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076833871) (lf 6051225687487578062860) (lf 61030076833871) (lf 61030076833871)) (lf 85767678558219))) (node (node (node (lf 2483134469) (lf 123154362794070) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 1008911876090232884) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 138003608666132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17249018049) (lf 999917874599100438) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695883) (lf 8412535038512355262492) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1008906378532274230) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930377) (lf 1130507971483648042) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309867) (lf 96768163708966) (lf 3309867) (lf 3309867))) (node (node (lf 12416360585) (lf 102266795671606) (lf 12416360585) (lf 12416360585)) (node (lf 1414164371814563866) (lf 1116998268757950528) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1062975421309026468) (lf 6272568599774962565128) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457381) (lf 130856783380590) (lf 3457381) (lf 3457381))) (node (node (lf 14966579355) (lf 819749693805723692) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1117019159478976602) (lf 13356277955) (lf 13356277955)) (node (lf 974899) (lf 7969786150348663422988) (lf 974899) (lf 974899)) (lf 12886040640))) (node (node (node (lf 319495) (lf 9329000538) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 123151745466420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1130493676758532122) (lf 130305886822541) (lf 130305886822541)) (node (lf 3227913) (lf 6493992592248802672672) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 900805694495195164) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 1116992771199942710) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241755165) (lf 138001998348358) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 1071978768245833766) (lf 3359035) (lf 3359035))) (node (node (lf 50031738724379) (lf 125356808634426) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 1117002666804428872) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076870068535266164902) (lf 6494019600652427411464) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359091) (lf 14899789894) (lf 3359091) (lf 3359091))) (node (node (lf 15100813471) (lf 7084387488397454164012) (lf 15100813471) (lf 15100813471)) (node (lf 125907571876035) (lf 138002266234954) (lf 125907571876035) (lf 125907571876035)) (node (lf 991349) (lf 6051252713483388846100) (lf 991349) (lf 991349)) (lf 1116987274648551468))) (node (node (node (lf 614411) (lf 136347495776267) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 7379535399074901999670) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1130500274231050272) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 107762877497376) (lf 3195157) (lf 3195157))) (node (node (lf 7748434236364146507923) (lf 8412724189696705167388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 9150503897146556252218) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 141302345441441) (lf 1130522266879852612) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162439) (lf 999903582692556848) (lf 3162439) (lf 3162439))) (node (node (lf 51129237069845) (lf 125357748158536) (lf 51129237069845) (lf 51129237069845)) (node (lf 864796144299262110) (lf 1117004865827684428) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1630363545429098538) (lf 108860778528776) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441021)) (node (node (lf 11208532131) (lf 9150503889449974857772) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 1130522262853320712) (lf 47834058006599) (lf 47834058006599)) (node (lf 136356019617974) (lf 999917874464882708) (lf 136356019617974) (lf 136356019617974)) (lf 1008906378532012043))))) (node (node (node (node (node (lf 548869) (lf 102260621656075) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 1116987273641639980) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 1130485979237498892) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 206716307144792) (lf 6493992586751244533782) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8412553067204515938358) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 1130514567882424352) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 15570567200) (lf 3227927) (lf 3227927))) (node (node (lf 1220755) (lf 1035913683316555804) (lf 1220755) (lf 1220755)) (node (lf 65425170161687) (lf 1035930175722438714) (lf 65425170161687) (lf 65425170161687)) (node (lf 140752589619360) (lf 138004280164422) (lf 140752589619360) (lf 140752589619360)) (node (lf 3195211) (lf 999907980739133488) (lf 3195211) (lf 3195211))) (node (node (lf 10478164982626875818004) (lf 13690945612) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926223028272) (lf 1117004865827717196) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906480301) (lf 14899281928) (lf 15906480301) (lf 15906480301)) (lf 3383707))) (node (node (node (lf 1597579) (lf 109960491778120) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 100061329932340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 1130491477332590612) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056381) (lf 127555698081814) (lf 2056381) (lf 2056381))) (node (node (lf 7527046286980775231620) (lf 918820090991247388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 8265042165009354391606) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1130511269750145062) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227941) (lf 7305766427282834440228) (lf 3227941) (lf 3227941))) (node (node (lf 10134659209) (lf 12482723892) (lf 10134659209) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 918839884214009920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603345245797105700) (lf 138004683096174) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3473755) (lf 127556503666756) (lf 3473755) (lf 3473755))) (node (node (lf 2214846487) (lf 16643981402) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 1117018059967332438) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407076245678) (lf 84671790792716) (lf 131407076245678) (lf 131407076245678)) (lf 1116978478555529244))) (node (node (node (lf 11074084997) (lf 126450683002891) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 109957203165236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263389532298) (lf 1130494776001740822) (lf 113263389532298) (lf 113263389532298)) (node (lf 3195139) (lf 6493992588950267789338) (lf 3195139) (lf 3195139))) (node (node (lf 1695903) (lf 837755299711893532) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 1035927976699183158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 50033349713947) (lf 138004279935018) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 12349390886) (lf 3178801) (lf 3178801))) (node (node (lf 14564139169) (lf 12214550582) (lf 14564139169) (lf 14564139169)) (node (lf 9224227824150619963546) (lf 8486529200181396406336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 61029808136231) (lf 82472499068936) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 118760007204926) (lf 3441003) (lf 3441003))) (node (node (lf 1318945) (lf 94565113954348) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1035951066711900256) (lf 14161600707) (lf 14161600707)) (node (lf 2056439) (lf 8781505939988143390732) (lf 2056439) (lf 2056439)) (lf 15436144742))) (node (node (node (lf 1630343) (lf 1026943869403299936) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 125351037190196) (lf 1417261) (lf 1417261)) (node (lf 129756131000460) (lf 1130507970409906202) (lf 129756131000460) (lf 129756131000460)) (node (lf 3195149) (lf 91270202834976) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 8412634117704157593628) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 8265006138411358617658) (lf 3691421747) (lf 3691421747)) (node (lf 123160269275294) (lf 16846143672) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244351) (lf 14899560490) (lf 3244351) (lf 3244351))) (node (node (lf 102815008792731) (lf 12885606464) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 8412724213885960978504) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904835899593) (lf 7305703361494888349704) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408249) (lf 1071978770393317446) (lf 3408249) (lf 3408249))) (node (node (lf 15100813457) (lf 8265006130714777223212) (lf 15100813457) (lf 15100813457)) (node (lf 15369576645) (lf 1130485978969063432) (lf 15369576645) (lf 15369576645)) (node (lf 8121147495) (lf 96766955749396) (lf 8121147495) (lf 8121147495)) (lf 9060401204)))) (node (node (node (node (lf 548899) (lf 102263910383674) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 94565114265644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 1130494775330652172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 141303956185273) (lf 6494001593950499291158) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 81000833945388945089052676) (lf 123155772080156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 7379562420672666271798) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564237461) (lf 1130494776941264932) (lf 14564237461) (lf 14564237461)) (node (lf 3162395) (lf 7305676355290286866468) (lf 3162395) (lf 3162395))) (node (node (lf 1220741) (lf 102266124582956) (lf 1220741) (lf 1220741)) (node (lf 101717107957927) (lf 1116994970223198266) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778806339) (lf 1130534361910591562) (lf 6778806339) (lf 6778806339)) (node (lf 3391821) (lf 14899609648) (lf 3391821) (lf 3391821))) (node (node (lf 88521223397525) (lf 13691076684) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421881) (lf 9150593979034708475980) (lf 106115691421881) (lf 106115691421881)) (node (lf 909419) (lf 8781623031379431981064) (lf 909419) (lf 909419)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 112156226453515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 100062672109620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044953874296258696) (lf 1130500273425743892) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 140754267504828) (lf 107762206408726) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1187979) (lf 1116978477548339228) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 918834385582129206) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956297288) (lf 16845684774) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3227943) (lf 118758262374436) (lf 3227943) (lf 3227943))) (node (node (lf 12416458903) (lf 704564) (lf 12416458903) (lf 12416458903)) (node (lf 16711688377) (lf 1026926274868330560) (lf 16711688377) (lf 16711688377)) (node (lf 130307497681093) (lf 6493884492663606050824) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408225) (lf 13557497930) (lf 3408225) (lf 3408225))) (node (node (lf 4228112407) (lf 136354475212896) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 1035951066443415642) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 24696963120) (lf 87970325725196) (lf 24696963120) (lf 24696963120)) (lf 1105972))) (node (node (node (lf 13221601413) (lf 123151745499147) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1117002666804314164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 1130507970141470742) (lf 51132458688581) (lf 51132458688581)) (node (lf 3285391) (lf 12349292570) (lf 3285391) (lf 3285391))) (node (node (lf 1140957193) (lf 864776896402423836) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 8486511180285328752694) (lf 4362477613) (lf 4362477613)) (node (lf 12765561280206010400794) (lf 1130514568956166192) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375413) (lf 108862791794726) (lf 3375413) (lf 3375413))) (node (node (lf 972878685320429716) (lf 12214681654) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12685107373) (lf 918844280918343752) (lf 12685107373) (lf 12685107373)) (node (lf 135805324288167) (lf 7969687068957837836296) (lf 135805324288167) (lf 135805324288167)) (node (lf 3285391) (lf 108864805060676) (lf 3285391) (lf 3285391))) (node (node (lf 10625612834976808796176) (lf 7379517379178834346028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 1117019159479009382) (lf 1613893) (lf 1613893)) (node (lf 2056419) (lf 14899314700) (lf 2056419) (lf 2056419)) (lf 16644104312))) (node (node (node (lf 9740205138888510980100) (lf 1117015861950873696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1026943867054456884) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 16845586458) (lf 7449731143) (lf 7449731143)) (node (lf 3162383) (lf 7305703374689027883040) (lf 3162383) (lf 3162383))) (node (node (lf 3422740499) (lf 85767947468828) (lf 3422740499) (lf 3422740499)) (node (lf 12550856883) (lf 9150449853951027707962) (lf 12550856883) (lf 12550856883)) (node (lf 193520556802136) (lf 1130514569895690302) (lf 193520556802136) (lf 193520556802136)) (node (lf 3408193) (lf 909828291610361904) (lf 3408193) (lf 3408193))) (node (node (lf 837756402579759242) (lf 126456722931776) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691405495) (lf 9150611991234194735176) (lf 106115691405495) (lf 106115691405495)) (node (lf 136355080093896) (lf 8781442887394336833544) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506553) (lf 14899937368) (lf 3506553) (lf 3506553))) (node (node (lf 2617548835) (lf 900814489514475564) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 1130496974085505032) (lf 13758931077) (lf 13758931077)) (node (lf 974935) (lf 108861583835156) (lf 974935) (lf 974935)) (lf 125353386082356)))) (node (node (node (node (lf 1204357) (lf 1008911876090232843) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 9150593961442522431532) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964745) (lf 1130511268005314572) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153058410315186360) (lf 7453277321781414592534) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 95118293049477) (lf 136349911810076) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 8265006136212335362102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14094467220) (lf 1130512369127571492) (lf 14094467220) (lf 14094467220)) (node (lf 3490077) (lf 7453277329477995986980) (lf 3490077) (lf 3490077))) (node (node (lf 10256777031044682629126) (lf 11543429164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 8412616123096857378880) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504023779) (lf 2056414) (lf 15504023779) (lf 15504023779)) (node (lf 3408215) (lf 1071978768916922416) (lf 3408215) (lf 3408215))) (node (node (lf 103914654638221) (lf 15301640278) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744825) (lf 123151745499222) (lf 141300197744825) (lf 141300197744825)) (node (lf 909391) (lf 6124994649384040972300) (lf 909391) (lf 909391)) (lf 85770967089180))) (node (node (node (lf 2483101701) (lf 1026932874287022156) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 900825483422728244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1130514567077117972) (lf 58829979639883) (lf 58829979639883)) (node (lf 25636552766) (lf 118757322850326) (lf 25636552766) (lf 25636552766))) (node (node (lf 1695889) (lf 7527091322972686172188) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 918834386655871030) (lf 12819243183) (lf 12819243183)) (node (lf 16711885001) (lf 1130534359494672422) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 127558248333348) (lf 3195179) (lf 3195179))) (node (node (lf 14564139159) (lf 15435874356) (lf 14564139159) (lf 14564139159)) (node (lf 34638576050203) (lf 1026926274868363328) (lf 34638576050203) (lf 34638576050203)) (node (lf 1062977070778040516) (lf 7305577260705321746440) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375461) (lf 15973417070) (lf 3375461) (lf 3375461))) (node (node (lf 14966595743) (lf 15435907174) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 125351439925338) (lf 4765294659) (lf 4765294659)) (node (lf 958547) (lf 7969759128750899150860) (lf 958547) (lf 958547)) (lf 12482723851))) (node (node (node (lf 1105927) (lf 126450683035659) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 1026932871938015284) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495245658989821964) (lf 138003608682518) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 3383707) (lf 118757591285786) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 9150449837458353291292) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 1026920777712959542) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869853) (lf 138003608895536) (lf 6241869853) (lf 6241869853)) (node (lf 3522869) (lf 15570616358) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 112162668904506) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 918844282260521032) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266394278) (lf 90169080578056) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457393) (lf 111063962566726) (lf 3457393) (lf 3457393))) (node (node (lf 10805829789) (lf 8412535047308448284716) (lf 10805829789) (lf 10805829789)) (node (lf 11953832472922519257092) (lf 138000118751274) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859763) (lf 999881590580625428) (lf 1859763) (lf 1859763)) (lf 900814492802809900))) (node (node (node (lf 106507) (lf 1117019160485757030) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 1117018059967332404) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 1130493677161185312) (lf 14966972615) (lf 14966972615)) (node (lf 3293455) (lf 7305766425083811184672) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 1035913683048022044) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 8265060181606887161914) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401323098144) (lf 138004280098878) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3547567) (lf 127555698294832) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 13422477384) (lf 18143888236565) (lf 18143888236565)) (node (lf 7084410014100092207262) (lf 1008918473160179788) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61030076604459) (lf 104462731952136) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375485) (lf 15973728366) (lf 3375485) (lf 3375485))) (node (node (lf 6644097059) (lf 918828888023990316) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 1130512367248523272) (lf 1630279) (lf 1630279)) (node (lf 16712130791) (lf 14899380244) (lf 16712130791) (lf 16712130791)) (lf 900819990092513334)))) (node (node (node (node (lf 1204359) (lf 918844284475113544) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 1116987273641803820) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 138003608600588) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056379) (lf 8781442895090918227990) (lf 2056379) (lf 2056379))) (node (node (lf 6346382602072256233604) (lf 774704904928591900) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 9150449851752004452406) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419557713788998) (lf 1130496976098770982) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3244321) (lf 1044931881579446308) (lf 3244321) (lf 3244321))) (node (node (lf 12282159251) (lf 126455380754476) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 918839883140268096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 122060287156312) (lf 15504007331) (lf 15504007331)) (node (lf 3342681) (lf 122058542874686) (lf 3342681) (lf 3342681))) (node (node (lf 846763051944411276) (lf 15033172058) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 1035951066443415638) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449960527) (lf 6272586616372495335436) (lf 7449960527) (lf 7449960527)) (lf 85767946993675))) (node (node (node (lf 4630618117) (lf 123151745466379) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 1026926274868150324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 1130534358286712852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248821441) (lf 1071978767172091926) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302663) (lf 7084387479601361141788) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1026920777310191670) (lf 16040452267) (lf 16040452267)) (node (lf 15101272265) (lf 1130512369530224682) (lf 15101272265) (lf 15101272265)) (node (lf 3391789) (lf 1044931881713664038) (lf 3391789) (lf 3391789))) (node (node (lf 14563844233) (lf 105565330604086) (lf 14563844233) (lf 14563844233)) (node (lf 1414162721943142426) (lf 8412724209487914467392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1062977070777794724) (lf 6493929528659879837704) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3539301) (lf 130857454469230) (lf 3539301) (lf 3539301))) (node (node (lf 12819095703) (lf 94563771777068) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 136347495776346) (lf 13624713411) (lf 13624713411)) (node (lf 811091) (lf 8781442889593360089100) (lf 811091) (lf 811091)) (lf 13422878792))) (node (node (node (lf 581639) (lf 136347495645191) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 125351037157428) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756131049668) (lf 1130494776270176282) (lf 129756131049668) (lf 129756131049668)) (node (lf 3260681) (lf 7305649331493499338784) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 9150485866255372320796) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 7379562422871689527354) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15034212558) (lf 138002266783818) (lf 15034212558) (lf 15034212558)) (node (lf 3391803) (lf 7305703380186586021930) (lf 3391803) (lf 3391803))) (node (node (lf 85231410240267290920763402) (lf 126456320278586) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592315) (lf 1008916274136957000) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 93467615510536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391859) (lf 15570878534) (lf 3391859) (lf 3391859))) (node (node (lf 10805813393) (lf 837764095804915756) (lf 10805813393) (lf 10805813393)) (node (lf 13758931139) (lf 2056309) (lf 13758931139) (lf 13758931139)) (node (lf 958565) (lf 87970862596116) (lf 958565) (lf 958565)) (lf 100064618266676))) (node (node (node (lf 1155211) (lf 94568469331996) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 7527109351664846848054) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 138001058627616) (lf 6107619411) (lf 6107619411)) (node (lf 3227925) (lf 999907979665391648) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 1008892085552283676) (lf 1220629) (lf 1220629)) (node (lf 1387172460461588500) (lf 102260621885498) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 140752589668568) (lf 138003609059396) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227975) (lf 1044939578966261808) (lf 3227975) (lf 3227975))) (node (node (lf 18143888187405) (lf 126457259802696) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 1008918473160212556) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1630363545428901930) (lf 999907978054778888) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473789)) (node (node (lf 11476967587) (lf 94564040491052) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 138003608567816) (lf 56630687899719) (lf 56630687899719)) (node (lf 2039929) (lf 84672461881366) (lf 2039929) (lf 2039929)) (lf 1116992772206690358))))) (node (node (node (node (node (lf 286731) (lf 102263910252602) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 1008900880974168108) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1130488178260787212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141303956299961) (lf 7010501420816051503126) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 42334217707533) (lf 112160655638556) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 8486340043499488362550) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564352197) (lf 16845635616) (lf 14564352197) (lf 14564352197)) (node (lf 3277079) (lf 999917875270189088) (lf 3277079) (lf 3277079))) (node (node (lf 10537312403) (lf 1116978477548781596) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 102261695660090) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 1130534361642156102) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 8781541988576371720240) (lf 3244363) (lf 3244363))) (node (node (lf 10478164982626875817996) (lf 123158993305676) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028256) (lf 8412724216084984234060) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307430383788) (lf 15570370568) (lf 130307430383788) (lf 130307430383788)) (lf 3408255))) (node (node (node (lf 1335443) (lf 1117002667811340360) (lf 1335443) (lf 1335443)) (node (lf 125355869642884) (lf 100061598367796) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107668906121) (lf 1130493676355878932) (lf 128107668906121) (lf 128107668906121)) (node (lf 2105581) (lf 7305766419586253045782) (lf 2105581) (lf 2105581))) (node (node (lf 385055) (lf 85767947190300) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 8412616117599299239990) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 1130512369261789222) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309861) (lf 104464611000356) (lf 3309861) (lf 3309861))) (node (node (lf 12416376981) (lf 12885426228) (lf 12416376981) (lf 12416376981)) (node (lf 12953526455) (lf 9150503900445091135552) (lf 12953526455) (lf 12953526455)) (node (lf 13134604253569890156580) (lf 5534653800828964536328) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490139) (lf 13289062470) (lf 3490139) (lf 3490139))) (node (node (lf 4228128799) (lf 125359358771296) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 126450951569494) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407076245678) (lf 999883789067042828) (lf 131407076245678) (lf 131407076245678)) (lf 1116978477548142603))) (node (node (node (lf 13221568645) (lf 7114244107) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1008916274136809524) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 1130496975025029142) (lf 112163810721930) (lf 112163810721930)) (node (lf 3219847) (lf 7010501423015074758682) (lf 3219847) (lf 3219847))) (node (node (lf 1695919) (lf 9150422815860589019164) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 100062672404534) (lf 1450033) (lf 1450033)) (node (lf 1558296054712647754) (lf 1130534359763107882) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3244337) (lf 127555698212902) (lf 3244337) (lf 3244337))) (node (node (lf 14564139145) (lf 123157516910646) (lf 14564139145) (lf 14564139145)) (node (lf 9224218816401005428890) (lf 1026926275271098432) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400242012121219142) (lf 8781325793804024987656) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457387) (lf 14899724350) (lf 3457387) (lf 3457387))) (node (node (lf 53330676293663) (lf 1116987273641361452) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 9150621011627589025888) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 108861046964236) (lf 2023651) (lf 2023651)) (lf 15435874315))) (node (node (node (lf 1122313) (lf 1026943869671735392) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 126450683035700) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1130511268944838682) (lf 1695823) (lf 1695823)) (node (lf 3244301) (lf 7305676353091263610912) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 8486421093999130017820) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 8412580091001303466042) (lf 3959857203) (lf 3959857203)) (node (lf 14966964382) (lf 138004682702958) (lf 14966964382) (lf 14966964382)) (node (lf 3277119) (lf 855785096081817648) (lf 3277119) (lf 3277119))) (node (node (lf 102814874558611) (lf 12885639232) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 1008916274808094792) (lf 4228341815) (lf 4228341815)) (node (lf 1117020816129425608) (lf 96766150443016) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424633) (lf 14899822666) (lf 3424633) (lf 3424633))) (node (node (lf 15101075617) (lf 864785693569187884) (lf 15101075617) (lf 15101075617)) (node (lf 13490495621) (lf 1130491476527284232) (lf 13490495621) (lf 13490495621)) (node (lf 8121147479) (lf 1044931880505704468) (lf 8121147479) (lf 8121147479)) (lf 9060433972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994971229945914) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1116987273641672748) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1130496974353940492) (lf 1646665) (lf 1646665)) (node (lf 141303956054201) (lf 91269531746326) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 81000834017446539126980612) (lf 125354795368476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 7527136373262611120182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14497235140) (lf 1130496975964553252) (lf 14497235140) (lf 14497235140)) (node (lf 3195163) (lf 7969759141945038684196) (lf 3195163) (lf 3195163))) (node (node (lf 10537312389) (lf 105564659515436) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 7527172407557188288576) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 14496473176) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 15570698288) (lf 3457357) (lf 3457357))) (node (node (lf 88521223397517) (lf 136353133035596) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 8486529206778466173004) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449960527) (lf 1071978766232567816) (lf 7449960527) (lf 7449960527)) (lf 3539327))) (node (node (node (lf 1089541) (lf 112159514902604) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1116992771199516724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044953874296242312) (lf 1130507970007253012) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986864191) (lf 108861718052886) (lf 7986864191) (lf 7986864191))) (node (node (lf 1187975) (lf 6863008536317934354460) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 8265060179407863906358) (lf 7449600047) (lf 7449600047)) (node (lf 15101272265) (lf 1130522264866586662) (lf 15101272265) (lf 15101272265)) (node (lf 3260711) (lf 14899511332) (lf 3260711) (lf 3260711))) (node (node (lf 14563942551) (lf 737332) (lf 14563942551) (lf 14563942551)) (node (lf 136352328261814) (lf 105560230510656) (lf 136352328261814) (lf 136352328261814)) (node (lf 130307766132933) (lf 7305541231908302716936) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440993) (lf 14497022040) (lf 3440993) (lf 3440993))) (node (node (lf 10805829787) (lf 126459138850916) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933327044768) (lf 123152416637018) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 3014704) (lf 7969732107153134878732) (lf 3014704) (lf 3014704)) (lf 1138740))) (node (node (node (lf 11074183301) (lf 123154631229530) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 112155958018100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 1130512368188047382) (lf 42336231399437) (lf 42336231399437)) (node (lf 3318163) (lf 999903581216161818) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 8265006121918684200988) (lf 2214731789) (lf 2214731789)) (node (lf 4362477585) (lf 1008906379203444790) (lf 4362477585) (lf 4362477585)) (node (lf 1558295504352788506) (lf 11812118576) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 999907980068044838) (lf 3391797) (lf 3391797))) (node (node (lf 972878684649324680) (lf 136351656640566) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685107357) (lf 918844281186779208) (lf 12685107357) (lf 12685107357)) (node (lf 128108608413863) (lf 87970057289736) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375473) (lf 118760409858116) (lf 3375473) (lf 3375473))) (node (node (lf 10625756950164884652048) (lf 819749695953223724) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336097181763) (lf 137998105485324) (lf 42336097181763) (lf 42336097181763)) (node (lf 2056403) (lf 999917873928011788) (lf 2056403) (lf 2056403)) (lf 16643981323))) (node (node (node (lf 1188989884648439812) (lf 1117015860944044043) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1351106279510458404) (lf 123152416636980) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 138003608715290) (lf 13893198023) (lf 13893198023)) (node (lf 3211535) (lf 96767761055776) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 85769021210652) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8486403096093294919738) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401323098144) (lf 16845881406) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3440961) (lf 12349472816) (lf 3440961) (lf 3440961))) (node (node (lf 837755303000948874) (lf 12885770304) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691372703) (lf 1035937872572366920) (lf 106115691372703) (lf 106115691372703)) (node (lf 136355080077512) (lf 855785093397463048) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539321) (lf 15571026008) (lf 3539321) (lf 3539321))) (node (node (lf 2885984291) (lf 900814490588217388) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1130500272620437512) (lf 125907840311429) (lf 125907840311429)) (node (lf 974903) (lf 999907978860085268) (lf 974903) (lf 974903)) (lf 126452897726516)))) (node (node (node (node (lf 1335429) (lf 105560230330375) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 1026915280154820652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 1130512367516958732) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153058410315055288) (lf 96767089967126) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 112710479093893) (lf 6715389547731715719196) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 8412580088802280210486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14497120404) (lf 1130514568150859812) (lf 14497120404) (lf 14497120404)) (node (lf 3522845) (lf 96768029491236) (lf 3522845) (lf 3522845))) (node (node (lf 10256777044238822162438) (lf 11543461932) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 900825485704495168) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 2056424) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 891817192172601406) (lf 3424599) (lf 3424599))) (node (node (lf 720662262378037388) (lf 15435874390) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 125351037190230) (lf 106115691323553) (lf 106115691323553)) (node (lf 909359) (lf 6272568601973985820684) (lf 909359) (lf 909359)) (lf 900805696709787676))) (node (node (node (lf 4630585349) (lf 112157300195339) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360931) (lf 105558888153140) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979607107) (lf 9933070356) (lf 58829979607107) (lf 58829979607107)) (node (lf 25636487230) (lf 14899396630) (lf 25636487230) (lf 25636487230))) (node (node (lf 1302667) (lf 819740900128636956) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 9150503894947532996662) (lf 16040468655) (lf 16040468655)) (node (lf 1777865) (lf 1130500274902138922) (lf 1777865) (lf 1777865)) (node (lf 3244331) (lf 93469628776486) (lf 3244331) (lf 3244331))) (node (node (lf 10805747849) (lf 868404) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814629418) (lf 1035933474257322048) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1062977070778040484) (lf 81372987424776) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391845) (lf 122060287705176) (lf 3391845) (lf 3391845))) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1117018059967332442) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 999892585160196108) (lf 974947) (lf 974947)) (lf 12886007872))) (node (node (node (lf 73735) (lf 9060565082) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 1117004865827602484) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871749) (lf 1130534358420930582) (lf 130305886871749) (lf 130305886871749)) (node (lf 3178761) (lf 14899429402) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 7527172387765978988572) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 9150611981338590085174) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321741) (lf 1130534360165761072) (lf 6510321741) (lf 6510321741)) (node (lf 3359031) (lf 130853024677926) (lf 3359031) (lf 3359031))) (node (node (lf 32437539397651) (lf 12482986042) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 9150503904843137646664) (lf 1564735) (lf 1564735)) (node (lf 8781695141208057757862) (lf 6494001586253917896712) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3482023) (lf 999910181238816838) (lf 3482023) (lf 3482023))) (node (node (lf 123705863954589) (lf 819749697295401004) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940559313576148996) (lf 138000521404464) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1728691) (lf 6051225691885624573972) (lf 1728691) (lf 1728691)) (lf 94563771711499))) (node (node (node (lf 221195) (lf 136347495776263) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 136347495776308) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1130494776672829472) (lf 16040714439) (lf 16040714439)) (node (lf 3326223) (lf 104464342564896) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 85769021243420) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 8412634134196832010298) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025179297) (lf 1130534361105285182) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195205) (lf 1071957878195994672) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236557) (lf 13422510152) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327662) (lf 1026932871938097228) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 58830516477995) (lf 8781505937789120135176) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391869) (lf 15973810286) (lf 3391869) (lf 3391869))) (node (node (lf 3422904355) (lf 8265060173910305767468) (lf 3422904355) (lf 3422904355)) (node (lf 47833655337027) (lf 1130514566271811592) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712130743) (lf 15570468884) (lf 16712130743) (lf 16712130743)) (lf 100064618528822)))) (node (node (node (node (lf 1335431) (lf 109960223178824) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 864791188308672564) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 1130534357749841932) (lf 119310502125705) (lf 119310502125705)) (node (lf 25502318684) (lf 855785094336987158) (lf 25502318684) (lf 25502318684))) (node (node (lf 7526974222789667537028) (lf 819740897712701468) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 7527172402059630149686) (lf 3288719399) (lf 3288719399)) (node (lf 12618104419557713788950) (lf 1130500274633703462) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3277089) (lf 12349374500) (lf 3277089) (lf 3277089))) (node (node (lf 12282224791) (lf 11543593004) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 8265060184905422045248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 16846225630) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 127556101013566) (lf 3359067) (lf 3359067))) (node (node (lf 846764701413179532) (lf 15301640282) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557105825) (lf 123152416637014) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040902862) (lf 828747003226963980) (lf 16040902862) (lf 16040902862)) (lf 1026906486007955484))) (node (node (node (lf 4630814725) (lf 123154631229526) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 105560230330420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1130488178931875862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303889002688) (lf 6051252716781923729434) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1433735) (lf 7527109337371195686940) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1116992771199778870) (lf 12819226791) (lf 12819226791)) (node (lf 16711950553) (lf 1130514568553513002) (lf 16711950553) (lf 16711950553)) (node (lf 3440941) (lf 8781442903887011250214) (lf 3440941) (lf 3440941))) (node (node (lf 14564139157) (lf 109963377180726) (lf 14564139157) (lf 14564139157)) (node (lf 105015911211163) (lf 8486511185782886891584) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 7010438362724686807048) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 107764890763326) (lf 3457383) (lf 3457383))) (node (node (lf 14966579351) (lf 94564040212524) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 8486529217773582450784) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059)) (lf 13691314252))) (node (node (node (lf 1122439) (lf 136348502523994) (lf 1122439) (lf 1122439)) (node (lf 837765199746654346) (lf 7114244148) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112713499443340) (lf 1130496975293464602) (lf 112713499443340) (lf 112713499443340)) (node (lf 3293449) (lf 90170691190816) (lf 3293449) (lf 3293449))) (node (node (lf 10805715081) (lf 918820091662532636) (lf 10805715081) (lf 10805715081)) (node (lf 105564995960976) (lf 7527136375461634375738) (lf 105564995960976) (lf 105564995960976)) (node (lf 123160269275294) (lf 1507445) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 7969786166841337839658) (lf 3440955) (lf 3440955))) (node (node (lf 85232590831888008332066826) (lf 12483117114) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592311) (lf 1026930672914874440) (lf 4362592311) (lf 4362592311)) (node (lf 136904835916005) (lf 7969759126551875895304) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424627) (lf 130855172161606) (lf 3424627) (lf 3424627))) (node (node (lf 12953329821) (lf 9150422824656682041388) (lf 12953329821) (lf 12953329821)) (node (lf 15369543875) (lf 16846143605) (lf 15369543875) (lf 15369543875)) (node (lf 958517) (lf 6493992585651732906004) (lf 958517) (lf 958517)) (lf 102263641554996))) (node (node (node (lf 1269899) (lf 10469408796) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 837769592020877366) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 1130507970812559392) (lf 6107586627) (lf 6107586627)) (node (lf 3293461) (lf 1044943975939096608) (lf 3293461) (lf 3293461))) (node (node (lf 29139004465171) (lf 9150593952646429409308) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 1116994970223034426) (lf 1499191) (lf 1499191)) (node (lf 123709958062240) (lf 1130514570432561222) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293511) (lf 7305793455477668479024) (lf 3293511) (lf 3293511))) (node (node (lf 51129505521685) (lf 13422641224) (lf 51129505521685) (lf 51129505521685)) (node (lf 860289795624386718) (lf 1026932871938129996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1630361895557480490) (lf 111059801817096) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506557)) (node (node (lf 12013838499) (lf 1008900880974135340) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 138004279656456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1693419988264583256) (lf 999883789738131478) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 900822189384204346))))))
set_option maxRecDepth 524288 in
private def p31345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8c5fa50cf80b6433a871c0d721c631da873c17303994396235846d19523f8c653411b80b202ac84e811aa1c703540a08beaa1c3139c65850df85ee3ffc19c50dd8f0a1b6a86dcfe31a01436606b80d517cd435e2ef82f7201e180286ac1a503523162869c267181543462c98ad8a19f00cc034505d8c3a17442e281b320ba0c841bf50cd9952151467f46658ee61992865c2ff20853e9e2e1861f1f4e1d6a864d0230c69431e2ed9023202143167c88734a187340480d8d14a0a3170c8288734a183012c04e50bf80f2016c0f890ab049a1aac3b986b4a137426c35650bd83c60ec285dc05b215542e633687710cc542de03e8041013942d630e858d16154266312812b024a066237fc6250082010c0ce464f88d611b467f46438d521ac4321864f0cae1bfc84c50b38ce202aa84cd09900d942c605583ff0ce21d8437e50af80b6017465350ad83d6098a855c1f1045d42a60138262a14f0aec13150a5a0f631ea845c46b08da33347f18ccaa07f01fc81f50899fc6340a4aec0eb0c99191e32a895d0c8e3382827c0690002044a323d075209e0afc031861d061e41741bf823d016e03140d081c1005607ac0fd84492112335402c8cc31a16191c13382691815257615f806312ba07ec84550a383823392326c64d015542863b08684a13f16344b7509d8d0a426e3b086708c9b193433946cb8c9e1b2a84cc00507fd425e2ba8c50a12b01dc03c8c5ea12701f40c99036a1231dc4340508f80d24236055903ba076195a4aec2bf12ba018c845cce1061e08f2323c2a900f211ac2ba824d0d6a191c33780ab01ae3222844c1c1037a31524aec6250c460afc03e908905221954845830f04764234847895d1971423e2c989b492bb1874124859912b9423648f85991239422e01582bf00fa422430e837f018a070422486250c460a446618d0b0aea247c64d826719a9422630e820304c5421e30e8391061e0dda842c425084e123a841c6af0c9b19343438112a1030a7c02d861d015640f433883810c960ddc35682ff045941fe1c082ff06ed415682a86a8a0fb06a4089507b831e418283cc7710d5141de3b9868ea0eb1894311861d052a0a6404082bb20e141ce14c907183fa098a837c47109cd1bee3b886faa0db1a3c835c7730cdd41a60d9861d056a0e5c1bd502d8c4a188430e902ca0cf1aa43b88698a0cb18741bd80c90702119c831c1cd015640ec34c50618c3a417e03f816ca07340e40bb807d183d417630e81b307260dea82dc1b9203d4166343874d0d5d415e08980690d0241563b88656a0a71dcc33d50518f0a1d6a827c61d044f02041134dfb810637ea826c64f0d61412e3c390498ef21d0a823c6b10156193c33a503f8c3a40fa113c2bb04bd08861108017044d411603f903ea08707c4116504189ce348a81fc0f302e140f616880ab0d8a40ee3b8866ca07305cc0ba8177187a307c81bc049013940d66838fe31a1940ce05880b306fd40c60fd823ca05f1e2c3aac5ab0ca7194c3aa502d816603841d8837aa057178c3198f939f2617fa814c06507761022813c0190056087a32ac3570b521d3c32a87830c6d409631990238f0619543bac7750c3d40861f2848ea03f187480ec07f02e1406e23a84e69f2b178c7ca43798656185a1bbc37901860dda80cc4a91fd53ffe7ff86da840f081410385d8a02f12d480ac5630c25404e0498464a023178c31a4ffb9ff61b6a807c7650d9f1de4367500d87c2123a328c7670ca21bbc1c250078c3e13c48038776a01717dc31d83290c2d40262f786348daf1e1436b50078ef21cb2802c1dd2007042c0cc46d18da20e1c32886eea0031e0c7ffc7850d993ff617c8fd18c3e3f443684f5f8b260ff47af4f6389460ff47b1475f8ebe170a38fc7850e3d3fee3c287629ff3078c28243098ca21b6418447138f0a1c4a7fbc61d06860d14179825c9feb1da4368425b8576096a7f9c2b904b93fc62c083eb08b93fbe25886390c253fb631885a90f061e143a74feb8bfe3fa6276872f8ece1da43974fe783fe07f47ef4fe586863f7c04081fd057609727f1c08308de0f0c2244fe18c72186a1a3c61d069a0d1a7efc61d068d3f7605880b509bd3f6e1a8862c9fb301942024fd78e9a1a1a7eac5dd0a523f4e30f87391fa31da43bd420183fe08042ec4fcf80ca11bc2024dfb88e211226f7c0650c2617d42064dd59bf6375424c8dee9f9b06d426f4fcb8bea18627e4c0af017a07a27e3c4bb0c353f1616f8fc3818607a27e0c56f0ad617d430b86210bb13efe02f80e100e53ef602f8fbb884a01ca7dcc0e307420b7a7dbc2b70b49138631e862c89bb138406284dc9f6b187c1c287770ef21bb27d9c5850b9e3ec61aa862c9f5f0d4c3164fad89a610cc7d5c4c71f53187c38f8fa78f0a1dd27d2c2bd04bd3e8e219857c9f43176c30085251f3f1d9439bc7790e6d3e7630f86c10eae1df27cdc5850c593e66269843309993e5e26884c89f2b18043198f938ec63e463c287829f1f18e41958f8d897e185a7c5c0f902d5180e2ed85e90c053e262418485005916462c7859101553e1e16685ae9f0b0bac1ac83369f07080c15c82449f0313447bfc47d098d3df67be84a5094e2c4a7becb1109522caa7bdcf7b154212a455d4f7b894a129c5524f7996622d0c2518b1884df0b3413745ff8bb617fa20cc3fd0831) (ReplayFast.packedGroup 6 0x34c3e581a100ae32446128c5d00ee45dc34086870ee21d3432b867321f602ac8c78c8d235300d4034518f81a602c405b805700d200bc0188c0d2182027464f827f221d4616018918ea1f732c40e08ca30706461464f4c258f96068405880c3234e309416f8c60984b06848d38c2501a6015c8bb86810ee2195c8b490fb1821469e069829f20ad463e0bb808a992332b431281c50f96066c612c057034230948bb86810ee2195c343874d0d5e034c0d080c50186015c82b8069053e0a941568003006a324411891870a7e169c6634c2581a61f2c0d080c320ae0a7c1528c61230e317a3e5c1bb0f963094658513d854e0a746644c25a2a2309489e81af037606e40d080b1018602dc02b861d19e6322466180d300f20a9c8d380ab0cda19c43b887610cc61a64342918f02260e041c180e50002039c66a816f18760b5c0b9911904ca022c60e51a7837603140618d1f1a163f8c681846d0b46348a68fc0c5018611a42358d031a4615462a885a6984b06ec17f87cb19624544661815502da031406180bd016e08f468f802b184a11248d2cd23234715d468551a1806200cc60691191851467e1578cc6a063030c05e90309a0b15446128d04a33b104c1ff519b8a7e08fa8c8c38105bd309606280c30a96169a3e5d13d035e019c61287cb01a6436463d47cba32206843e590ad8556415a841c0c3016e1874821822d215a31e282bc057209e1cac358822d0012000c82b4c25a32206ec0d080c3016e015c30e87cb05563094827872b0d62410c11690ad1985413e02b865f0d12413a612c7cb055646440d781a10186015c06980cd181244648c38c2518f2039c8419042a137426c11951998c3a0d745405197990a3f8c641518f834202dc02b861d02260734072918ea323464489e51958702464e13282d6a3230c0c3e5518f82e605ba3e5c1b90f95463666483031891447630e82b5223941c654d8aeaa0d7003c055906b0c891aee39586ba992318746488cb7010241c28c5d18b18e545ee0fe917aa3170cd466346f98ec21be28c4c1fd05291c063748700a30f01f430e827b04bd461623390e5196a460e15b85a2a17342e40555181809609fc0fe821ea2ff19bc055506d866a02ac836815ca1fb187487e811300fe03940b7517d996e0cd46645151810245428bdc61d010209dc13050eda1da0732613c33502b9300e0188033184e300c8608c2ca2f343ac333517781d6044a8bac335049545ce268917188fa13228abc0e322ad45b630e916ca2df018c89c516d83720ad41bd5157a07e17442e2906922ae0c928b5c5a319ad45a60619160a2cf01e41255143a28602aa88ac5db2229459615a8290a2c70d741c251518c3a4542885d03f0ba217140a4910b063d42863c386dd8ef21b7234ec05701a606940e6811321421a7235cc74d0d71458605882dea2bf18848aec50509b9456e07182dea2b31cac335515785660b7a80cc5e32031430603e80dd050a43028aad06918c1454e0f38504a2a3080c15c8262a29f13a426e513da07e44f28a6c2b30479452e30091498c3e1d943bc8776a28f0fac29d503b815640ec0355145802a01040cf816ea2871d3433951418c4a188409b813b075544fe2598490a27b06ec62a513b8b46315a89cc2b3206144c630e839106ed1e0e3c18762a22b178c30047cb837633ca390c7870db71de439043938abe14da0b6c61d222a257c0b6896f06ba07141c391310dd905b688a86db02da31941c98c6282db44543e5861d035e077c0b646db8db6044430e895f0ba217141ab8367129a0c9c18f47678ed21d9a89ac67501551b6e49b9115227204b430e895f05ce177c36d913905f203f417b820f222a189431185cf187e06bc83d8c05092244d41d08c49053209b448f5135894218744af89a312de0d7489a89988db744e430e895f05ce1b343c286db06720d744b79117064e253288ac61d12be1894310911506ae0d741b3896f129a0c9c1d55139989644de81f8c62a26b17b423e849f0c6a1c6638c87330f19445630e895f133217b431a87870ef21b7488a51318ef21b7489851338bbe0b9c17c51318c3a44544af512f889233b2894c26319752a6e1c0861d153644a2896c61d15362baa895c39118c52a6e1b3835d153544a61af8a88a24f42ac892c53f0b3d448e2f68634a2430b9c17b511f99da11ac67b511b80fe187488d511d83720dfa88dc26104be009c061901ea07f06dc81f511980fe1874078819102dd445e17583670671424e06d9092a22b0ce417389368f071e143c19010a1e343c432a511398be15d4635502d8162037c816511188f23452887c29d053e3272884d10906fd42de06c90b6a21b0b0c2d1510b81e2416a81bc0b1016e40da603d10b221a300c0ba8c06a21b05f40bb8c22a217309462c8179181143fe0a390fea1bf177c86f5109818a168a883cc85034a314286fc2e721bd435686a8c3f03463102882c1a118f2068c0d28c5f207e311a881c58d0ca944060a385cf21ff04ec24850fd822603ac0738c22a1df0934055906b0d691ace3b886b2a1a743bc8698c0ea1f700c403450f9997e3f8c65e464b80b60a8c05586710c961ab42c990aaa1ef16344da508181020aec30e825f04c609940f59080a1eb07c42a28234a1e7044c62350f18b1a247a877c26d04d2323a876c69d21d71d8432d50e997ee)) (q (ReplayFast.packedGroup 6 0x3222616d08719c91b1e1b286c7185a191c6644c2d8d8e03140618c2d211645aa63dc1f903ee3e9a21bc2a7066a002c0068163086e0942616c7cb06ca454484a86c7196e0a9c0d08057015619c43b086850f961b1c630836522a232dc19a81a100ae18943118c8118f633540df8c4901d6044c61282ff02e605d40bb8c2d182240c41489036990306d466a46c7818a030c2d186c68dcb11ac82346c78dca1b1c64581b51a451b1e02b87cb06ca1b9432391510d5e33d484a81a1225e45642ba9047015619c43b086fd208e031405b80570b321b1c0da8c851fc6112464183b3077a0ffc2098c808d8f031405b80571a163f8c2248d0307660ef43634305860a0c047d3512f82da44bc8accc79227706d4661512f866a33f2823d19708da06d4823509f9fc6342a67ec61d12bd33d68d88cf298cb0d948a88cbb0f96425406280b700ae00d40f7800f049a0ecc2ba912e8dcb0d948a880c5018602dc31286210c4607142d18647075a1abc84f86e5070633dc65d8cd919ea319401581fb08920a446768575123d31961b287cb18ca454484a81a1018602f402b823f047a153c17f831519d63134236895c8dcb0d9406280c30b46191c3108625038a0eb484f91510d5e1f2c311861d22b244ec6398cc719fa0a440fd836522a21f2c8c58c730342030c05e8057047a339c17f831506d6315c8bf86e4a2771f2c1b29151212a068402b913aa2b31f2c1b29151212a068402b8cf72277165481e509f818a030c2d182cd2276427c67b513b859a18744a882cd018a030c2d187cb06ca454484f918a8c9f193c68384691a1943ee67981bf1899422633680aa99fb0e0c19a89da8d5f44f41508cba86cb031406185a306c9164684a8c5f03e2166a1b2c365037a164433ac675055a0abc6514675996a0aac67b45918b22348c33a8365037a16443e58cb119e631bc3578cc3066a33f4235846d208f42246854cfd8d5e330c0f887cb18de01dc0d080c5016e015c055866f0ce21dcc3b086b50dfa09442ba8d0b1fc6112468183b3077a1514363d19d19f91abe3e58c6f00ee068406280c3017a02dc02b861d04c600ac0f581fd0892326c685803508d6166c055853f0a8a19b468187710cae46b233ac365036216440698c8886cb16441b28c548b37411c117459186ca06fc62281c1189a06d462085d10b8a0c9406280c30b222a6c606913b0d8e1f2c61f80770556034c0d080570b361ac43958675015610d423690db18a1166e155835f045916461b281bf188a1b1c3e58c3f00ee070462682ab036a310406985d10b8a0c940d080c50186015c2c8822f0a7e166c2d38c4918ae15146278fe318a211ac055866d0cde1dc43b986630d6a1abc62383350aea09422cdc6c70f9630fc03b8c4d0342189431082c7075a44b43648c570b3646ba363c0c3016e18740f581f104c6311a2c8c05706ca06fc0e08c4d0f9630fc0da8c4101a601dc2e885c5064a068406280c30c4a1884358872b0cea1b1c1d6912d0b2244ea363c1bf06ca06d462080d30f9630fc03b8c450382313415581a100ae1ac4395867501561ab43b086b70cd6031406186af188e07c419a82510b3a44ea357c7cb037e30fc03b81b51882034c06180b70c3a097c8c38265230a30121b2c5d10b8a04441b286c7233246a41ab832521f646cc3578303022245628cbc46b08da465a8acc3570f9618740e18ce519aa0e84549915914f146ce1b286c7233246a418181110ba217141ab832521f6015c06a86c90d5e46cc69146af8d5e43ea8d9c077055618748d98cc3066a24ea8d9c1a1018a030c05b861d04c6097c0158265089240f42358d0aa1f71f2c87d51af855a015c06a80ab0ce21d843568593045d46a6061811106ca46c48d4519986ca46648d791b1836a070463f51af818604441b29199235146b620391ab881e01b23aec7790eba170a8d4ccf320ba32228ccc6c7022217442e2835706060c948cc515980ee0aac06180b700ae187419a815b1986098c12f918703d6099460e822d019a00c404591590d61466630e908386ba24ea357c3030556068402b81b522ee1a1c3a686af2105463e132824aa2ff1d843429176a1f731bc0da8c58a15b0d7c53f4c0d86be4662549c61d15260d9c57146c786ca31dc0da8cb086cb0d940e08d148d03099481b466980ae46a21b2ccef0cd20d940d080d3215919a61b281c502221f2c0e1868101a60684061805718ba328c07591770cd21a743428c0d02e605d43b08c290dca40dc3638c9d054e439619a836a86cb071408887cb038617442e283250d02034c02b90fb18ba328c3348c0d06ca05cc8728ca30c4a18841d6912d0d92163465a46c9818a030c2d146c784ca015c8c3827f193e3234150803505a201a487586c686cb19a460687cb18ba1a0406981a1018602dc30e81cd184a1a7c1b283350e9a3274364825f230e09941688c9e8cd31f2c62e80770d02034c0d080c3016e18740bb81cd184a1a7c19a874d193a19a412f82650062022a872c0770342031406191872182327464682a7066a07bc6128175185240dc132824b0b461ad465a877321ca45fa612c0eb00ee1a6c0ae46818c3a0e0434082ff06ee43ec6125129818602dc30e81eb03e244a287dc30319dd01c602b80708d371a3c3b9869b1923453c0e74c258702187434082ff06ee0d7c65146818702) (ReplayFast.packedGroup 6 0x2f8467b9035153615dc1824c0b98423014860919a8d0305cc641817502ee30cc60b90c1206e463c64a45a78f960d948a890950342015c05586710ec21a140ab80c3017a32f4623917705fe090c2a78cc486d7055c1b280c5018634142d341c382ae1f2c1b29151212a068402b861d19861bf434081c30caa0aa4055866d0ce21dc43b086990d0a0dac62a8c7519110dae3e5836522a242540ab86fd0342015c66186810386195415480ab0cde1dcc35a817302b60dac681468186ca055c37e915119861f2c84a81a100ae06f46798335054e02ac340866f0ee61a3c35a86c902ba00241288d031a46300e7f191a28dfb340c68f909e8d0305cc1b2915102ae330c0de8cf3054e0cd43e590950342015c055866f0ee61ad43648d031a460dae6448fe302ea05dc6858c3b183a15d481b8265049d055e3e5836522a242540d080570d9233240ab8c7318be1a0415480aa82af0dac364836522a2187460181570dfa2c1c60581c1197633dc60a857519d9302e60181570c3a1bf45838c310f96440c0e146fd9806055c618836b03421bf460581c1236230946264c0b980630c466487cb06ca454484a81a100ae319460580aa98cb1bf46018c648dfb300c0ac86fc98070dac601415782ae30c41b58cc90d921f2c1b29151212a068402b8c8f0156302c0e08c9b99760aa467b4c0b86ca45443e581c318161952647c36b034219b43b8869918ca32448d84c658ce21d84342866d0ee21a6461886c706ca1f2c0d080570c3a070c8438c7d18ca31d60e6907f22ed319662a8c3186d604440de90fa982b1f2c1b29151212a33240d0805706d61b2467b8cbb055202ac06280c3017a02dc2249031077a33a20abc36b02ae1bf4601c1c519011bf637e81c11805302e1548cc298071bf43638c2d06c91bf60b9836b19921b2436387cb06ca454484a81a100ae32ec67b8c7f055205d40bb80ab185e304c33790c1206e1dcc64982650c8a1ad4632436b99921b2436387cb06ca454484a81a1018602f402b8357208e02ac33787730d1e1ad4340836b036206d460586fd182a0574661800901d203ac1258c2104ca300c8498c4304d6301260ac36522a20cd489d4c0ba12a302c0b180eb18a9302e19a8cc28dfb05cc3e5836522a2425466481a100ae1b2482380ab0d020dac0da81b10cde1dcc35a868f0d8e056c66186fd181645fc60a82651861305606280b1016e188c04e80a300320134224845c981743048bf46fd817a030c05881a106ca1f2c8a890950d8e3324364904700ae02ac340836b036206d466186fd0cde1dcc35a8357018a02dc3118c03181646448ca8c3104ca40dc60a918b08c130c63e5836522a2425412581ef1935302e05e80c306ca1b1c36487cb22a2425466481a100ae411c055868106d600c405881b519861bf460584151a22123467c4c0b8f960d948a890951992068402b86c9208e40ea601c5d10b8a44e47dc831e8d03332436483650f96031406180bd016e45ac2249031077a319a1b5c7cb06ca454484a8cc90342015c3649047015619c43b086850cda1dc434c836b0d02461463c468186d61f2c1b29151212a33240d080570d92411c055866f0ee61ad434786c70162030c19a815d0012092c13282da86d71f2c1b29151212a33240d080570d92411c055866f0ee61ad434786c70162030c05e80b702e61a041b58c0718060cd437e8163001203a41258c3104ca013404e4c0398f205d4615436b8d0205cc3e5836522a2425466481a100ae1b2482380ab0ce61d34373866f0ee61ad434786c7016202dc601833506d6058c63a80092322092c132809d1835300e1b28bdda2a23302340c1730f960d948a890951992068402b86c9208e02ac339874d0dce19bc3b986b50d8e0b1c0ad836b18ea2f7400180351806323c605868104952f76310919709d2140c0df919d190e13540ac87cb06ca454484a8cc90342015c3649047015619c43b0868502ea467c610847d17b9467631091970a0606fc274836522a21f2c84a86c9208e33240d08057015619bc3b986b502b61b1c33887610ce61d34373836b18ea13540ac81730d0a466c8ce849b190e2f763e5836522a2425466481a100ae1b2482380ab0ce21d84342866d0ee21a648bb81d305fe2a6c68d8cc117ba15cc182519789ba465a8cfc175233230828cec7cb06ca454484a81a12332466e6238c05188640dc8c7c1ef231d466602b811498eb05dc63c8c7503de09ac12551978d9233243e5836522a242540d08057208e02ac0ad815902e619bc3b986b50c8a0d5c06280bd016e188c2e781c3191205d40bb8c3b01de46440949195091e0f74224802d08c207ac81b800f04ca0ee41258cbea32b02c405b809f183946461b291510d92411c66486c70f9642540d080b1018602f40288049181e1bf460a518b877a11221b5c36522a2411c0d080b1018602f40fd836aa30b44bc661436b847a0bfc8c8836a8dfb015c05586730e9a1b9c33887610dfa19bc3b986b508260ed41ff853f047e090c0f582ff049646541b5517f98aa30ec60e80eb02f205728b5c36522a21f2c889c16d222631ca21fc575087d45661998fa6a25f1f2c1b2915118be068402b81bf188e45dc61283590399411e153919ea06319c43b086fd076600ac02b841323360ffa67ac2ff04793326364846d1a3532068d88cf30366))) (q (q (ReplayFast.packedGroup 6 0x1f406a8cd117a60cd406580a300ce17342e2861d07ea2f3c2718c192306302468d855d088a321c656845909ee151432d842b15dd306603182b301912f3e68a8471179d30268c186e59a12346c2ba86e497a7306c3408cc0979f093c06680d51a2a300c6848cd118361a0466083350aea33f20fbc68f0d6a1c140fb46e587ea17342e2861d0dca32b232dc415082633ea127cd15014641bc1274551810611241de8021088a188c159865b0191093e68a80a3049e119c27345418582154221dc38315d510de21b84e6823706ac03b811a886f11d423c8d06849f150415380770356015c055866f0ee61a3c35a8705181207dc68441f9816a031c16d41f7866a0a9c0d580770c3a131426184370aea10ec128880d049e112c00481ef03f207dc132862f02ba05cc0448fa7179e2f4c02580a4982f11e460ac2c10b451d0e3a1877918231e1c3184c0b89ce300e23c8d1a8a8334542a080a320dd150668a80a317b6300c5ee854097b3028c2734541981234540518cc11816150480d8cfe8a8334540d580770d42131426185408d43028c80d8ca68a830abc02b80ab0146305404080a30c3a097c131826503d607f480d86710ec21ab433687710d420abc02b8bd9192a00d410b822f045a0b942a04c0b855e01dc0d58057015619c43b086ad0cda1dc432b83f5181632a4866822f000601a2605c07700ae02ac05183b91816304460ac0c709cd3046040866f0ee6191433687710cae01dc02b861d04c607ac0fe8c8d006a003c03680e9082a104c6148caf091a3292605c08100ae028c30e854509ce031c13181eb0b35302668a8bdb1a35300e80d864e97c30c0c82b4bdf85420aac64f4bdb81461f2e23c84e6823703ac181811a8cef348c33b82a908da01dc02b81f10a8a166a37eccb11a4617342e2861d1a061b962ae86c78a8a2c2a340c2b1230d19de6588c2d0c8d150e2b88fa68a83150c2a08fa68cb7037423245a78caa33da2cec031011d15de05a82de8ae743ac35b443d81aa0334608436ba24a166a1b2c26721e10c1623985a282b3187404082bd04c600ac239844882af0af42d140a3814606d468a40a38146034c64340a386ca1f2c06280c302ae028c6348fe30aa245aa051c1570f960d948a89095034203140618057014605640d881b3036a196c37e80ab0cde1dcc34786b50e0a0dac2a8836b1fc6330c182867701d6058c19a8cf2860b315c1828cf686d7313c65e8ceb060b03ac19a816282b3028c0ab87cb06ca454484a81a1018a030c02b861d087a07040df865b0d920dac0ac8fe3060a15cc34787730cde02ac34d911f066a2c1c612859d191515ce0af816101d60cd46264305818603141b281570382196c3e59151212a068402b83050ae602aa1b5c6c9087a070405181570c3a15dc1b585a71fc6447c19a8b070b3a346a2d3d0db0c9d0dae2bb86c9018603141b28157087a070432d81bf01461b1c3e59151212a06840588057015619bc3b9868f0d6a1c141b585a71fc619dc0758163066a33ba33bcc4d18a210dc21f45a799d60cd434045778d92030c062836502ae10f40e0865b037e454418285a6887b0d948a8843d018603140ab865b0caa0aa43639087197110f636483650d8e055c37e80a30f96454484a81a100ae02ac21e90870caa19dc2bb8fe30f960d948a890950342015c055866f0ee61c1433687710cae028c372843f19b91b9606280bd00ae0ecc00291ab080919de0ab8cda8aef0d948a88cb8887b19bc3b987050d6a1a3c84a81a1087a05840af800b19860cd46758cf71fc610fc676443d834202c405b817319860dac2bb8ceb18fe3f8c0ba817719da30bc6098575009210f4225809e8aef187419a868118062c1a1b5cc8b19ee40e419a826502c6002412541c38cee02aa051c1570f960d948a89095034203140618057014606c40d981b519e6196c66186fd066a02ac33787730d1e1ad43648d031fc6348c62a81c301d605720e1cd0b09aa0cd42ba84c504a22f7c3178c7a8147055c1b281a1018a030c0e181c1037e028c32d85770dca05647f18551223e0cd434d8c2506d51a6e62b846b18a105660df81c102ae1f2c1b29151212a0684641869b02b11b968a88cbd0aa20c1232dc65b054e0aa4675855119ed196e8a88cbb197a154482345778146070c0df81c102ae1f2c1b29151212a068406280c300ae02ac33787730d1e1ad40ac8fe30aa215cc2bb815d001203ac128909718ad15de0e180a30ae619b43b886990382068419a8c9118fd15ce33887610d0a19b43b8869903820d948a88cbb225e31e20accc4f197a33ac0758c268147028c364815906d71b94645415986ca45440ab8305015205640ad81730d8e1f2c84a80c5017a015c0ba81771a3611ac86d8c35183233fc8609037192e099401a81ef04961adc3b086490cb6003c03583b3081e1012182d0f908d6331a051c1c303820d948a8836b0146074e8238c9a8147070c0df836b02b605cc0ab86c70f960d948a89095034202c405b8057015619b433786710ee21dcc3b086990d1e1ad438286850b4e1a047f181d3191646c464284370aea10ec127844b011209940518c0883a7056426a815b02e606fc0e081570d8e1f2c1b29151212a068402b817502ee302c8cc917708fa0bfc26e84e903a615dc5f085730aea33b45ed830497c32a6c677457785fe) (ReplayFast.packedGroup 6 0x1ac466a911b04ca2f72610c07b1a152f761fa85c50b9a157402b8d23207a151485a835918c91ac660d807f207e10f430e80a302e2009c072836b07ea193c02b8c211986348c03c81f1219a166a1b5c61d018e098c5ee424f849e30541278c3b049e028c273824f06d631fc03f80a30c3a05c400e80290d62329c206854919651ac6604824f06d631fc03f903f014610f430e8171003a168c15e802917be320c64686b1081932365f08c4e8d63015c29f90ab0d6231543958303209d320e5f08c4698ff028c273880286d7093c60a824f06d640fc61d8c09087a2f7c2d182bd184231d66548be118a130ee00080a309ce032a21ec0a301a60354852843c98430ee4234807b17be028c02b80ab0cda19bc33887710ee61d8432b86450d5a30cc870861d00fe028c0b880f101ca40fc02b81f1001e00cc6108303208530ce30e807f014605c40788c2b219e32721b5c24f000231ac60a8c090002318405184e7000231742d182bd18be07c4234807b0542035402b80cb06d5093e30e80c70176028c60d8171004e0304127823f0a96345a357d13d0d5e32da127c61d018e02ec0518c09183605c4013826301e2039481f800108f2032c382846700ae2f7c1278079015619b43b886570e0a32b48678c389863187403f80a302e2039481f800102da015c03d846b0aea3274623830302261a1c3a686730156034c0668c7920f6303a604cc090146139c6048001014630c404184490052407c6374c318d1e3024000816d0146200c36282b1185f469466146c58c4a18743624c278002444a60fcc470d3a31e260dc00118d9302668a8c03818e02ec000816d01461874601847118da34240b88575004e098c6604bdd88ce00040b68057049e01e405586710ec21a145ed857519522a4c6284bdb80ae315c5498cb4849f119c06380bb00ae093c64e8c4700f60c0c055909d21e52f4e0d68c5718a22c162ba8c4695270c0c0894807998e151464e4803800231ba362c07f20c205c400e80f10d8a0322382c0010146034c0668c87183641ec63646c581ba038c0cf46b58df6195a347d1112305093e00080a30c3a31ac65f90a902e1032e0d68c55207e31ba000c00101aa3344065800101a631d20e9cca30b4e17342e2855d19d615145dc41a38eb21bd4379838a8197028c127800101aa033406585cd0b8a18746688cef1a362f4c19a8b071a2a15d42cc8d09160a3f8c23881d30ab9032e00080cd01aa032c12780a30c3a33446778c1b17a60adc19a807d100644440644161897a13f2000c24f02c2000423380a3034610fe2738cf283471874127843f034519de6068a928347068c0008d1b08da11ac6808fe31a11092e8458cd6834700040d18bdb1985068e23381568003093c000816182c219520b1cfe30ab905862c689a2800333bc0008161049e0cd430e8b070b1a346a000cbdd00010586613807700ae30240d1800122a21abc055866f0ee61ad43478bdd19de093c03b861d066a201c0b18161001203a40b9824b04ca09a41338c391836326460a804f016a0272000cc2700ee015c60f8675015619b433787710ee6195c347867719de309c03b824f066a058c00086a180ae01a233bccef185e19dc3508cb08cef30bc613807700ae307c33a8c09049e330404086770d8a02fc063853f0b26302403b8057015619b43b88657206a341c382806d081e102a362c081015619b43b886c50c3a31942cd82ff03d63034130826505a119de0408c090c3a19da617cc1f049e30ba33bc2630cee097a617c5c50b9a0fd42ae8cad185e346a613c1ab19dd307e60f824f0c3a10fc6774c1f981218746568cc119de0aac04082bd04c6097c0d5867783d6099433b4c0983463342382c07700ae02ac33787730e0a1a3c127802f000a000400180310872057c33b8c1f089605cc13280a48cef01dc02b80ab0ce21d84356824f207a08b417f8c0c8cb719d460486548aa3443c1528c9e887f0cd44ab41a3814630c48a882b30346119c21f85a30aa2169c23581d28aa3093c0518c3b2036340221fc46708d2074e2a88d08834730c415980a303a606ac61381a283a730c4159915100ee028c02b861d03a60dfc17f83190caa330415480ab0ce21d84342805722ee314a0e9c1d318620acc8a8824f087e168c6418cee887f196c21f8c3b19dd10fe23b8d0083a730c48a880a303a610fc8c184e70ced10fe0e98c3122a2093c03b80572222195433b84711982342415480ab087e30cc33741d398fe30c48a8807700ae44440e980ab0cde1dcc3828c31049e01dc5ee8d1508e2300c21f8d089907454412780a309ce30ee30e8d031986348c7f18c3a98ff028c2738d14887f0ee421f46778cee330a63dd01b1a1531d605182b50c3a0dec1c8906918f9319684d80aa986334545ec824f0b9a171423a84791806196c6188cac98770cd48d18b0698671dcc382444581061112618c55d185f15142c68bb89827304c3408cba985b44342d34c298156427408a424f9a2a028c12784e68347055430e81a321aa31fc18c837e984f41a46774c2581061122127cd150cb6093c68a84790b4e11d42e685c519de30943238cad0aba151487b4c258146031c30e824f19de0dec1c88ce0983b164c85a4c0985460ab464f424f8146093c8614bcf86062bbe2ba8a888cb711d4680424f9a2a093c06980cd1836)) (q (ReplayFast.packedGroup 6 0x191e23a8d14886f0c0c6584405866a18745448575086e348a065c00101962fcc6798cd9028e05048af40cb8b8a1a3c2e6855d049e444c2e8802f064a187419a80cb1952314468690cd06062a1a065c24f0d1e444c2e885c5005e0c94065840509cd1646457835f1179163e30e8303189e315c58286c6880b0cd430e8405160e2a042ba843d1969101619a836b080a1126656843d8606314a202c0b50182188c30e8a890aea10cc53e846108ba34940208fba86d7000430e8beb17ca2f3c600424f8d1e444c2e885c5005e0c9465d8cbf193a311c18182332036330a119ccc717aa17342e2861d197a15744038a87158a2b6419984c5098618bc2a1412b99620c0c62a40a380022ff2017c02f2226330401780a3025604c466e412b8b8a00bc2e68cc10146345480d855d0c3a04ac6518ceb0b4e15142ba81d31616056c84c890482570cd437290c28197348c19a85750df9028e00085cd0b8a18745f58bf317ee300419a857517fa406c2ae86c717e900be017812b00d900be017918280db00045fc402f805e02d415b82de805f188423c8625075600040988bfc80031874051802f00da000415f837b06fe0e0417f83190466093c83490d5019611c4362424f8002191c0174233800200bc323802f0002028c30e82bf06fe0c648a8906906d61952000c02f014618740008083183640fc0b880290892031c238837b06fe41741c082ff0195000601780a30c3a306c03f8171004e429c30e8c1b00fe028c0b88015004e40fc119802f000205b4127865517ba0dac83d907521e2087c869436b80da00040b691050aea441a127c02f014640fc30e82c306f60dfc82e838105fe1f2c065c61d00fe028c0b880e520c205cc81f8c550d3a3222036c02f0e0a01b4323802f049e1c1403680a30c3a0afc1bf831905fe0dec1c09151010641a41b5906102e2032c0b980e5183e0aa432a436b814600bc382840500db093c04180a30c3a08cc036817100521124063846708e6196c1b5406d849e08cc7f1802f0002015c2e685c518ba31a4630829f00da19542ae846d0a8a16443e39080849f00bc12780a30c3a0afc1bf830f06f618943108c1b20c210f42a8c1df076110f630e8c1b014600bc1bf806720d2442a065c61d00fe028c0b880e5004e41840b9802f057e0dfc18c82ff06f60e048a8806300ae41a43628c1f016a119c03c90650156032c62044058c3a0afc1bf830f0002318a127c02f0ba217141278405207e10f48b6911d07220c82202c0d501a600bc000915518b1093e01780a30ba2171430e824f05360dec1bf838105fe101403f903f20c205c482e832102e6009c072839104c6154460f44058c3a00bc051829b06f6000462e829f22563182127c24f005e00040b6858f0ca9093e127802f06d60aec202807900f632fa202c00102da08cc017824f06d60aec1618bdd0caa015c055866d0ee2195c61985750c9632a21b5c61d00fe028c0b880e5004e41840b9903f005e015c1bd837f20ba098c1c082ff183e01e4055866d0ce21dc43b086990d0a07340898c40849f08cc0178357000231846358c5d049e119c2358c2c849f0004635807b005e028c02b861d015642043388c2718be1d8416186ad21960dfa119c02f0002028c2e885c50c3a0ad41bd837f072244dc19040cb80ae19c43b0868519ea044a017ccef005e020c051861d0466000405180cb09ce31ba119c171005211242388d14819711c4401406d9fc60004051805708e605646128029077a407c6338c6118d2317462f80370826035403686570ee21aa4893402f800205b4127802f22a2309c81f8bd3049e00bc8a88c270c3a01fc051817101e203940148027181210f481f90470d62015c0658cff18a230d465f803300f208cc055846709ce342a119c06300ae19b433887710ec2195c342806b0226103c17f82328197093c0179151184e187403f80a302e203c40728029004e302421e903f208e1ac402b807b019602ac233846b2081032e000816d22a2018c02b866d0ce21dc43b086570d0a032c2ba8cbd185643cc01982ff00d6103c119c23d018e1012065c66d0ee2195c0318057187a341c019806b081e34942a78408805f1ac41278c090002028c33a802f207e08cc0d680cb2036313a119cc09049e1ac433a802f087a40fc63a824f0cea3024358802f00fe40fc21e861d014605c401380e506d617442e2832517b208cc549c46b1a3508ce88d807b0c3a01fc051817101ca10f481f8057015619b433887710ec2195c3428bdb152608cc8d08068846701ec02b80ab0ce21d84356866d0ee2198c132800102da40f42c58c0d0b3608cc219800303da0c0c0478c4304fe3012549c05718922a4c64f4bd998622f64691402f8002028c6398c2718c231ac6348c5d00f611ac017901b019500be06a800102da015c055866d0ee2195c0178c3f0606162c632402f81aa000401780ef219e308a017c0650102000402b866900d2316c017803703fa00b41dd8c668d63093c3589151185e028c60184e698770e0c0e64c2f800230bc0b64c218aea348a582cb0518ad2f766668cb70aea335a358c0010d62032c6018c3a8d63302412786751836187403f80a302e20394013903f087a0dac273824f0cea302460d807f207e10f430e80a302e2009c072836b21c2093c60486751836308421e83f50c9e) (ReplayFast.packedGroup 6 0x19b433887710ec21a6434283f517c603c4873816e87eb039c08941a18342018c017903f00fe17442e2861d07ea06bc0b88027229a0c7c1d0915683a70a5c06e82de834300bc1fa903f0ba217141928001034206bc830907b02aa05b481f81d303be10140aa816d0c4611846848407880e19da202c405189510fe0008bf083a70e840a086770002188c5f58bf717ca0c0c219846103a5107e20f8676887732e42ba8ce687eb00bc03680e100fe189430e83f50d020ac4131802702de067c8a082de87eb00bc1fa843a887b010c03f86250c3a451221dc15502da342466085751a35107e2198c4b080a074a1fac2b700da0384312862107ea192a203c43303a510161818ca083a7074c54743f5a20201b2125c05900b63112051c1bb17f900be01791510146444c16085a10a9631c20d0c1a117e507de20f85528147028c03685cf028604dc24840a399de188431283f5075a00bc8a8861d014633346428cbf07060cd45758d0b182e163468640a3805e0fd43108625075a028c8a8824b19820cd420281f7080e107605880b509cd101e8a886210c4a0eb40fb8063089107de660833519aa32241c181f6880b188c30e804300821bfc0238c0708c623044628433117d092e01791111829028e8a8800117de028c60b824a87eb3454017806d01c20acc312862105be169c1d5436b88ee1502017c02f18d90b160408fa4805f00bc677424f80be0114039402f99c204ac01741d386ba074a119c4c509863e9a095c14100d9046e23a855c805f08cc01786250ba2171431083ad0256046c6668d0d190a0e0c68581bf064a0fd208dc12b018602dc3108625005e0eb411985d10b8a187468a81bf064a046c12f82c518ee2f446458c410606093a162c2650ba21714192867717be06ac03b82c50706035c896843506d60fd62c6912c86d732d402d903c858b17442e28325193e2f5c66b918d049f093c2c68a9a849f19dc26184c50c3a0b14896411b8ba2171419286210c4a0eb45ef861d049e046c63b8c7919163104181843c823719dc26184c5035601dc30e838301ae44b421a8b0500b202ac339874d0dce0dac2ba857117aa3274181811b14f217b48ac436b835632d4663830321c9093e30e8bdd22fa41c20fbc61d18422baa095c02f04662f7c0d58077025632a46668c850706035c1278d0b09ce119c0fb424f999a32141c18d0d0c4218941d6861d197e0cd42c68aea825700bc0958cd11a2a093c64342c58ae210fc53c424f97be32b406b8383035601dc605846b09ce07de02d80810c3a031c12f82652079074604086250c461874839825e82571884312802f075a08cc16281f70256092c02f81d100fa0364064847519820cd412741d1805e08cc3108625075a07dc0cd81d10256139c19a8475049f1b9468041d197be18746638bd5193a31e4607805b070605dc0e888cd117a234c26884c50c5d092e000861d18022fb45f38575066a10ea0fbcbdf0c3a2f7464f8cb722fa092c66b8809160e2bac1af81f719aa1dcc355901b21ea332a119c6c9046504ae0958cb083a306ac03b8cb7181e31e40bb80d10706074446988cd0d3e10d48a1412b80b61884312802f075a2f7c0d580770c3a028c661833519aa093c644838301ae2bac21a80ab0ce61d3437390e507ea04aa127c6210c4a0eb42e885c5049e19dc0988324849f18942e885c50c420c741d4867684671f2c68a402f98da00bc67741a182823362017cd090c3a00bc06180b70466098c01585c50c8e068406280bd0b9a173c03686a90aaa101c20f841d091d08ce01784050ba2171412783250c8e06841b580b1017a17342e282330082196c2aa858f066a307469244058ba2171412783250c8e068401780c3016e1874327868104c617342e2806d0d521554202464f99860cd4095861d18422a22325c3ab05bd191e364802e8b4f051c8ae458f836a02c405e80010c422fb4020844989ba01cc25e85048467188c2308cc1066a11240e9c61d15122a042198a7c834301dc01781a1018a42bc8c1864f0cea08cc6768ca30b4e33ac89483b90b1e313407581d30aea32ec609917b192600ec00786450ee619bc05580cf1901074e2e28ca3018a460c2d38ceb0a8a00045f985cd0aba189430e81d31616056c679890519b206d409d81988b1f044487d43f582623392119c5c5005e03148c185cd0aba17441198ca91a1a43341fa832518a20c0c2c68ad887eb06fc6854233805e03148c185c50b9a15742e8824f064a0fd43408d1b046632b4181858f066a311a119c61d046610f619a8aee86d700045f6833506d50fd62e285cd0aba346c656862308c210f43258646849f00bc0df8d14805f33bc347861d005e02041588263003e005c34085d10b8a093c03680e107ea032419286551a121016311846118a6346c20286470b164342354c0e1003e005c32dc42100e51956070840300e50fd601780810c3a0ac41fa8262849f1a3c01785d10b8a093c1928d090c461a0423085c50b9a157468d84490c8e192c65646478c8e2b12325c5451a01191e56c8433156518be2b8843f866618bc7d3424f8b8a187401780810562098c013801f0ba2093c0364405860632b21fac027003e17442e2824f82620c7409040cba172023a017c02f0d1e444c12780cb07ea191c21f43f598f617442e283250c8e0fd420284e70255)))) (q (q (q (ReplayFast.packedGroup 6 0x28e051815e8ed30b9c19b476180621a823afc17902051d6e17b86cf0dda0e123abd05904691d3605980b106f50a2e146828b0c591d1e308853f0ad91d061ca862c8e7f0eec7ec473b80560fca39cd0910cf11cce7f3821e8e63070426f472b87760732393c01f043d1c760b981028e37101438bc033083d0a4e2e186cc851f0a4c315828e8e2314c4110470f883e1a8233ec67d02051c3630f83c18d720e1a1dfc3c1077e1762384c04b051a116c050470585860df2381c3070dae1b320b8c17902e11bfe33a83238d5213b20b8c0e902e10c6e18d85cb0645032e03a80ca8b37016c2cd464380ba190a0b8c2a702e11bf603c91748def18747f246f581c63f12379cf7d1ef10fd60d283f48cb7019432d46e9834a4662373c1a5234d167603a859c8dcb0a9485f46e3809e087a037c05700dd01ae02b806a8a4f1774293415d80ee0572116c05b0459023e03a808e849b01e4126415f80ee057a1ffc05d07fd022e03a808a88030174200423180b608c211ac05b046908be02d822e822b016408a411780b2045a08cc0590231044e02c8112887301ec21c408d80ea023217dc5df05f50be62ef82f885fb177c17e42f78bbe0bda300c5db0c0118162ed86048a53177429445238bba148a292c5dd0a491b663b4875e8dab1da438b46c78ed21b62362c7690e7119ce3bc86728d871de438646bd8ef21af2007c761001d1a963b086a48cfb1d8433e46c18ee24222320c7710c811ae637a86f28d631bd437146af8dea1b52356c6f50d851a5e37a86968d531ccc39846a78e661c9a351c7330e211a5639986948d3f1d5c3a3469b8eae1cfa34cc7570e1d1a463ab87028d1f1d5c39d45c38f0a170a346c7850e811a1e374871c8d0b1cac35346818e9a1c6a322c7730c8919ee3b986f68cef1dcc351461f8f02187a33ac77f0c3d19ce3bb861e8ce31df430f46498ef6187a2e1c75b0b85003e324800e8c8b191400746418c82003a034c0d300ae01a2337c0eb00b241f2336c5df224119562fa90168c9f02047f9425b8102096a052c07d0149028603e80a0847b018c11e44438106110a223c083088d091603182448483018c120423f80c608fa121c0630485098e040826284bb020412e425f8102097a130c08104c10d0e30e834282430184090409f80fa027a04ec07d013901ce02f8072869318741a443458c3a0d121a0c61d0681192e03f8f8a82d701fc0b5416980fe05a20b7c07f02dd102603284088817019420540ab886202aa323c00121d118be1e18fce8b4f01147df458f80c63e0a2a0c00117f513160008bf6889300045fa443d80022fba21dc00117d910de0008be8886b00045f9442380022ffa20fc6590ee619ec081440d8b0218b2034d0ed00d1101e3ab86c0880b035486743af8b0a0a4219ac2a101ae0e0c168417180f206ac19a817102b90e9e31e83511f350dae05985a484a3161422e424b8b2a18c20fbc53107e50736032840c834f06d4273417184a21ae43484133875e18a41d340ab805e0ad40559131005e1874851837e815700bc83485d10b8a02ac19081710266457c67241a18dd21c220b8c43f015700bc30e82b5072245841bd40a38ee21a32017c0a319ba00bc0518cd8805f00bc81f80a3015606bc0aa85d10b8a0c7c0b681a122a2187403f8171003a009c11e82c10875068601781550ba2171481f80a3063e05b431081a10c4a0ea405581af20f6188c2028461080d02ae01781a1014610fc0aa85d10b8a40fc18f816d0c4218941d481cd19b2107c05591510d5d02ae01781a1014610fc0e681550ba2171481f831f02da188431283a90cee10d420f81f7203e030c0dd81a7015631f20fbc43d00be40fc2e685c5004e03c411e8241029a02cc1608073084e07da0e6c02f087a017c051903f0c46092c058807306d644640e6814c86d7188c230424b805e10f402f80a3207e01fc31286230c3a41840b880f1033e053406c8073039b108c22e412b80ea0344136803b0115028e0958cef0002028c5fb814722be342a051c1a104964544357802f014604ec0a381a7039a030c0dd8d1f191202ae0d68cd501ae0e0c02c807b00fe1874055816f02e6418a055c05900f6018c01380e5047a0bfc08986870e9a19cc05580d719a9073601781a10c4a454435780a300fe41840cf80d906d607348af8c8886d7018c23380c905822a4a0e6c02f20c205cc0d091510d5e069c0d6805900f6073406b838320c507360d0915f19a9069e03d81a122a21abc3108625075a00bc81f8c4118920e0c0e681a708d21a6c1b58c4e839b454402e8817189e0dac58240a3a07e00045f790d917ca2f9c0d683830146000481f8be500b201ec8308173039a1a7c3a686730156119c2738bfc84970004125910117e5092e00085cf049643fc5fb424b805e068481f85d10b8a0c943108625075a19dc0aa816d086a112409d903f04962f7c03d81a7035a150433887610d0a163c0dd843702e613140738c38886f06b481f824b086e43f22c7d03f049601fc30e906102e205cc07284c48a8301ec0558cd101ae321a262c1ad0cda19c43b887610d321a140898303193e31dc8718c3a834f40fc6208c49034e035c1c180ab0cda1dc434c81cd02e631540dd9060889319dc0aa816d086a01ec5ef903f049601fc000861d17d62fbc86c8be517ce0c0c0d683830156) (ReplayFast.packedGroup 6 0x1f042b747bf8f820fac3e687bf0c0a135c7f450359bd240d479787c1202d40d6032848d20633c9c720c4131e45348e2988d229b43368472081791b5536860be81751b41407e2f18630a02f12a425188489fe716147f2c09b08c930a60d48c289fb71d947e8c6cf05ed331e66386049f9f1cdc7e2c2130a511ad600680030d693efe26890c88c2b17dc19486148eb70b943ad4a9b876a2a6a149c29305ed3ef66118fbb99720bda7d2c0bd00ca018471a8f59060615147a287051ee13e0e16f8f0a9c9f0d5c19247c19c9e3e0c19684b90f82018c76c80611c763e0c05f80bd06561ec4181837d1e951f060308e371f060cb403180650f8212647678f83017e02f419587b106060df47a14f838972393c7c14f8b80c201947b68e371eb6105424c881e9f073cdc0328f2900c2388c7bcc4990f81393e06080bd09c937fe06080bf00ca018c2fa85a30ab52f7e30e8bde9b73164c3184da586be40241c28d918d721e3a6bbc011003e16042c2822498570d546154d478d9e0be26a1c0bf015e0b7a692c5150ab1348e008801f0445190e321822e8e0f174c2eb820c8df30d341a143d588720f5437c870686d702d41b54d1f840e08f268dc09d1a2f0d3c3164d1587961762688c0f70241343606c80729a170fc4027853a9a1319c434f85789a0f1a7c3924c2d869630b2682c06100be079c0a54d038eca1cdc2914bdb8c3a2f6a680c5e50bfd33fe31e8fda99fb125c24183f299f717dc2b5861299f312d48064cf78b7e0bea67ac50b0a4533ce1e9852299df33bc34785250b6e16fc300900f05f533be369876b05f616ec300474399de16f42dc87430af133be6188ce899db1d442d74ccd8a2a333234cc6710d3211525fecff50d8a2ff417c4ceb8c4e1192606c58d0a1630342bc4ce989a2131a673c58b0a1e15e21f4c3550b0a026c14a43db87b60fa40164ce586be0e1a670c2c70b5532be2ef8cae99bb1b143a946158c76185266dc0fd05f5336631d8cd78972185a66ac07d00fe077c0cb4cd18e26127a666c5610a693146011823c89df31442774ccb9f2218ca664c4331f01331e3b286cf2265331617c8cc38d5e1dbc2ff4cc18bc6329a65fc5830c5932f603e8081052a0a3c2c18c92997712bc2474cb98d1e1b4a65bc7650c0132d617282f8996701f403f810b0339328e1a9807d00fe328a658cddb02ee3642657cfd10cd930163008c050ed532b63b286cf0cd932a62f48ca78bb6452a652c7670c010dfe05c80b701060dfc0174ca383c6066a650c433098d327e07e819c993b19c432985a88dc31a7c3704c9b8ce21a3c2914c998d3e15ea64ac2950172325264bc50b0a49325605682de9927004c011822299232f742bd47558eaa19c2184c3090f1132163578c84991f0b9c7fe4c8d80fa01fc0f0819a991705f40ba8da499131b643c44c87817202b416d4c858ede1802641c2b9040608fa63dc2b318f5320602680a08413082410585d898ff18a431082f318fb17641058fde98f707ec11f464180b607b43204c2981d630a263cc1ed042d31de06a8e9698eb037413d80a098e306e419f816898df17ac3194c6d83660322633c0e3036a0322632c2b105b5318e2858fa098c314a462dcf9f0c013166285852698af0b347da4c558b56314e329876a8d0f1c8426446618d0e19821bac2b506e931463548674989f191432c4c4d9a8e15d46a14c2980b230a22b9c57322cd312e1348c4983e2459a623c0530a62088a622c0530059310e28d8c418bf21762052c53b0b02160c0524c3f818e02d411f801700e530f60db80f30241096e19f825a987715ec61ac3571867091c1a04c318d4e1e34392869f0b1a15e42db863085c3037405042d985c202cc16c4c2f9fea1bba616c36d05da0d02615c09b033d309e2c985aa984714242924c218d521e3260fc63b0c593076078816898371634319487386ae448a42ac3e1092d211642a807700f6211423e84cf0e4a1a7c4394c178bbe1dd260ac5d30a69304e15d837c981f0cb430b4c0d8a461b143a24c0b8bbe19c2604c2cd180f19c4602c6530b5d300e17286af05ed300626884ec97ff1d9488a4bfd8b7e148a5fdc35d06752fe61f2849697ef19c434f857e90e701ec03c88730afb16342be4bf586ae0d0a5f9c6950ce92fc6346870a97df0f342474bed85760dea5f5c7650bfd2fa6087849497cf146428b802c830f13640c34be5821612425f1c2cd04e12f7e1a6862c97bb1a7c3384bdb869618b25ecc2e706792f5e03d807508a52f563b3874497a745242ff418780ee01d40e5818697a31d9c2ff4bcf8a1615fa003d0b3000e08ba585c07b08d61b02582c015043d2bbe315845c95b3013404f42af809e088a151c2af03520a8a157ce4f035a06ac6ff42a3835638aa150c0cd01aa36e2065c2a11ac60abc6b6403d81a2113c01e80ca85430a8c1508d76953700dc20986b587fe1ad40354a938082027a544c1b701e605a253cc58508c522f605a80b30b4522be25e84fe902f0384404c0471f79201e0d683030225200e022842700e50e7e144839e878f0f1c1e285d88f9701e4153906c8f8f14fc204439f874a0e7c316478585fe0df23c0c1ed0cd24154116439d873a18b23bcc37b06fa0d3c3bc477f89a219223bec2b705ad1dee1be877985da3f7a3bbc0ef02411dce23a81cc8ee30eec0afc4751fb1)) (q (ReplayFast.packedGroup 6 0x101414f865721d61e44859909107f61ba21fcc3f9018202f42728dcc87f3034c01980e702fa1c3a08ac7bf1d2d029e20784130066039c03180551cf6399474281151b5a01d40668d231cbe07b4053866907ee313a08ac1151a46397a08ac0631cca00cc000805503da096c22d845907463a04737807b0772313c20240a783da01d406686690cae424483c8641022a0fe4053822e873f01a400780fd00c60e7c20a8413087e13e47688f4f1a0a350c78580d5080a0a7c32b90791a463ab43c081ed1f4911263e0886c887f003c1cf8415018202f426f8f6c883f018402f883b0c0a052c3b681c50d5213ca1cfd03f1ef2003a1c0c6ef05b71d9c88a408d80be02346b8408f86ae4162046c08d01aa3bbc04680cd1b82034c739805f087e023a12dc0af004200441f980a1079e147c132867f0d0a0862047c0bf015e0b7c1cf82da811b01a401986a11e66195c848865900d2018c030825b21123e2c7108ec501ce201c78c8381011a13dc798408d80d2018471080e7081e414c3328033017a008400e8011011a0fcc1e7852f1b82040c01c8173011d023605e801d0896115c22c8dc1011a05cc0bc808f9f9239341cd808e870301a400780611c42039c0318ec50cb2414c32b8033081e015401080111e5a01ec1dc86411afa3a7c770853107e6040c0b990871aee1182144c061029d096e720800e811f2f6c0b4400f80ca3c9c007806505123c0c207838100d21d7c019806520ba039c047825b20860a7c20286570cb241e48298d231d5607b4117853f079e0fac2b543cf815e004438e809e84b701947ae408f80ca3d7406a8033081e019482184050cae196484886650cee348c7558dc703da0084008808f04da112c10c851f07e5023e032801f011a023c0bc906f04ca09a41e78e4904b63a321e7c06500c2382475280e7100d0e06007875f00ca05141c04391859a0e2a1c0cf59082e3d32144c3a11a8506560ca862c801f1d7c03480650ae639c41c08e6d001e13141448448801f01940308e0101ce00cc6d580cd001e0e44333808b04ca1c9c72e841f0cd10e46007806500c2380407380330cf9003e0328dab019a018470080e700c6398c01981731b42003c73a81f7835a3e0a007c01d017a05a419880bf015e01941c88c711cce464c03180651cc607c415280cd00ea103c02a80210022459c35b86bb21d6003c33586690b3a397422583cf1cfe07dc73c438180d2019403085731c02039c0318e630ebe02f400e8405053e195c3599091100e39d434e8173070236ac6d08c7102d2399c1988c4a870301a43af857300ca39c434e817300c2380407380fd00c6398c20286572122201c73a865f0d9641e414f80d5081e02bc008809d04ca0b441c08e7f00c60194731805f00c21c5c72e827f1cce052c3a390ba8e2f02fc05e87850f011a7603280611c02039c031871b1cc515ce2b9869d0ebe01a4032806300c23b347178f030e2e101234ec5730ebe01a4032806300c23c9c7668e2f01ce350c1c08391209e1a7238bc0e70e2d15ce3af806901a602f4057806500c6018400e801102e605f40ba8ecd1c5e371c72881a5013a05a4132833117c2430413d8eab1dc619a40f682a50ae52f8600e80bd02d20cc403080651c5e018c7668f031dba10145f086571e821acc6388c491dc51126032805f08920e8a76ec065003a0a7c15582a51df231c476e508b89661412844c06901fa018402f81488e4f004439342d7817e02bc1ce82d6a10f02bc008827f013935f603c81f10c891d7e02f806503ea35f201cc0390ebd42062e48490a0ff14d483ec5d3092941ee302907398a616a2838c3030dcd41be136808ea0db145429a47bf8f7e0e8e6a1839d87460e72834c1ed045941861a7816aa0af1abc17e50418bce17fa818c601201e0be27c5c06520623c9c20a8f2e89f3017c6c3843b882a3dba034c43b20c2105482080691f1613e482b506584260bf4831ccb90a51415e82b8f2ea0c341040348f8b087613e403290571e4d13e631e84f920c201946a18f02a0c318f420a8d431e1513e60319061082a3b447b6863d017e02f403084f91d0638d437382ff06060df47a25061a0860a7c82e80d520c206b45f050618c7241643e6505d80ca018471750598f06445282bc1390a0940c602f8d70990b321465a443b83ea017c6c2436586ca10ea262c0bf015e0b6a055c0ab09893e2e25980689987330c8994069a08201a47c5805f1ae201a409f90409f1712348184069881e030405e806909ca3e2a034c0c1017a017c03484e51b1540c6032813f2061411e2dd82f880d301a43e0904710d9413e1818f40a08f129c41d504380ca018c76650419bea07d606080bd09cd07ce0fa81f30b85405e2ff85c30ec501a602f84e900d234dc27487c1202e01a402f8d71027e01a481fc05f1b0540e628a85368f4b1e940e5881aa06b15bc2b685150a751efe05f80af0ade160c16d40698f7e01a409f903480d340e420a903b0c0a1d943b686cf0d5213cc27684d109b201a410782fd0fcd40f628485229f070aac5f0406981a602fc057806300c238d47688ead034a00d40f686a100d2195c1c090791f06018c76880611c6a0a7c3738fa5845e0bfc7d2503b8f821f3281cc7c1202e01947ac47bf8f7e37da2adc6cf05f9155e2ad85c70aad1efe0328ded081e104c20a8deb0f7e) (ReplayFast.packedGroup 6 0xfca63cd0cd0c9216ec63c51318b8e17848a385ff041e399a897c4a717351c9e1e6872691d744bc47584d711fd44be26d84d9171944b66738bc6a2570d7c301876322533e44804512789b62232892c5f908b544868908a5309b622a2890c4d709b2229288fc7230f121bf48088bf582aa2fd2601c5df180544762cc8ce7209631ba88dc61d05da17dc2ec4e4d9c9a097288cc3270d69444e2ef8672a183134486046518ca218027f4cfe90c0944462bc904b203d443e1af875a98b7316c67a50e9858e43a2886cce72096440a487c213121d442e7e98cf4a20f077c0cf4e4d8a323932880c6af2201441636286eea20716642f58630a02f0b9480b51018b760bda87fc0c70056097287ec1cb1d1943ee0aa8344a1f3036c04e477b85c63f7a34dc16b0ef60d12194c2ed185a0db42fb8329080a0c722a3c3fd094e17fc3b5869b0a8d427e3679049213e0be265cccb905f943d62f190cca1e70bb4878c5f9064143b61ab90c8a1d7084c85ad0b50c053f6e10982e51fb617fa68bc61d1a2d43a60e2838aa1cf30d431950e58bbe2ffa871c21321c30b9417b4d158792345282bd0570c3d300e601861ea1bf0d2c176836d0685436e025809ea1b30b9486750d583961c32869ccb905f53a361af8e8ca1a3083c14b50cf841e0bda866c5df17a5432e30e82ed1885430e7ed911487830f043c7477b82d61dea860c2e508fa3e9a85fc1af03660d1285dc50b21733f4c29250b585ca3f6a684c50b1a1142ce2418c24a15f17d42ae50ab816a3092854d13305f20b9454250a783963a1a852cbaf094a2e62851ce670bfd427e2df857ea13b020c7c4848f09220ef484dc1070059426604183bd091a00b40b3819c9d633ac45dc500fa01e181284bc5ed2191425661084eca11303141be4be987da2fa2843c351183d41be3a286c519e92fbe2508beea0db176c2ee8a74a0bf12a42538b9e904f001c413505da06a14f2827c5db0bbe1fc2627c5e7189d410e1588262a07f009c0148263018e3092771c0c3018a3b8a7ffc2bb03720dea5ecc15517b13fee07e82f89f8f0d5c1834fb985ca0bea7d2c3570c693e7631c862c9f2b3a045384f938bde0d7c3194f8b83aa03227c1c0fd02aa06727bcc6a70f1a18c27b4cfff0ed1323e2ef8c8e9e5b0d7488a8ffb0ed13c06899900f22291e163c285b30b6a15fc5fbcd0709991e163ba8bf70e3e1e1277cc20b03fa14da771c26300563092770cdb905b61e2276ec3e319993ac62c9902a81e706dc079816a945b0d7c5164ea59fb61812746c6d119693a063a18a6a9cff19cc32487651fea411c3004e718abe14547384e798abe41b273ad0491ce71d442d445578abe155a6dcc5eb1b71155e30a823d0aad39c62fa85529cdb0ff47b24e678ab61d92731c59920f5397e17e8ff50e45190e32181508f071e0c2ff4e5d8b1a41ea726c1fd0a7539262ae85550ac63f62704c4bb09f938067c88c729b57158c2aa4da187c614ea6bec58d205535de02984649a871abc65a4d23a246297a68dc69f0f1618ca686c3ef19b3087429d4c799fea0be2639c59318dd2ffe3398bfe98e30d7486f47e3800e1f8a635c2b105bd2f565ea857c98bb177462e4c6984060ae41314c5f8b820be262ec50b17ed314e8a48604989f12945e94c4b8c3a346a3e5c1ab0f9500e60748038989300ec8374be180b635f23a1c58d0e852f7601a8c7897b711f426746fd89a2132a153c2a70df919ae2ed8f94840b081433543cf83760f3a5b7c2b71f712a4e1968cd890db0d7c80443f580b20fd232dc0e10cb51676066859c908b18e47e3474780ee01ec6358fe318d201e462f915118ba056463985cd0b8a1d1a41dc61d02de00a482f80c5184a06e4017480783760fe23dfc0411a190dfe30e837e8f230ef424a46418a8a19023c2c5bd09991d7e23c82bd01911d1e2a2855d10891c9e07e84948e3b01ec4238f8110b11c6e07e82fc8e2f07ec11e470f97ba15f2384cf9d04e11ba603d80790af91ade2ef861e8d6b0bb418e46a58c4e1a7624785c90c2d1a162c685a88cff17b4318467d8566090a335c30d048110060fd8240815302a420046678b5e314c302464f8bae0c82321c77702a5190635a86428b43038c27f459f8b2616345b7457381c20b7a21dcd8708763d7227cc52919ba16aa27bc1ed055608b2262c0d91525116e2ec83bf087f147401644058406193a1fcc0f920390f3e23884e2874721f4447821310fd0e7e2cf80c70b410b5e026809c801f17942848d030c01001e16b8007001e01841cf84151c690e7e030805f1a890b5e259800700c2030405e84e31c6d096e33386a5043104560c7809e814f3e4c31840698d5608ba003c39f000e12cc034408d80420304612406980be030405e84e51b09001e0078069073e02340a284b3014e0fe40038063018202f426f8ed2800f034c20784130002015400382d704b6184408a83a30f7e3c0208ac0010cd204521d1c055000e00cc00080e70cae196484890530dd20f3c1fb845b08b20e8c7848e9700f6190212dc0d3082600cc073840f00aa3d4475886a103da195c32c825b212211643748f6907ee01ec32242d780aa001c2098001015e10fc7a887091e1e0a1416b4007834a034c0738405053e195c875909120f21ba41fe83fb000d10fe0d280d3081e104c00080e700aa184469187bf1e02))) (q (q (ReplayFast.packedGroup 6 0x9ac85142fb8bbe19243388ff5080e0bec1398085193d31862608fca989712a46294bc58bd243325d3c6730dda0e2a43bc341080a4632439c5d30bae0f2437b84470b0214ea3e5c61d005a0bcc22d44f98bd6119e2c98fec88af084c16dc5e31f75089626c84d711d1021e21882db010e115c223802b00320894233919309f228344398bb489f3177c63c847d174621cc50144678bbe39b45d7445788ce0f8422c83ed08ae0f3416d8087086213e43e58877141a2ed45b08b990426128c7ea8f731eda460c3058d1690ef13442ef8c790c9216f423e86c51746280c10985268f9728745e58bbd042613447ea44f9877a309423983cd011a3f8c30e8083175e284c5e48bc104263f547e284d50e7a23f4357834f2132307c01382f316820b3487084f9159e164c5e291452249119e16d808708ce1f2c247887709722ef243bc4a10bbe134437f47cb886217242418c25018e02d43e58bbd141a2ed41098a9305ba2ce416682211d351f2e23d85df09a231e2233c5df08622ebc5cf84671a8e135447e4467a30a0b6c5e485c90906309406380b51526284c5a082dd059a3c32043c08707d611061de8446810f3f8c21884411896111422380c708ce11cc01591930bbe021c5de8e711d61021e12e85df0eea3e4438f8f81010e39c46dc8ba6810f19d435187750e3e287443b8b9319d21bf42298ee50b72120404380890f964322625c44118c216042ef8c4b177a39e4758ccef1771312e6308c4b092a03f42ef87750e3e19247fa843118be33a2625c581011a3f8c041843108f617242e985d7090614ec29a8c25018e02d42398e4d08ca012c04e8f8918960d3c0fd8fe7068215740aa819106ae133424b86a70c161e346398bcc98c316047f184d123062ef41a78d171cf22ee41cf859318c239e45dc85d30a6a2e6430585651ec62d82220c5df08622ebc5e484411cdb2e2c2698b9f1a8f11f47d54441975e160422088fd09aa39e45e28cef8ce61e1c6dc44418b0239e45e28fe3069e345c1cf85930882318624791310c1614d2220ce79178a174c29a8b9f0aca39b45b342db8bbe351c22082db079a0ef422383e118c2134467786490d8a178c8a18fc509522daa677c4d11d6131865068bb516c212a47e7860485b7351c22082da90e7084c75742db98c2411c4398c610696177c21885d719de0b6c88f4cefa14a314a63cc6750d4e33a2630c4d1141a2ed41098b990bce3eea439c873079a318426883bd088e0f845ac90f498c328346308bb490e721cc22391930792411a439c873092a123c07e84a119de134463c4cef941a2ed41098cee90e743942689183214a21ca63fc5e721991d6e16682130eb511066a3844118fe404a758d01913dd31fe2c083eb06963ac424a848f01fa128463f913187d612542c0808d0baa14641e5916b184a03c4062916d02d53ac62c083eb069602347f18083086211ec2e485d30bae120c29d8c250dee031c062847302aa192c726846522ea06441a08f89092e0d5c0fd84a10aba18143b28eb10db6134426644419a8e1104809c44723260f241de904698ff31fc29d44418b020fac2208c2507920f2c24a848f0a7603f42508c7f841e399a220c3eb0b02119422080b5011a020c8098495091e03f402484a12262312c04e8107032231fc016501387d6160423280b50bfa174c8ca853a9a8f351c7524fbba22a3e843b285bf1fa13a965098bc1042633bc07e8c61079a3a92630c21318c23f142dd8fba9d4b125c2508b9f1d4a179c2df8fa09a8f2ebc2ef90131a8e11142238b8b018e00ac1e483bd09a609743248c2d1fea2b3c17285e905f22f4c07e84a10925351e2c08d47184a00ac00c83cb043e451a6a3c5810bc60fac06380b51c9a11946168acf2332174c24a8d472337012404e519985ca16048a39197841e430a809cbaf2026111c5c583c9077a134c823501387d616045d785fd08ca465c61283c90796411c29d84d5232a404c47e519787d616042fe80c7016a39348ca91470ba614548238bc509aa17946a388fca32b012c31f8c4a9ccf399c302519389ae13445c1465186ae19428c8c7210c69460e26c84d111ed44ae085849690e7178c2eb85c909a22ce45cc912b0bfe2b1c3b191831f2221ca7e7cfcf0ec92fce2ef8bf296b312942548b58a27b084c89e518f89ae13445bf518d86561ad28c5c2131231461e8c384d309a22e328c3cbb109ae2e1267bcff519ed46160858494a3070d3c1a08405064a1ad4096810b026a067c22c849697772eec268911d178d2eee88e8bbaa2ff17e428e85d8a2fb2edc2688bc291ff084c49048f991f22ec426a88fe91f3134426c88f8a2f7294c2698a62a2ef10141a051458ba617248a25175812e0fb4232516d81062fa401683bd08ca064424a516b9fbe0d0c15d825ca2bf29942688a6c9153457c45484d514c5457e26884d9114d31e62ed8c78a2bb2b2c2688ac2a2b3455c58f84d31665455e26884d7163945565c384d3175545361098916a2971704393514989a2222a467c8cd09a2233a84fc48f092a128407e85ff213e1d928a2c23b0ab942661a790992139351e1a7848f092a128407e81910bfe3f7c3b282e31a8d450e2ed8bd2a2830d5c1a250478bb619247fa848f092a128407e9047219944f632487279fea1b1417d87270a4d44ee1e68c5aa2733e7c2ff513780a2) (ReplayFast.packedGroup 6 0x3f462f84c890af0f941f58b5509da128c5bc4191810e0f941f58edd0322215c63784d70bbe36f63ba8f910b1a407a637d09b1cb9312e2878599187631ba42bc4d10bbe0d3c2ab843318a612942548b4c8323178c2ef91930c921d9c5ac85fe810f312c42b8edd0bbe021c0c8858d132217b431887870ce61cce26b898483232ef48c987750cea3e443548db909da2ee4250855f0bea39e43138612810f021c1a78581060a118c03e80972196163439987c103211cce31f885f1c9a3f3c56441919dca36f48a381910e65432e5de8e7909f22ee2625cc4b1db9430e2c686310c6e16dc84fc5b906ae15ec7cb824721f542762af8618a03318ec32a4c4b89a2177c3ba871f0c3e1abc7af8f9702aa19d4354834f200e13b40e284a10332123c07e85d705f20d0c2dd90ec90af3b7442b90190bc6177c625858d203e1e1c3c486730ece135c2ff909b894a2dca84cc1c5026541ce250912a9897177c8c98c4b16c2411e08584b7092d40ae085910690af021c76e85fd0b020c14231863f20322e7404b807d0b02215c7268ee523322b1a80cc4d1069e178c30087650ec61b3c36d8f910c6a0d5c7af8f9702aa0d0c2eb90469ebf11ec2e08f5ea02705541a14edd9dba26727fdc5c9090e184a7fbc55f17593f8e1b691189dcb174c28c85172136125276ecedd07d626ac2ef834f0b1a3b941f58f6389a6261a76ec9ab173a021c7f885df069e163476e8ee58ce21dd434f8f910e3e3b9433f8b749dcb16342198fa3193e15e412383570b7a0d140aa8f989dbb16342ef84d3230e2dd42f6847d0c621e1c3c486cf1dba45641948aaf05ca1b64283850f1712157c86785389dbb2dd42f686310f1e1ae44fb82cd070a36941ab8877155d393603e90df185a0644726849504b23e226dec497092a182c60a470f8866134c38786710eea091c34f8f911b7a0d02758c47b091d351e673860099d3437c616836d031e3934158813299cf1dac63cc6530d0930ce62a9114983f0bd42ec487385da30ca271c5590aaa0f3e23b8fd8810f0d3c041808708e20f3c27184cf818607047fb43c98b023b72182c5811a2d02361ab8876810f02340438873088e00ac00c84b92139021e18284cf010e0f245078b9d8b1a2cfe8399114879310c43a14305899e3f8c1a780870bbe10c418283c910e611142398e710aae2cfc26b86710eea1a7c7c88ce7158a2d762c685ef0c612cfe8868b8090e70d3c30e858107d63ac431685350c16123c24b8465032221ca2abc4d1167d0f2604384cf060a0d3c2ef84310aae0f2459fc7750e3e19c434f86fd19d205542de85b90afe432412391408aaf13441e4c58d1f9e2b2455c84a520f50c162ef8431173a0f2443b835706e20c142ab86710eea1a7c6a3455789a23f8c7388431223a2cdc2c682cd05b23c521e4cb9d05da0d3c2ef861d0c7e18b42c08445088e031c01583c9079609742ec83410bc20d5c63c90c8899f0d3c0438431167e2e7426789d3140e155c4ff879188fa30c42634557940e187426989f70b023b9460f8a14899f021c59f8b9d099e177c3ba871f1f22187c35786710d3e0d3c218855705ca2d743c84f5f9ff612525aec2e50b020fac75890cf0a75155e7b18ac0899f021c59f808d1fc60d3c30e8431099e307c2c08445088e031c239802b0032155c84e84b520262e545d68f5f16b9404e269910d1711374656084d3155d2b3610790d6899f133c043858d08622b342228447230e02d4239801907920ef42f180a1213e09ac6e84fd58402087a267c087167e2e742678bb115822eee17290c2899f021c59f858d173a0d3c041843109a62eec1ab8acd088a2dd4063847d1fee30c40aa84ce959b021c59f858d173a2b347e7c5ef1fd92b362c0843115a2178c886901f159a1e2476e87671ef617fa5ddc4d31776461c55785e305ca3f525ddc58117763b747e782e50bde3f563198fd19fa21e1a7e7cad11ef640aa5ddd11d17762b348cc850722212e766168b9d088a43fc2234ee5a3323ac62e99130973b0fac2c0808d21be30b40b38e4d018e096461283c922d92cfe1a785df0c3a10c459f8a0713ca3ac422389f707920f2c26986710eea2e7434f8f910e3e446c7724eb18b020fac316863f1cf244345084b3f869e177c2188b3f0ce21dd434f8f910e3e3ac45998f638b1a15f464f8579048e0d5c2de834502aa1332758c4310bbe2cfc338869f0eea1c7c7c8834f173a3ac4772c57d193e091c1ab8ee4973b177c30f86af0c3a18fc5ce862d05ca16043c8c2f9088e03f41e487909d6310c443b8dbd86ae327a5cec5df0ce21a7c30e84310c7e18b42c0844707920ef4823912d21962b4259fc34f0c3a10c463c8b3f059a2e746de835f1d6136f66de8384973b0b347f18b9d10ef17dc176834f10ed2e76218835706e20e1418286ed0dd639c48248f9119ce2e742c685ed0c6509c61a786bf0dde0e141c58357038a0d040cf8247010a09c259fd1590b020fac73c910d167d3b961a2815506be2b045ed8aba9d632b042698aaf0b020fac73c910d159939b625c912a9b7b1bb437590491a8f3e4464fc58d0af216dc3194389859a0d3c35f86ef04de09d412380850682067c1ab81c5071131e604684310c7e18b42c09187088a111c8ac85e3018e02d4239802b00320f241de858d059a028416e909d092a427c6de84a101fa)) (q (ReplayFast.packedGroup 6 0x13441a08fdf06ae055486485b91f2d26f626885dd069e2d7c5048a030bda43241ab835f13792d7e26885dd18112c6e0468a2d200a135c8c98b7313ea0b762c685ed059a0b72516c34f22ae17745af85dd14122cbc2f6847d0ce62c6c864872d0f0e05541ab84ed1b7218c41a1834509462d242c485cb0baa10146d58b16941313442ee86730eea1e1c38f868d0a16163431b909f0c6126ee33982598dda0e42046c08d010e09640aa89bb1412348c5168a009a47282426880871de22e8c52e858d0bbe348c33988770f0e4002778c4d10bda45cc353878d0cea18c42ef858d14e52826043834f14122ed453282cd0b1a348c17685ad987616b24ddca3d0bbe26ea139c35710ee2b52046c25902aa0234139477d879a149a046c5dd0efa3bc42688a2d14061634811808c9de327f450685ed0a16163431887870e6e39b41e685228efb17743be84d11ef11df61668087223e1df42f685ef14b2400c778511f94d2084c0858e6d237e0f342eb91aca00b1774339878710da3bc67788b991572163443b900186ae18da778c5ed224618c41ab858d10ee2b1a139c27313c2278c77889e684e7177480084d1167209cc51c90039cda1e1c10983cd0e6e3162800cb5f1ef31dd438f8f9708f646fa778c5ed22e616347bc4b5fa04609ca046c86d0c6e02344e74a2d8bda45cc353878d10da448c31883570b1a26f643b89d68efb163416ed02f0c6109ce594882b1671096612c84dd069e021c13985df05ba285c504877d14011c262c683718bda304216ec087069e096426e82730bbe26ec16e89bd145a348c864835f15a90b761a785df13760bb419588771fbe0dc4123810b235612e480282dd033a021438484d1172e2d7c16684a31de1348e2ef89bd223e28b68d9915c937b17b42f78abc93772d1c5968b350efb17b42c684d1182109ce51e89c314ba29cc8af85ed059a163431887870ce6334c69090050ef9096626e834f04b226ec17688771fbe0d5c123810b1cda06741e6808504e6247c2ee8cf522161cd42688f91224627f217dc21305f526ee8e0834f18260754801477b90da0af680090e084b3177412c887706ae39b469183cd19ea1cd47c8858d0c6d09661a7825906ae0d0c1a282e305e6097415882bd137628b48dc877a937726ec2ee8a39147e287c51b850b16ba11f464442598bba0d3c69191c30ef6470412c49bb8bda17bc512477b8a1617744df89bb137a17bc3bd886c84b3348c8b58fdf1826096405880c505ba168c8dc51c38a16177451c8a1f146e17bc804877b8b1a11f43c390490eba1dec8db51c18bae46fe08591bd897212428ddc3cd1cd946e62c682cd1e29346e68d91b78a1615ea8dac58d0af546ce1668da49a4729a469184d1204531f630e8c7d22d509ce1098fc504e61ab439e4709859a1c228d8cbe907ba432a0d1c1a30b5d46961668f87234a0e128d7ccdd0b5d3266338850b193130be61782f8a35b2ed450685290d8a0e228d5c3e1208d46a62398d1518493ef61728fbca34f0f1c0e650bb8bba42ea287c5e70a1d469632986f0a3470b344b351a18b1a30ca3aac2cd0ea9467e38f84c8a33b01340ce519987b614d28cac58d1f2546361958618a30310148bac30f068145b609c861698273f7c6098342a2830b342d54c278ea2309a898c919059a25a261dc7510e9e41247c886310c6e16dc61d512d8bde447e2c68c118ce6304288ec2e51ee931e60fe8c78a233145429c477b848e1dea228c43308a144460cc819d01b60282620c5151881443630f86af05ee16ec5e943ef8b02025c1f78464899f02dc2674fe980fa020c230450f8a1e162c2a3401b80fe006c87a4ce9a1960d023c8c07f016e02e41be90f4872b01fc011916a810f0e541f5834f19d2021c26e87911a2643ec08584b9220e19cc39684f1038a067c64080d92186054c1958c3c99d3021c1ca83e507d633a43c890fb21fe3fa2883c10b200a32040ce50ffa1fe12a42518a60a1ff2934521c4a514853e5653584a514b10e567368394982b123c3138c1494a710cc7b3479194c6296c5298a6f22f610cc3c8439582160e52740ca6314a63e645374395872a125c250808721fe43ec4018a7714d6295c2198e8099d329dc5358a5708663e52401c5db18a50e56182863f060a16041a7810b03be125c24a819f0332174c2eb8093228e14d44018ce9187a05248c08395068133a61938ce8a1ff29bc72e8a70a1f7135c2688a50a1eb0d0c1a28081219543b603f8081068943961a790cb005a059c8b550cf941e45cc5024271859a09c2865c2f305ea00b2861c1dd033e03640a5509b8a3208327fec2ab0f013f3e26b84ec9eeb177c7fe4b1b8eea1c7c8b984cd163610cc5974ee582160d3c0ce916b200a005c0504edd89ae13445564e4d94262d04166838498f30ac412e4c6f8bce17a455d495d8eea1c7c7cc485789ae1bfa043c4dd010d155e21985568f9710cc3a1419180b22572043c0871dba177c0c8885718de1f2c26b8c1f98f219c2415c5ed0b1a18c23e5c3f107ca0f7c1f5861d170a20ac4178b4f0b1a2dcc2518f751eda0e7c24385150bea307c3e54c6f8bbe13441a786710eea1a7c7c8871f2185215e04383e507d63b742ef919310ae2d845cc8c5f8cea128c1914857879a177c1a7861f0eea19d4357871f0d52215c34c9007010a07140cd819f02aa) (q (ReplayFast.packedGroup 6 0x44b2301c233011a021c53a85df069e2edc8be89f3174909ce61a83848467023411982e305da09cc3018a6f1792284c567821305ee1abc3b785e90c01180e11985d70aae1c9c301850b04e608cc17685dd10c6274c5038b9508fa27fa431c2130e9d1c9e30182731379180e0468273046629c450a82ed15a216662f78bc684e708cc2eb82730aaf12845f2427384e608cc17685570b32180c2688ac721d62832301c23304e6155c2cc82ed05c6177430f86af05ee084c5e245998aae09cc11985d7011a28745de84d11411155e13985dd011a29dc5058a688527298c2484273852608cc17682e30bae180c2cc87270aae09ca393c9fd094a33422ccc50b0b32134477889d11576129455c4603852602344978a4f1cb916662ee913c85f70b8c7ba42f58af2341c26542938a1608cc17682e30bba02341a7829305ea27645028a0f0be611f436c87231636433a17ac34f011a177411982e305da142c14985d70b320bd417982fa8b3328bc53085f314d611f436c872316bd0a4e04682930a1608cc17685dd0b32276450285f32182283a2ccc08d0526142c11982f505e60b8c2eb85dd05f7084c393864909a2218c42f918717d200b41ee9184852702346048a6a8467180c119829318f90b762698b8a85270a4c285823305ba180c6318c2d048e10147f185e10bf20bec5088599199618c217dc2dd0526180c1198c63185a10147f185c9048e084c285858d0af60bec3a24c639232084c6378c62978f084c6d542938c0608cc0468a1504262ec45d0847d178e2b442f98292978f08cc04682dd0c0628541098c2d080a3f8c2fc8bc71846431488142938a16177414942dd8c0608cc16e8c7d811a2f240438ea492bb134c4ae4a6381fa3dd216ec23312320b742f186030426318a516c5d30906138a21fc51b087d0b76119808d142a2d0c16e8ba093e711f433a90970d4e0d5c80984c893d717e43898f9108fa127c31a81111c9d27061e68eb08c07270430182330bba296c531847d094e291c8d5917b1dca05547d48e80938308cc5378603046626f64e08a5b0bce26f238cc3dd0929180e119808d14e1114638c849e84670d3c119860309a2114451684a518fa280c2f185dd1a01155e25484a50bba0d3c4f591ab0aae27ca680c2132192192433a83571fea1a9c1a182f702aa17042644c7d846628b425484a50942114430184d10bba31f41a789eb208e042c8d59107092227cc0aa847b12b931f625085dd042619247fa86c505fa3164629c0fd202d2f165e289d6949f129487f907309ba46ac1ec8a4f088e294a5e8ca5522e52ee6248818d18f911461198a2d094a297c1198a2d0c06023425284d10bba43fc83991ab079a19d452786a308a11e0e2f18782945b180c13982329417134462942738bc6134413946038c0608cc0468bd1141612944c84a0b99a230b42028fe30bf2282c5068bb9042614246808f9f0a49282e2f18a2d0426398c5054cd18bc63e542f18cd09f2b28347ed8ac699a32aec48b4bd19f2a39745344603922e180c10982db0465180e3018233069e0e542ee808d0c3a1f9c7ca8a6914b2314c87d8bd117d218143b18f912206299c621917f21c92f462f1847b0b922f443c4912306ae0d0420283250bfe04445f7ccd10ec5274610985dd052611ec10985e905ca0bdc36986af0d1e1dbc2938bef0bfd180e30182331de217748178a0d13a227f428582e5094a2e54662847b01fa44ec24a502f9de2084c6318ef1158e42947ed4603846602344df8f951472289c301876b1a47194c7c34a098bba084c32482fb8d8a3fd417e82f701fa16fc3be84948467348c268808d0bba0d3c11986490eea1c7c504824705f605548678f97042611ec2de914a85f717743398787069e0d0c1ab90970c6a28142dd82faa02f0f3424b423389a2177453b8a610a1619d435382331f013026268808d0bba271c6048a409b57142c1728b5d0bba1e1c3c48dab0eb93bc62f385e9157139361e686c50a4d348e04689a49997412c2bd4bd3a0de46da3a7c74f0c0926f64de8a2c972b17a480b4abb842628b62ff874f9f3e325a139c5dd17a50236139808d010e269a194cccb0e9d09ce139808d0652284c5378b4104262e7c2f6877b159e21dc1ab86350f1e1ae472649bd842624c235ac2ed22ee1ad2149c2e505250ca655d83290a1617740468b95137a28b44e049bd811a264c2f68d23042626f2691c08d12612e562858a63140e2e5456082131de21e245ae4a2d93fe28b44e94b2ba20a0e1255dc08d157621dc1ab8b2b12320b342c6902f0c6d2cae4f28b2b1476084c2f689bc9577142c2ee909f1576270450389ff13a6163423e8f931a461e2255dc2cd0b1a40bc7c9867f1575427e5998b2b14762a54516c5ed08fa28b2802c98709a62672801c097033d3de63628c229de30b942ee8d231b5711ec393408d84e60232691c2e50be61b625afd1731637077c0858a5582aa0662516c2e519122d724dec58d0c62431464b4273952617248df408d810e02344de918f145a2c6c52a82730bbe1f2c5394273869e19cc2ab8787174621b4139912294ab2ddc52a85ed0bbe43241ab835f10ee2ac258dcb970bda29942ef90c906ae0d7c43b8ac2945b2d1c59087cb166908ce26887750e3e19cc3c385ed224645cc119835702aa0b8c1a149bd811a28b44de8b1a9413) (ReplayFast.packedGroup 6 0x2fbc8204c6380c601842ea85c70641316636782e71ebe170a434d1b7041e091c148444990d21122627c58320fa14ea434cb9d10d131261f28ccc94f3026c53c4c3b8b0a343261ac581228d30be0688c4897af135c5eb4b9b8b062e6a614c5df20d9292e30e8a4a984317dc7c7464d80b21932604c07718512fd62768c210c692fa62ee8672978f134c3244bc5985e283a5dfc299052e0b4c131446380fa020c2314779823a0c8200dc34f00fe020405b80b90ef2006a5dcc0d901412ea61ae90c8974b0d4c0f1819e838307041bd4b9b8a32086c29b4b659df2098a5afc1af20392d2e016816721e92c6e0d98c12960b01cc0a5443785ce10da580c3eb08c90cee123815506752bd61338384959f0f7c241849495772aec58084d315e92aee26884d715e52a7603f80811fbd29de314819e94bf020c52f4a7394e63b7c6dd826b1d3129ce539826704da36d2539cdaf04d23a3a538c35f06ba272221bc35d06710d9621e802f06ca10da537c249066d29ae1ab866a94d3009c5824a5f877a00b2527c4470a2e0ef429d42bb8576098a1b2c22706c9292e0158027203a416c0628c25005d28fe25984968da31b4417b4a11857e08fa373cf151d123b6c6c786e71c79283e1ae8386825f059c07d812f03311146124845093a317e44ff85d88eb71d6c4e84a0b86ba29ea4a8c951210624f207bc0f70bb127fe17789fe82cb018c05f8164941306fc0a849ff85e200b24a8c35f06ce25424ecc0070f7927465768367153927161ae863521420cea43bcf89005a041c24841d5833e06740ea901c90c7026c23048278bae0c7240dc35d21591f6e0f084fe8eb70d7c1ae8a8a8d8f1b1c3c444bb8bc612ea387c1dd1f1516b60d9837a899f0cac18e44518cda0d747b4439585ce0b945414389995a445215ec2bd1f250dce26990968603333c603416580c202f41bd831a8127024c250845102c9082e2c68fec82cb024c250808703260c0410585e30b5a05943ad420b812612841b9830105da082c5a58a770216125c1e68a1d04260e541c4420b810e0bb431c820a86030dcc176834f0b1a0c021b9c0930942021c1b981930e1e133c3adc9ef094e280a387c09309420dcc0438193099e178c0b285ad9496129c52f44cf8bc61284085913b092d0dce04984a10bba1c3c267850b06e627a44e389d906be0b942f78c1b0f0e1b3c3ae82f908f6218a1b9c4cf09420d3c1b987db0b3216b454e470f81261284043834f0c3a3e74369c1e110ed1a1e83182f68127021c04984b308a3021c138c63d1ff1024e04985d713fe2f920ebc50b19e5024e04989ff03ae042c24b83cd0c0a1d9439b8cf51f8a247a0ebc9ff0126075c51f89c50c0a1d9c085827083af142c08584970c0a0f34681419387c2403424b848303ae189c232845d032611422bfc3cd225511466fd84fe83af141427e81931bf6117a0b2c2131f750446123857e8127209c17681d70bba0d3c0498687104e0bb404981d713fe17741a7870f1036042c24b83cd18b21a3c362867113a2134c4fd8389164d024e41382ed03ae27fc1a78093143a29dc5a58ba9042617b40888164872b1b147e2416584260bf417b80fd0b7e125c726838882231b4c36684071f2209bc61a86348127209c176834f072a075c4ff8087021646ac0f08491092e06640cf875b08f6120c1f681650126439427f84e7203611e48a2856700e6052c21d811116b6163422848778c4e1412387ca6b0e1e295a413c9ff03ae0cbc79747918906161e1ee848e86e70d3c2eb848f201a2fa41ee88270f22432a0ebd1c1010e18e44ff81d704171414043834f0c3a3e742c3887706e618e42fb8617061e28242738479177218e42e9820b19f6406c8574a0989fa021a105c63907c2382424b901b026e10aa0ebc0870c720d3c30e8f9d13fe161c0eb84fd02ca139c063847908ea0df42828341031a101412e8491092e082c1f08ffb215e15aa4ffc4b3010d133e56d8b4b06be133a2bfc4310afd1a1e5de8ba90d0e2e4a40dc5dd131e084c5028687141d1f6e52085ad138d1d6e43c881b0b5a1f6a267ca1d14ee2b6c3ad8b4a83af021c1a78c13099e075c28149f38ade154a4f5c1e10a09274659d8389141d26f615a837c90cf17e42aa48658b1a315430247138e6e39ca2d6c2cd0b1a16b2180c3010b511a1e26989f28c07467c3ba44518bda114431844bb8bda17bc55f43018b1a30ea149c5f50c7212ec80a42338bda11f43438630811b18e425d8504810f021c04682330c062f0c149830122aa127e5cd84a713a10c061198603010e0a4c43388650602175c0468bc305da2b2c2f482e314da331407e849522aa175c8d84301810e08cc04686031786178c5d5834f173617fc2f187650ec63e441808bf50c690c067c88bc12092312c5df87130db6178c2ed847d17b6127c31a901f0ae20d5c3ae8341060210144f58aca852726f42508233010e180c4ff85d705c60a4c53649ff8466021c301808d1786176c1a78bab13e62e6a4e8d1ab16c926f611980870c0602345e18a6d18fe2e6a301c233011a021c3018bcb13a226f42688bb493a312945d149bd810e08cc3018ba3010e023411986031796179c8668a728c0708cc04389bd09a2180c5cb84a51cb926f630185db1b79218e07e84908e4f176c6274603810e08cc0468a750bbe180c1768ad722fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c035431981aa19a207bc1bd024103d618c812101ea03da622d05500d530761df8c4495cf11c48594ae58ac2160c81a409186aa02440cf4a8789222f9460e4a719e9e104c6c149db93b62a5c1b38ae693b70d7c1ae8a848c6718cc1af835d150d272e53889cb06ce276a54aca9506ce2b926cec34d1b3936be6f8844f1b2536ae0d28499023136a6073864c98f7320c63d82969b3b0d1c0dc83409b1f28a44e982131595362e1ae835f1505356e1b38bf494170d7c505490f924e243c4b54d5181c234b6023807288a3084c228480d8b0234b20c2c6750d2a061203fc249010601f4040807f011236cc6ce843302b620326a0c07d00fe2002696c3eb08c5213e2578bf89067213c41984d1105d213e26984d7109d210e421886c9a5701f404086270c520a5a684c5dd1a1134a62c28fb09a1b134484b4d0789b243525e2c2e7178932c66588dd69a0736a471f81791bb534062c18cfe99cb072c5d3426b810201fc176834684d333941348d2904ce34b2134c26904d6354a67dc0bb0172168c7384cf386ce4322626cc4d1a7533966958d5104da356a66ec2df051d336625a885499a30fac83e8c34999f136c3394ccda27233d2467c8cf09b213545994ccb83be33160858c2a85bb464c16e8bae9987160c1f88cd8995b0a5c06e809e9943146410d8c34993f460c47e84d5175d32262c183eb1fc9321626c86728b3b45e42ce4c199832155208bc0e7022d08c60f6823098ff462c4d34c7d8b7e0bda628d0510a4530ce0f6822e97ef17e419242f585ea10cc7d185bd17ed0bd621984d305e92ffe173824906792fbe7638e2506063c7a27bc2c709ed2f8607e91330942403a5dcc257068d2e566aa84151d551cee00b873a95d316041f5853495a3160c29b4a9987d6123a535c9ff224921e602b887894c7035406b8d4e90f3016402e8d4090d3034c737401f8056008c00f8017069e33a242fc1fb055d209e2f38fea808301045dc450d80a2123a1e8c36705d60cda006c47d1941001613680d1001a001435586650cee022c617821909b614341e88c9a8a7b160429e46418b92209a319cae906ce2a622d9c46d0c8116c62d8869f0af2327c2d990228b631e2c33885b10c65210e6c88ce4908326cc47f8938907301147ea425b807609b412d8c2e819331440644821804a0fca408c201055d08be14f822e90030d4c0cd47e781e205aa3f1c3b908d20ffa3f0c1bf1a211f7e175833880d30a9403447dda1a63f123e0cec306063c5a3dec6390a090e4e28a83928573080c15c823c88df11bc1e181cc80d32f8403447a58582090a3cac2c70b5d1d5e2ef8b948e5f322431a46c18b1a407c5ae8ad08ae316a466e852283b307641b781328aaf084433645458bb6136c5ff44f78a161a3c34f88690a4913c62c68a6b075a0b1c619449b9cea15e2224c05314bd110e2ee8c98861317bc1849008883f09540434343835e05a218bc207048107ce10281cd234e00ac18b824082bb0f942c18ccc801f003c010c007096e1ef2007c00f018202f4272806500c6018401085db0bc6057430287631f220d0c8918f611db238ec6ea88410556126c2a280e7035a044c0f98756868700840ae800f083d057601085e30892003c030805f094a20e40a584d1038a180439784f080431124007806100be1f04827814b038a217c008c4d1200d003e00784490f8200443f288491072134401087f70bc603f4642402180c60184010815d06ae0c94176880106ba0c9c408415da0221e34354810b064e1e6440881cb09e100860318061011e0c6a008c7c1209e030405e84e50022008442f80c1017a1394075847d089217b43e080fd021605743fe82e5196a1b347c8871f0b8618c47c0857110f103ae032806101d6388a0aec7c1018202f4272844902720c9c3d284431d0d03ae79b84991e51008600885ed089203f405e806500c6018400e84a51ec23b6471d849b17de00840b9816b1cb219bc344904d0f0613dc85140218bda112425280631db2018471d80651ec2126c5f7801101fa02f400e810b02d639640d480eb0cde1a0c83b8cc302b900462f687c10892018c3f887e7094a11f476c8bef0fba0044085879480231f9c22480bd003a05cc0b58e5902b61f7c86f8fc9214e1f82007c7c1002200842248557094a204401083431f9211240088557094a1284030805f0fca1e640a581cb001e03f474688430bf21fda2abc0110042172422486c10aae1e92360c02100220d0c7e484439092030405e806500c2139470184991cf90d0e00885c90aad0c8e6c88a0e8457135c3394055869e0d0a010c7e3002340ec06080bd09ca1724057806500c6018402f8055004200740088323081e12dc8068ed91c76362c7b08be50886027c0b58f6b1b9e396403d83b908d200c406681a900d6195c37d90910d820ffc115866e864711242f080070bfe20843b684d106451f8e3f1903b08921294250883909a2003c42185f90fee0b9453190809083018c0308ed9060638ea40fc15b22e5003e003881f00ca017c250842b000e207c1e683e5001e21023f7c2e706711f8e81d84490fca129406080bd09ca1f8c03180651d9e018471887831e520c0c19387dc8fc711243f280c1017a139481d84a50fc6018c76947e38bc215143f785f90fba2fbc24d80611c7612dc3f145458a8a41ea5f7c7830606) (ReplayFast.packedGroup 6 0x161a030c02704ae2d7a010c0e318d5003e11d8866800f0084003832d00420184007405f81fa40c2010c7cd0042001c007805f1a0a0c9c07e87ad015e1ec2144c2e71d11059631e83532179018625f805f800e018402f81e702a103ae7f784b1210102fe2c5914080c7160c7d8401d86b22bd47c2400780c6001c00e832b0f9a3b843e24063800e007419587cd00c619ac2c687c880c700743db806300c20d5c5fb82ed06ba1eca00ec01d13b102f67a18e2a803b0074003832f011a003a057c2e51f89007600380bf0f8a03ac0038139017a02bc0f4913f0bae1ec40e2814510aa213c80b83cd003a05ac0b286ed0e6e40f43cf87ed106a07d626d911282cb1edc1c8838706ae0d643d486f90f6503ae030805f096e042c0a581e1001d02fe19785631bfd01961aa809b0b0a0a62003c00713b202f4057806100be12dc1448151021607a2003c7b7000e176c4ec806300c2017c25e8151038a078403280bf0636193c1ab900d0f320e1c0b28828817f01943f2805f00c2276425e81510512071407e87b71d1a1fda032c9d9097a07d4075400793b2001c030805f096e0a240a880fd038a212400387f10f6e01945e287fd101e018c030831b21e60d5c1e0887480cb1edc05f80bd05fe0d7c1be806482cb333c376406580c2019470f84991e35001e0318061000e193c631911b02c9001e00389d880cb019403180610f8103062fa8616800f1ec43db80070ac602fc05e837d0182169405782df081e0d7c032806300be3b9c7908f171ade3b0416582cf0b65001e42280bf017a0df400347c18f82389a003c00717de1fd2422c845001d2fbe031806117dd4086028919c8bcb17942f4894a8513017c1444f558b020fac83f4c158aca0f9425a8c150c250de62fb83788287037c0a18d2d092d3d362e484b5204136b628c81fb0a6d340e63f89309963340c6584d9b9b3605e40bb8ddc9b37364c0ba8dac9a07340c0be81751b35113e6e38f55089e3d320d6c1a5035a39da6d1c07500f6368a0c8c077032116c62c685b0a03f0d341a05017895e125a7a5cf8909290ed61da90149e0b12647824f439e8612647a5501580ba11b4858501383c238f207dc5d301f5404631191510529403e2c28464981f0694089457b92420b344b843d7808a088a005c00b07ad06d628281b509f9099e30087652092303c133857a9c4b012c1114c7389ae449a1a4ce2506911d7e040875e87830f046394ffb8b9617542aa4ff9878e15727f2c4b315313f6e54c85d318693f5625b88549f9317748854e318c5638c219cc6dd0db60ce42e08f969f8b17a48184e7f8bb639fa410c01310413eee2b090389c530d747144fb5865e05327cfc6290a0a07144214f9580fa0a3a714c381070d1406096850091632e6c8cc45918b220d741b388b08ec303343b041ab835606a4714443f881e01aa07dc0fb087d1f7e1ac87de94db072c50748ab94da22ac0e58a3c98e3083c6384f8f82ea283a7c5c36722453e061b39008893b11f424e4e4d820a04340164a6b823a29aa08cc1a502310036269800c8127147c0494193895e064a322c63b0c8921a61958e4c83b303544344025864e076200dc025003539be0c68e6e836f06dc8224b4b869e2d2a5dfc351177d3dae2ef910c8a8f179c2a34e498bea39221b2c61d06c9006e009801a9ed3135c2294f6185de45fa7a7c62f08c13ca606d8ad8822b036c08a4c678566319a1ccc059035a44d21c7c38f073218b2327c5c90c9d29c67948a71082a10446bc4f299eb23d3420b8d7a9e3f12c431c84fc9e2b16041f1845c9df30afc1214bf9896e2fe2778ceb1067933160e28cc49ce317746034d259a4a021a1bcc4b906f134962c28d168e2f164c19442c18bea39c4692903905821c5a772c4d90c913b7e217872b08593b6e195826c9db3072c4214ecf847608326c8c1e11b213b1e1668d109b2312c43de4d118bda0d748b18d910c691dde688877709213b0e1ec848e98c312cc5f24c5589aa056c3014c0f98aa18025e6c5db0ce5295607e8a548d57145461a46458bea303a30ac58517bd09b62b18c608257157c30a403b8b1a164c5e6400583da016c136803b00ea1aac00286650cee19140958c2f042e0ba426d80ff1ee91c4e2c6871319e90ca619485a88ae3164c2b84eb180f243ba265c4d309953aae15f8340997317dc54941f19972308a034c1f100d13806297856a8e6b380439a4c7d80820522347c5df0ce2187c34786af18f93a9610987370d9e31f663e85249d3312948204e8f86ba448a0cbc19f032e0d3c1fc41cf834a073a343c2e70d0d1e962a587a49d13179486b43c7878e3f625aecb5d218a33d2740c58d236d39f60cd8049033139d6027804b033939ce05680b703d11b862bd86e1066d39be07881af02d5027e024809e9523206c5484e6397ce14e2727c5df1f69393626085f70c3138fe26d861e9c7b0d540cc4e3b89b61922718c46508c20ef46124e25a0c20d02711c6270c560ea2704c5c90bae0c7a265c4331862132a2b8c5090ae130fe0318c3e9c07162c2d44dfb8b0614ea6edc3cd086229e21e8c24907a1375e2c280869b7b189c22e48638b0a218a636c5d50b8e0c72632c2c318d931161a983ac81bb037413d8c64987f07ec60e4231846200d462244218842153c61f840a9b77098c37c825c9b6b0bbc8a2917e8cd3)) (q (ReplayFast.packedGroup 6 0x17fc3b686a902161d5c668820f216a300451c47578bd245648a141d78bd217fc3b290490d9e1cdc5f5875716262cf42858cf5192e075c1e6820f163e04444f247578eae17a48a184d116691d5e2f487572286134451c4beb97d628de82383cd0e6e1b6c67a91ab16d22c8459e8b2d19922cd24f0ce8918a639fa2ccca3713c2166459642298f62175c7c2825704523f1c80f401da1c2247c00e895e9ff72524485845712453fe64a38acb11013fae10780fd19a13f1614b904305313f0e6688c35020f043c08387ec9ae7334461a810f020e20343f647c99fe61f244314acb89b2200a51dc96b121e325a44bc5db0ce62b2c44b8457113d279651d90e313c9104e2098d729f13083c1e6811095df32ec3148aef15ce0582772cc67116a2f1c45b489f913e3b945144f858f62095c3834e2782fe0e42470ce2711c13d7e20483c5091d12762f6849c904f12944134f4b8c7a2c62007c51d001d3d0e31290109b4701dc6d1471989061c6262cc5df18b12a1e2ee8648837b015c84740f5837a03d2160c55f058129e61fc8a8685eb134c17a47e5a1da1f924e7c7370bb6115c2858cf5139e27241e685e718b10446327811114f11d5e30287650d9e1cdc285875719e9294626a8a509e43172443b4f1b813201442324f1791fa23a2773c48b0bb13b0e3258c129d83134426c88f29d1b22ec26a8ac29afb234426a8b34912f225c26c89d297170d746be4b8391fa23dc26988e891fb135426d8b82844b089447e84db17153a262ed8649194e1b142db85e70bd2148c55e40f183c62e94078880084e312bc1384e87821638f2731c6c71835396612383469c9b24ac269892e9c57189c314829085c30a141704e2588fa3152077c15101de03da70fc4bd0c7a454a443ce1f1c4a221a713c4d111c53896269888a9c3f136c4c2c4d513092b2e56584d9117537fe4478dcf89b62622077c15301de054268fc5d70b96347c7fd4d6f8f62342e25b8491096e3b0c41a4d0982ce00b2682d0b514752abe68284d909b62aba4c3cc73130e13644434d05916a135c45c48fd844a23f2097c355025d33a626984d717592d9e5b3829081b7036c14a44e18bfa1382670c8b30ee931ae0ad8bfe98cf136c26a8aac98cb0f7c3e2423f990608fa631c04b009e067a3fec107021e1ff260ec3df18390dc626b8370988b18f47d74bf78f622fda407c583101d1d060598ad8847f08fc1598290871b0e343a04c1d8a2a0fc45514bf7906a44fa4f8c0c508f213f44f8850296db135426d8b8096d7373c72c81771d0d2da61f29046823b04743f64b67a1b60a52190c5d5064128461f887ec8643171c190831f1b5a28425b1c0b5018a07a25adc35d212d2d5e1a9902a963312cc8a94af596b22d9a578c1791cb12b362028fe2955745344974aa7809a067a551c7b10fe1010e1f3842f0086125a510c9ef0922123c1ee883493df120c3d8883507da125a28dc51d0ba6146c41a8490939b0a4471282948a1b143424847798bc613447f542f185e21de21dcc3b92029138627089cd222a1dac329868513de235e22b89368ef72bd446b88d889ef0b1c60244e1944244543b586530eca27343bd84f70696176c30e86731546161456e88db09b213845b34aa38d0a2a7e5aa84db11b529361728acc944344543b586530eca1dec27b85db0ce628843428b6709a22d82510c34b03c618f4278897e939b44543b586530d0a2daa27bc4f7139a2e7458b49cda22a1d8c459cf9110d913de3bd8aa7154622cc51091151982115c3b584db139a2a7c1a68a4d0b0a13dc5544aa3954e2a8c510911519820b6c22b876b09a6083c4e68653153e01946708a4d8b1a2aa249fc3672012056c19c878691bb0d54458c09b03351dee49f8b6d15562bc42ee877b11ba2a345b1477b927e2db4555877b16c62bc42ee83670bde3efc5b488678c7a21223bdc93f16c624fc58c8a4d15e22db42ee8aab06ce17bc0858b5b06e618d43bd8b570f1e083c43386b91161254e2598be6927f254c49f836720b12a360ad84d515190b2e165809b13a12fbe31e81e318892b762c684f6951b1dd486e91169417282c56e8a8c97cf07840cf81990f7e06dc0a54add94160d9c56e4261841209825e2c0f306492d2e3d8849095eb135426d8b4e91af134c46b4a6b84922f3a52fc8b309aa2a8a4ffc0b31f8527c625981e893a3124424281d49223244449442cb8922125c242848307e6274402682ca93db407440049eb8bbe3ea24ecd0e1196a083c07e88b08eaf0f347af87569223084c48849d1a0420fca413c4d1104d22c661590e900c9219e4338a4c8c9f0d5432741d383a60a4243bc5d30bae3fe243ac3f90331219e10989f0909312cc4f54007800e3d2a3afc0070ebd03ee00380fa908b001c6334835800e3932414c00714d5203e00388b08ffb001c73147f7800e3072224c00708911fd60038c648fe3001c4e847ed800e2f9a3f2c00719d1032600380c88f9b001c5a5470f800e1c3a3e4c00714bd1f1600388768f83001c4ff47b7800e432a3d9c00721e9116e003845a87b7001c1ed402d800e00b23d8c0071f111eb60e583908f5310cc684479f8c5e15723ccc585210d0d661ac8d068cd7115c4f6464f8b0a026c14b44f78ca613dc2d545b387e2342c24a458788f213921e0c56d0a6d0b2e5af819e81c7001c03e802d1f12) (ReplayFast.packedGroup 6 0x177485c47178bd61c5a1d2c3a510012196112886511d51e5e3cb8ada91bf1f2c4bf48bf9c423c641818ec4904b36bc6f548239ede3d4420b8d86903b39bc28247ff917e3cba3cbcbcb120e2c343cb8bbc8fab145462086230a691e5e2ee8a8c818318ec06043ab8032102203fc825103a1ffc3ea879700fe208a077c0ef075509de13b8c7891970b0c88448c9806600c46c945759abe36342ba8d808653163419448c19e4e39046b848bf9ae2105479345878d92161a45cc08308bd22965b984d511bd218e4318cd0913f320427fc41d09fd22766748b8109a22e2244ccb6d11cd225e6398b0511c22b2c26a8b7c90c720341f58581159e119402580071942027405a8c251fe11f7e45284db14a11eb63d684db09a6226a3d6c89909aa27d23b4c76909b6134c460476995e6135445f4757963e2c7426a88ca8e9f042c4f2444989aa134c47143d5911a13544ce43b7979e46dc1db846b07a910de03283e91fe6218c0fe808100a60ef422487cd207d03a621b8f8f2265028e26c8cc0803b00744a680e9003a028c33c85fd096623240ee8cc08a9b2e6c10d82570a9a08320eecc67116a134c45b40e983ba03a400e8e8d003a028c0ee8abd0bce18043b58653152e17f43ab8f8713a9155e2c6849a83bb00747fd85e3003a03a405184b30bfa1d5c0ee85850a16180462d8fa10eca1dac3b183cd041e125c24785d7090616641148aef14be1d3c253832f0aad1d3e5128c5914fd155e81a8f388453161456e41dd81d2028c00e85db222a1d943b3873719ea0f34259849702163b92074c01d014612cc65385e713c22892051ccc1045200743d680a3198208a400e86050eca1b3c2ed80e903ba227426c84d1116d0d6e4068cd1186a041408687ec83bb042c0438cd1041e07742688a290cda2a0a0eeca270cda2a02074c80d07d61d9436787671942322434c883501fa145c61a820f05fa227a051ccc1045200743d681dd1982007430287650ec61d9c44b808701d205cc05187de81d313448ae8d8f0e9d028e36e86cf117228ac4ea8a8521522ffc2ab824901d21da4081835b014522e64e78a268fbf2a5c4e78a1e83bb3304114801d03ba1eb63d687df113b22e426a8ac08fbf134426c88b70f5b46ac7bd41dd9ff2178c0ee915c8d332dd462744f5879a1a62114c01d03af330476e8dd0803b13d40eb85e9126e180417290310eca03f436790e1041e33440eb8ca90bd218043b3801d09ea176c33c88fd165d00763d681d7045224dc2f486010eca1b3c3b786b90dba00744b747ad83ae08a449b85e90c021d9436790e1041e0b9481880fd09ea021c6548cd1044913d62f487df0452075c49b82e5206203f427a87ad113a2404259849713ce2ed244ec2e50bd240c407e8457113a12cc24b8a0d13cf0f3426a8e888f5b279c2f486010ece26c42ed8457012627e45e38a0c89eb075c11487df126e279c17285e9206203f4300876f0d722d0404384f51202285c3d68bc089eb17a4300876d0d52115c509889d09b2072c7ea8b5909e9279e2f486010eca1b3c36e876f0d7200723efc1d70fbe2d1a4ecc60111af1d9c54347df83ae08a446b89e68daf020403e8c9484532d440eb893704520b942f48a35094240c47f590b48453075c4ec8b5112de17a430087630dae1d9436e893705ca40c407e8bbb041e224c5fc84b3227e125c1e683ed04523a2426a817b0fbe2c1a114c5d7069a2a741144bf9993e32a25a8c5e90c02075c4ec87670bb62cbc47e8ca8965f23a45e388f693b3075c2f48b2f0c021d943b786cf0d722d444ec893696a32d0433c8bf91683075c16e8ca8965f075c5978b51168219e40eb8b2f16a22d045fcc5fd0ead2d460eb85e9094a17fc3b686a91f9e2d445924beb99a20fac6508b75843a001a5a8c1d70bd217fc3b286cf126e301416390d900c92d36040807d052d0776300876520921cdc5a6409183ba02425a6c50b18b63e2464b4b1f89b6134c4664b1585c6396247dcbab09aa23ea464c581146a19e41f5832f1192125a0ebc1d70bd218043b18f9123292c1658284a9094e2dd2582cb4d094a2d4225ec581097a0f241f18f1508ca11bc85b842a947717f42b648d18f7e205c14c48c9960a1192452c8a509a6229a450c56d17351d5e085875713c91666085834d153a166441a41d791a228ec0eb85fd065e228425985e90c021d944648f2f094e259251ac80d194227bc54c48a197f203f445048c98d9e28d446490e103ea083c7ed8b0e947b11bc21549c1869a1662468ca3b03ae23422e1c50b0a4627042e148d191a217a425988a101fa125c1e68c5b165a2c546be84a7228522862f486010eca1b3c2ed88a091a317a430087650d9e12cc2ed88d101fa22863398cb51142135451c48d18c021d947ea8497079a316c51e88d103ea2c8251dc1d714752c1681b9093216e190a51dc8cf1951166617982571fbe36743f341d783ae166433cc679146f18a4424459983ae042c2fe875713ca166451b84a709c128de2f4810b0bfa1d5c4f285ff0eca1cdc51d49e583c20d540cf8095185631842598cfc8eaf078425e8fb5187a066431485048cf3078408584b317f2066424b8c3d07e2430c58240a3814619e21edc3db1bf5075e2f481d71efa28dc65b41d783ae17a42ff810b0eae2794668820f1a09279658f87670bb62f1c59947578bd2))) (q (q (ReplayFast.packedGroup 6 0x2fe05a88bd10ed010605f8b69008105263998802817f17f40128041029218fc2ed85e30c021d943b587670ca606dc0b286731efa047446c80bf113906de2c183550ada2a520b2c5fd0292009402085e30c021d940b285db0ce60b748ac8b8b157505960b28086829301042fe814882cb006c4fb83f107be2284097414983c2042c63084b3092e052444f8583141905260cb8a770369048e11b823e8213042455340ab8bb61d9c2c58bc7113101062ed80410bc618043b28ca718e602aa020c0250bc618043b5865300820f9465d85d31bf6329c053c1230f59010602085e30292351c05341498bc618043b586530d0a330454f84db094e23ba053cb79094e2d52020c6050eca010401286050ed6194c05383e51976174c2f18dfb22862a34091cf870ead029e2f180a6823b417c57a40ab8a1e2382012c02516d202aa083c875092903c62e98107092902ae7a5807f8bc6238a020c5db130e19ca012c0f10942075c2fe802500fe0d4c020858320ba27d41f883df036e01f413d87c5004e0b4a020c0f10942010403fc02503ae17f403f858306a20b5482e8ad91a5a02ac0db8c7b0ada0db4568832718d901fe0788165004a18f407884a103ae321c0fc84fd0a0a21141cb83a1063619040918490804b03c425081d700fe04744fa80250216077c53c8e3c823b03c4250804183ae0c9c08581df16ae01040a9407f83ae17f403f858306a20a4414c82632072020428a89ed15c901fe0eb80f109423d2c2fe8149064e01fc3158625023a41720b2ca91198101fe0eb80f109423d2c2fe8149064e08941ab822704561454162807f02ca123c2418835092d059628a8227058a059460e902d1a5908ae548822a844b075c07884a11e9617f40a483271c460ea482e8621023b0fc41ef811d0a2a09841628aa300ff20fc03f411da0ba15b48148537064229f408e4149804a0c9c30e82ed21be0f043258c4081e3089407881d70bfa0c2c2c182d513ea4174696814885a71fb40168ad1058a15b20dbc58320ba0b5469682d3052e02ac2b68b6482930c9c08581df1d0e06dc0a4430b844a3d2c0eb808706a60c9c08581df0332067c0db8c7c85e30b1460e40ab8b060d4414b80810a2a37ec2fc8cc307be14e43e08c69149e02ac1c7422581e23d2c16385fd10ca200a078c1d7062617e4112835301e2160c14889f518d20c9c012810b03be0bc480e8e3c81e308941a985fd148603c482e86270aa103c60eb8313044a03c404383530216077c66a819f0082059628a844106ca307413082c481e30d4c2fc851502ca078c6518bef06160db41b7830f044e03c4020852d0c4628f462083f91cf927b656c804d07be14e463485f9016a22f43fecfd90ab914e630e8257154508967a588030c0a339c112452d8c7a18b45278364858b0bbc76742618bf2101412f82c504c2031c43b431383ae17f455e83530626160c14889f5064e15b46348ad117360aec636431394862af42fe81d70626021c2b6852d0c4e41741908353036e441a296cabd06a6290c2a8431386a618f40b28ca317de0c2c1b68313061e089c2b68a950a5a14e42e987fd092914b631183f10a5a28f2131c58306a20a444f68262957b3d2c2fe839f148615b440182250b1a3cf254ac5370b9a18b24f6c9ed0b8e15b456843c186960db435a8e230b8e0f02131c56d20ba2e6c1314321864214da4f6cc2d04ae160c1a5836d05da08fc3a040f183c603c44f6422b8bc6176c1159024952331cc3bd422b8456431a1c7c38f073a0c72521c32703ad08ae2c9889c83eb08ac49541d783ea290c33c81d693eb160c1a9861d13e92a3e26b8cc093eb3ec469589f707be0fc4097825705220e3c3f2412f8f6e1f143d8802d091a04ba46cc8d909ae13444fa4a4799863192521c8a50bd218043b58653194e1a1416e49f79bf6041c62748d9940e2f1c4fb47ed8b0614643f68095177d17961f28a4683eb23641f28a47114a179430087650ed6194c5478a43128207d44404a8f926e380c49a4a8d8f5a200a523c5612231290e2f488e3930e329a46cc8a5130e200c6548f7a914b3d2c00e477b914a129c3bd489991b2129c476458b8eca176c667450f91c619ca053c5ff0ece450c3bd80a71e2e226428788a4814f176c26d8bc7014e23d42c588f68ec3291c2548a428b3b16743b04a879036282c1fe863294b71efc40b828e948f296c2538a468363054c0a781b10241053669680df029907760ee8cb50fbd08de641823703a51d065e286f884c72efc3a08262950708ec76790f10c82047c5f64a81990645d229cc56d0a7129fe2f18dff194d29f60568073087601fa51eca3d0bb1297e040807d015a02e466e4a519fd21ec251ec20d0f6128b60a08504945736740b54a299cea4442170c04b05c11cce399900481f7175407d4a2781fa218a50bc87d09b22462214c46f08511cce268873294271ec489f4a0da27e213c2e983c091f73b0447d4a099ef219220e0c5ad0382140a4fcc4330f0920fe25384a9107d279e2db880093cb28f422e49e19b162a524eacfdf03721f9a12ec0c304ba06e24e7c34106fa06e61a081b91fbd0916063824492df12442e48a2c920f282432141d583aa0d9c1af8ade83ab29f41ae8a8e8143075405080b1203923f6063908890372a441b3881b15c123ae656829091c7135426c8b7c9003) (ReplayFast.packedGroup 6 0x87410d802c8f070a7c834400583da001414f822c8ae707b4002822e85630a5c14c82b10ae5058e8d481628ef716046d0476d86ee00ba3b0c63d08191d7e2ef90568eaf042c51b81e1033d1cd60858a3e8d8712bc42a469b8e76311a328cc350049191e7898f051c310dd621584fd08ea469a15ac375056a4582143c28705b1140e28183c68c8312646a24619922a0b344b2420d8056147410681571c9115de0638576886b18741bb802f086210d454386468c0b0ae433e828e8bcb2c6c37c453d89b20dba12ec25d02d645aa249c7b1092512261f5853c88f31224245842a823711e408d45a1859a246a281c4750a05162e28785011975008601088ea8aff095c113455791be25ca2a8c50f02161a622a3c2970043008414c4541896a402a296cd9b1c86366c6458dd88a53123c1ef88348a1f160c28c821b0a7514062e98cc30f61036e06d8b6682f71e540bd436d84020db2270c4b317ee1ec41ef848e8937042c1f58a3e890f192c3f3913e88df11bc814845c889b13545db444986b600920bdc4a90c0a1db4354878302f613ca220c4dd1a3910a650880f0883b177c49943d585b20f520dbd1ab146e06da1eac56f1d390f4e85b89e484c71774131880085bf46ac8c3414d8c723e3208fc7131bb6126a048c379097217dc30c856b0a3618a43108627152646f424b85d7090a120c0a6811f07a6005c11d873b063a0b0c1bd85390d36024416f83e887a712142eb87b10fee01340238299052e00840a943c18bd617b44cb43ad926e084c48f43a99a2a111a1d0c73520790e5e2ee836e871f0b34613436f8be2164c608436d841223aa1b2ca3719190c9648c84a51229052610985dd02910c862c68936829b05340a7431b84ae007a128c42904a1024608580908587031c16187fc810302047ca41b7895e411c08581b6812f025c6bb4313a3561d3a187c107003905263248cf71001041e0b6830f199605b40ef816d061e024c0b6830f06a617f428f91150eca1d8c39b8f9102920c4c18d8cf5079a041a18dc9371d4a27745018f8b13ad041e8d59185020e17242e785d30bae031436483c713e5052618791150eca1cdc0b68d4106a60524107831320060c6c1e68107000e030c24a825f04861c1a18dd03d19ea099c50d4313821605b20a4cc97126e115c0a4430f861e1284007820f02da178c30087650e6e15fc294430f801e083c16d800f041e0b14302430ba26629543f742298442003a0eec4b713de342a0b6c16d003905861f08161095e32ec80b850515ce424c22f416da22a05b417883510ed608a40ee416d912605b466084d9135505ee1ab909882db24dc44982f106a2077488a87650d9e18f466084d5158e32d40bd816d1f350bc688a876b0ca61a1448f8267a22a1d9439b8457126e142c64b85e30b1a099a16ac3d509b24522169c5e9149a07020eec1dd0597070410782da83bb077451185e90382083c30082c58eca1cdc64b893683bb070410780a709b6070410791150eca1cdc29483d3079a1b3c16d8be91146077489041c184c20702148c7650ede1b3c36e86b901d10a261f3849684c716f462a426184c233044c28b9d11d1098666087df04c208fc5c1426185b611342908557170508fe2f18c5a846f176c4ec85b71935077680b80fd03b908ae2c98546844f1474162422589a211220fccf4d182907d62ee8c50835317b46794191816a27c2071c3550595012602480e2828706a40c84137826e050a0f3c5ed17e905264ee82891435018e17282e71275003e0f381f900c600940ef8e8716ae35040aa8085012a07d488a876b0ca61a1408591150eda1aa43b586530eca1b6c36185fd05ba08940a485a90b1211541e69047000e15bc270800f0b3d08965cf9171175d07e60f3807e83eb44543b586530d0a26320f3c63d222a1dac329806306a2079c82c83570f2a0eb2055d1150ed6194c3428936814f279c653406380c6029c22b89130156115c54789188157219c22b891308ae151443e40a7815644543b285db014d02ae4338063222a02ac3b241d7959a30b2031c1c1004a219c03141c1804a29fa0a4c4a91f9d02ae3ef8be8814f07d44984063934e2a3c4c440558276125a020c35700a900962fe81d7004a010405385151bf6160c7dd8a5f01562b440a4835511a2059431f806d00c5059608589528293075c0128041014e14546618dfb07be297c2c18fbb0156052444b8cc08293297c3e085f909662fdc162823b04a605240b281d105321fc43148a83036a070419285010ee210743af914482cb3ca427f8ad882930b7c20e85a0815714546fd83df1986187429c82f0814f01042f280250bfa176c0538cc1029202ac08e87610de62aec88a8f2d0ece092446c40ab894202ac08588490c522f9a0a4c4a102ca02ac0858149092d05960438a9082931284055834f036d02ae3bd85e301561802053c0410a2a029c40181f90a76189c0a484b31092125c3b481650fbd07e60eb802500821454053880305b20fc41ef8149096607e43108ce3145a15020fcc4b304c20b14551807d016e02ec53984e70fb61eb2053c1d7004a010428a86050ed6194c2fc861d05da31042418803014e14ec313862b03f2021c44b41f98966125c085810d103a1d5c3d685e30f660b3432840a78c3a3b9c24380a7069e021c0dbc1e1113e067a0b2c0fd198d)) (q (ReplayFast.packedGroup 6 0x3a440a9876b121e03f432980af1f0e270a08cc1a705b23bbc089856f084a0b7c250805482270b7c0d381b705b23bd419783d505fe3bd41108e9d0942246c4998211022635ac09d81311bce386c07383f50d06414c4ca85e7194e05fc0814113838a0bfc77a806701a60c44350814b1c36195c07e81a52122046408985e705d240c21eac2d9034e06dc1108e9d121e0e2c37787670c02179c37886531f0e2802188c2ff062a0c4475e8ffd1df90b7e0d38667036f06dc490857b05be29047528cec85bf24e40e8cea503a106de2bd822110820f5416f8c29180e11340db890285bf08842bd884107aa0b7c22089b285bf0b7c47c4441908230a4338868f12e2194c7c389c6883f018c17c44058b2643da15bc0b3056e306215dc33f05750f8e02b841701a642341f144038e76284a1f1c0370cd10f1e2ee8774823f142c08f43378b1a0cdc37086b10b6e1e3c60d4349833a091c5ec42978bee133a0abc5550ab211dc0ab427f859a443a0e8c7511f0d06be2fa8612814b173461d8583014a14d41f181af0f7e01b20d7c62500da01cc6a880b303a20a52052c583014a06bc298827f08c906be31285d10b9a17142e78583035e0f8c468806c814b173461d86251912160c1a48297014a0ebc40b806c86930d242e7806d210a1efa1a4c5310b06119219ccca10a023f92191c4330b610c1e8998feb0cd90bae0ad83388587071418542bf86ba026c15f86ed0d9e1b748998f830fdd0afe5079163038a0b1c458806502aa31c2147c5ef041509a62f783671f7d098e268867509de1a9c0e28bd084bb177c64885bf1ee908366418fe283b726540ed89a7041a223c26c8787222624ca106c405134e26548d5897b0946076c3c686a9198a13ca0edc82b136106be29d86230bb106463ad830f13b505be84a867e814302840b7410f821e1ec20a7c8ff1365046e17382eb1245038e2ed80e281eb17d484e40e38c3e440465340db986a083c1c440b78bde0c1c363900881230c8c7474061841e003a029c5ef1cc60c1a01cc2bf0585008625c80530236138c05b81c5007219542b18cd90c4e18a424b886913a20f9c37a8d6f130e018401081fd01b5018626e80610bba0ddc4a882211d521c344874039823612140298b5f0972138c05b85d70b9e172401c80e316c60f1c0488349025a13744ff85ad1e8e282c2c889e11036128c6ea8af11b95024619580908073046c26e805309c6088407a837700c200e44888a0b1d5101861bb82d909ba276c0d38efa807303d41a4814109c6088425c82d90236137402981c5007218ac24b83cd00c211847a784310322076c60683ac807304b40a0822105b212145af84b9038a175c2e785c913a22d8c4ff83c704be168c131803881eb138c029811b0972175c2e785c906560de40d78629026e27445b183c70ffd014e08d84b909c602dc24285d70ba6173c2e4805306560de41368629026e02440a7822101e906be11082d909ba3bcc7508911034d03d635a808701ea2d8c106825c80a7046c25c80b7090612142eb85d300a609a41a685e5035e05ac736828f018e273c12b8a21083e174c2e484030ac6154a20fc4e30b9e17242eb83a9079a046c0e28405083e25e42ab8976883f107c3998fc91355107e2ee84dd083e128c4cc898314a6264220fc73309dd10164c489b1134e1f2c4cf428f8e1e392420f8eaa84d3014c08d84830bae174c0438b6313fe392420289cf1c62046c27181c500c30b6426e806103b73c340d3c5a112d501862ee822109ba1ccc75790071a05014e05b84e3023612e42eb85cf0b921624029806103b6069a030c4830bae1954314849707ce1ec436487051d86304c3f28061010d069e0e281a704d225cc4218aa506e22a82134cb0f16220dc458941a78bba177c524405389c6046c25c826900a6069c2ee85df0882128c52e42698bae173c2e481dba3521b2445e84611bae07a20d3c40f0692050424183cf023612e4271853f08f610ec538854b16de0f3434d81a700a6128c2c486c9117a07a41a78087033a0a3c0aa824703b61fb45bb4053881e0d2427184b909060f3c08d8141087629c434d8b6f0b12175c134834d0bca0a3c0aa824700a62e1c5d582f51781014e25c8483081e0f3c1a4814114e20f3402943498972121409b81b084d305041108d030321014e25c811b081e120c2c484e3090a1b2445e81e91cda021c1f9804700a606c45b7828f048e2f4c4d541db97a626620d3c1911e16372c7688d0f0ae506465ca8eac8073088401c82691215046e05b84e3147e3c7c2e484b90c72185c7f787c5079a07840ed8487090a30840968293038a175c2e985cf034e406c0c8811b0aee23f461f82b9051e0d24131866f0dd6243c50f8687152d1bae507835d0dd63e4431a85ed128519be14789c914f600e41344263851e210c4878eb30b1a234c5758b39168e135413140398cde00e46e584151b8d19be72884151ca900e633784151c5e00e46f6466f9c6a37cc01cc0390e7219ba3f6cba312ba2e5a271c0b70972032624185c90ba607e42af84e3090a175c2e78613092e189c61f8392816f175c2e785c9017602dc0fc83c719f502de05d80b9016e02b42e785c90fda0a4c31c84b10c2e168c790832b01911fb600980231ce632cc736862b0c52195452888208f8b037c40440e98d721abc35880e88f83) (q (ReplayFast.packedGroup 6 0x3944072816880b3112c0dd81bf013e37f402c8da90c9a062400480ed01123bc204fc17302ea05dc0a18dd3013e366213ac4e909ba344a0f3c5ed1fd9056e2c68c111a26161c68c412b82b604ac2a581e70f0e20ac5e582eb1779056e09584d90bda056c2c6882b18221e1c2ee85df0db6207c532415b82b604ac2fa8a9304ea2d1c59c82eb8bba38920adc15b1d1e0bac3c3415b82b6152c4db812b05d61e1c7c083070bba389459b8cb915890c1e5a28cb915a50bae0ad812b09b21b6c5f4881f1765079e2a584d90db62fa440f8bb682b713642c9853f09d20e7c1b784dd1a4104ae09581f902b604ac1e4839f0792152c4db8db90f0e1b6c40f859309b217b427481e715920d9c26e8d212191079e1e4854b136e36e43c386db103e1e3c35c859309d229b426e8b3b064e3cea095c15b09b204ac251831109da1cb43678173126e289c899412b82b6079c1ae83670a9617b417587870c6220ac58b8aa916e204ac2cf42eb82b61b3c18386db103e29120f3c4d905d6079a1c0c7ef02ea44ca175d1230f0e0bac36784a306b6083c3368a4482b7056c13a846682b7056c26c8381072e151c2a08f810f0e2fa480c8b8e8a8340642a08ab28a8f0e041cb815b066217b42a386351d1e075476d8b228a8f13643c3878f17d21ae45368b20870313641c082750a8d0e060b9838109b2128c276872d0db62fa440f8b7e8a8f2c8458785dd18bd119e0ad84d902e615342338b0f09460c44592446788ce0cc409585468a9b07e40ad454b89b21c9a0adc4d90a96056c40f82330e4616343b38e991725152e3938b84872f36e43c387890db61d9c40f8e99170a13641cb8db90f0e1b6c40f81f916fd119e23384e9130e15342a5446788ce239a2a6c15b103e08cc36d85930e5a15345a9454789d213744c38547116a0d9c7c0878711d219cc2c68d21119633c22a3c54709d2261c0ad893f0466163455a454789d2261c5568af31f021e1c3c4878d17d21d9c35485470aa63a640fc8b848aa72d3c2a6c4a309d9152e2338b808a8f23945bf8ab1127e2bda29ec2a101a234c229cc64b092114d61728703196914962f48ca48a433f6c01243fd87fa3d62233c5ed08cd147649e81cb110113fe313854714ed1006200860489e70f942c5444185e61102277c80d17d5138e1358538899f00d40de4165946e0592243c42511a111b62e78f20889b109452d430d861a2a02220c51d0a9910f62878698880f002c0f087350eae12cc24d889e87ff0c9c79c43f592ea17b4105897e8767177c670438187660e04322897d12ea221449485df07ea14f44bc43f587020f5631d8b18876712e41c043ad894a25d21c0c981222a1dac329868512fd0d261a78a9d1a1245aa13ac1cb0121060e47d836e830330c4006410f821e0672057c367015d05f61a48213059a09d42ef818105fa05f40c189ba83031abc367861f0dda06041c843498426177c35f86ad080e3fd437882fd072205fc30f416187c212bc0b08ceb2336424c27f43378ab633b2192cde90c2237ca18acd610c2235aa188c58d02dd0ba680d8a7085bf18741a78f9d010d06be2af81ae8027008c0098cbd043d09267ab846b1ec908d61768740846344543b286cf05fa1f7c66042118a2e14ea0dbc9df06ba27a20d3c9231216084c4a441518746340c0e5890e823f210475141198b1a047a08bc34b2065044e57483eb101a03c2057c249066d02a643183eb0b0212cc0868791146a01ae232809d21561172019c35501360d24327400b806601ac0db800b08ae020c60285b7235e1492041c2cd124d01ae019800b036e0b6c4844033806606dc487806b059a002c05487650e6e020c1e68cf50759020e487806b059a06dc00580831a06242424b80fd155639fc26a8735074502a630085e7122900ce0198083921e01ac166800b036e13a448a83251d321d943b185e709d20b340418909079a14844018a1718b2021c4864083999a0eb2035c06b001606dc4968457122901ae0db85e7180900ce2598d02801706dc614822105b2069c16f81130ade002c041832f05fe02a472d8139025a05046ef8e051aa600cc2f384a509321804749876f08361ae41c59017167900ce019840f022e3f5c32e8c7700d502a60db800b034e243c1c0838a8107069c11082d91d2239ac487838b0dda1bbc36787670c0216ec2f3808301fa0be452e408384423a4425080831a063f548c78672810708840f080828017044c2b7840f0ad20b7c0d381b704420b6408c80af02a20cbc74b800b12360844499400b881e05440e2853f0942002c0a583151ace034c1188eba810721540e0400b8016034c6b3400b881e0544093853f0016020c1748d3d1ada35942a58dab0932355c344868b03da413438080a904690ba629f86690462195c84882e90a963c1c6d58e1c85d338346d58eb8810714fc2a4854f1ada08c475f400b881e054421e8d67024e103c29f86690462195c848808305d2002c2a78eba85d311b46d58a9b1c21002e33486590cf6195c8488eff1c26002c6074083881e049c20d8f0321221bec2c4853f0fc636ac70a8083077a36d441a4151887a071429f84a104423a440a881531ac200d406986690462195c76286fb0a96153c77b8eeb08da0ffc3f18a9b07663bb47798ee901060434483848b105102be0e284a104420bfc2f4832f0c02) (ReplayFast.packedGroup 6 0x1dc03d84d5099a16d43ba420580f601e4102857d048b01dc03d885917b6211a102c07b00f21c7c102857d10b221c426a83c6840b1ca435881990c72072403b80790b061ba440c8bfb17be202a0ffc09700f601e40ff87250d3e15f43d041ff812e1e7403b807b17b61e6a0c3c097030e1e8404b81ff0f39061e26c807700f608140c386930d2e1c7c37e86b70fd108160e48813103207fe03d8742833b177430f407580f601d426d84528333081404bc09710c207fc04b807700f62f6c42540978392364404b8087012e1ee40cc819d0f0e1ed474787c2833b01d403c86bd17c5066603b80790fa61f444e285ed0fad025e13a809709ba01d403d8dc8812f025c03a827500f213746db4097812e091426e827500ee01d46d3409784ea066404b824d018a30941de8ff2812f09d40cc8355012e23740ce807700ea04e46cf4097833209d404b833f07d20a344de40978636059c13a819906aa34946eb8ff30f92025c02884fe849b375c230419984ea01ec03a824d03320cac6df4199849a01ec03a827500f236cc12b8da30576370c0cc881506be1fea126c61d04990a3603a8079065636c213ac09b033201dc418886b09962132126c2750333093403d80751ed20664385871f0e3909d603b807b00f22054435857d0e961a7c358878b17f646544ac87fb0bee0bb41d4424d80f620dc3a1882c848b3b8c81f901c847f08fc35687591f0d08fe03a807917c507260e483d50f9d082e41d8746840b1e9c03b807b10c2135410586a7040a1332105c87b00f601e43a4857c840b11f442541c9839206ec430807700f61bf40ffc87b00f630c20f9c4b500b1072643781bb897201620ccc07b00ea01e47b48bf10af9065628f85fd0015064e30e876c831317bc1944183a3120a620bbcad717862edc1348b0882eb00b43db8bb88287050c016415f9cba24da0adc31b010d011e24b80471695050e0ff81fd14563f9a08ec11d02bd04ce20d815e8257090c06381f2823b11d43b985631bdd045e2f885f312950426146819481df163c1028ef9203d030621d902910450166196812b02ea177c0a1863b0c2e172480580c107aa03bc02c817507aa03040a1863b0c2e171c2e585c90c36402c7e089430b260f342ef83e1128e15c41b88ab0818305d431d861b2016030440b87c5023a202408b81328183042431d861b0aca0fd4060817520521ffa077c63b0c36402c1a981df023a03ba084c17507aa0f340a181090c76186c30b85c70b9617248058fc1084a05dc1a9815a82ef177c0bb8183132905de81e8d430e7905d631d869c82d31024205802b0489050e31d86170b92123c0a1812b021218ec30d80c1201605d42b2891d079a252c0b489ae82eb3d2c06089a90c76186c060856b1c020fd431d812b0bbe185c2e285c90182265c25188570dfe13647d78a9911cd05a617282130fb9056e0ef80ee828718ec1a886170b8a32fc1e680c12016252c4da8b5d135d04ae31d86170bc2082c49b411d902e1f141d841098c76185c07e908081cb177420e40a9946a126c035c79110c60fac2c0810d00d500fe01f8cc0813f25ec254811c807f027c01f80a909a603940848735079a04ac2f38c5b131904ae11f8b7882130394250809f007e03b628f81e1146e318408583130332024c40387da81cb027c01f80e50326126c4bd84a71746219c1898b2d14020b348d040e5807e027c25080e50e6a07843ab8a3706ca318408581090f62100c290821b113d039601f8b690152134c5ce8b90815302a404f803f0bc61cd41e68c5b134502a6250809f007e02a439a81e10eae0d946308483090a039429087c1113d03962f186010ed6194c3428bb4815300fc04f8193093625ec2538b96807f02a40b6809f094203942f384a70c021d8c7c8803f10562e0c3d188db0f222884361816105de03f42cc89371e02231201fc4a70942135401f8b8316c21e44361900d02c203f42eb8599126e3c04583403f89aa136c2f386010eca412439b84a718b6325c01f83b7048e05b42f386010eca1cdc64b820f0382128462d83cd092e129c07681610cd62912076c4a10bce316c1e684970c021d9439b8c97041e123c24185db0ec6170c171850b1f2216142cc84631442089c076910314cd03b662c895681cb02a425080e50a16222426d84d516e6178c3c88c5b0c020f343b28763091e125c2eb8a5908ae31644fe859915f902a65ce809f1706039425380ed09aa02a448040ed96c22ed442d84f30979039647784d51731027e04f80ed01c90476897897a81db03b48d58b69208e0b742f183cd18b64552076c4d709a212a4252897523562dca072c09f094204745f2810b08f6120c242849701ca12a41d640e58bc60f3462d84a10bb6039441980ed0a42083c3e08931010e0e244ac40ed97563eb45c340e587d6127a04fcb3f0b1a327a042d0070dfe0714250819f092e021427a40898a3a251a02cca99155e33ba004c4d90bda13a4095815b03ce164c2ca859704ea215c86487750cea06a480384a306d2437434a86a303922f5c02c81730662027c04481771cae2a2471b83990c9a1aec00480ed049a0cf204fc44b08aa37341f184c51b090166225817306623f7402c84e508e211d404f817708aa0f341f183b5089e13146bd409f813e03945448e5307723942072ce33077238ba04fc4990c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x170c4b39115052223da040c0a90012178c0b691150eca03a475282db041e02042598a2105de03fc4ab40818fb213dc04040e9815205b43f5800909662884079820f1dc2299c11380e904ae28c41db8a39126e00fc5c540f381520b1488a40e9876e0652054c00901d2299425980a90bc603a430087650bb61f7c33940e98012178c07488f30892083c07986010eca1dac367869105fa03f44278a3f11da004c1fa83cd094e106447a40e9801203a40808159101a0ce20acc1010382083c10d815901c7136c0714159801220bc259824c82030edc2ed81010382083c88a87650ede1d9c36786b905fa38ec0ac80e31c4e2c72080c00901f312cc05440e9876e17f4005839910a6002425980f914420bbc88a876f076e2cd407f80e9160503fe5108027002e1e442cc825702ea367429c40f98382373c10780e281e7229c1d483988147096c0c540798a422f846684009933a028c1db807915c623340048b288147267403c80a3114e28c40048a58814701e44ce888b0bbe072c26c833d12ad01e64ce888b00f20edc76c896680f3251444583b7014601e449785df01e62cec46789e301f20d5c59c85df076e163481285ed165103e617683b7203e03e459c8247166a163464c40f3814601e417680ff1762281c2fb81010df203cc0b2410181fe24bc1ab8baf0bbe163416a86730f0e18da03bc0a500ed03fe49785df014601e41db82ed09b2072c0be820b1a0e0d5c1b183610df2407c0aa824701f221745de858d0ce632440c2823f0f0e16dc2888513020203fc167824b062503e6176901f04ae1be4079858304d60d3430e85f7046a0c7c1868393188239e407c87f68417072c26c8ba7076e082a0bec917039613642ef82ed133e0f1c386868d06ae1be480f80f3048e3a045de85f702cb0cac18f4079876e01e44988a39039605941c8407985aa0edc2ef82670ce61d440be832d12ce01e418d8ff71755099e59d8079176105f61db817d12cd028e88a8767076e17f42ed863f01460b2c1de82670c92233c50b817d11f50ef61db85fd222a1d9431f85db0ce618544c342cb914e23cc22b82cb0c2a226a051c3b70bfa18fc30e80a307730d3465f40a38146281c44d854b13f9028e88a876b0ca60edc0518f871199028e051851f222a1dac3298b3306362eb40098baa876f268c0dd83b5973a2692133c9bf04ce29921d8c0fd1ea90eb647c8c1086ff087410d858319fe0dfc27043a980be22da1ccc16d133d05860b086c2872f43843578e3e869303c428b851907e20d221c4c119012506264b8894f06be253c0c489b886e332bc4ac43698b1a2c321b2c0d30f010cf61ae870c833b03a40ce432d8972025a194c2e70e5d0c6e2c991408617235c88a42858b1a0a12175ce29038a0d7418541138ada044a142c7450f12439c74042598bbe438c7fa877e8423072c43f411f8442047a0ebc285001d061e1f0845e82cb348c378415d892a2b3c097405f85ca17a45dd820f004a017c66840bf807e3dba04ec3df0421012e12c8a70802717e4009804b04ca075c2fe80bf0b02027488a87650d9e02ac28a8651041e0bf407e8863017f004c28a85f90ca2083c025826503ae02ac05f815d010d02fe44380e28097004c30e85150bf20bb42ec804b04d60294280404b802614542fc8651041e02ac0eb804b017e05640aec5fd080d05663d680e2817f012c00980ab0a2a194410780e3010e261a025c15d0026187428a85f905da1764328858107d6075c2fe804a813b345c203863e809718742fc84650096087c11d80bf013a101c04340a5843615fa017c0a51a01004e0558515222a1d943678651041e004c17e80fd10c644543b286cf05d5004e0ae816506aa1454328821b015644543b286cf041e17e43b58653002614040c3831b06aa160c28a832920ea0a547a1802f02b21e7a194c7bf084614c42a841878a2a17e460e81870bb10c6e88a876b0ca61e52009c795002505960b2880d015644543b286cf0a2a1944107816507d6409c534818707de00b438d823b07d617e428a84950b9e058c7f84165807e057405591150eca1b3c28a8651041e19b47b581651575061e2eb82e319b612520aec0ab0a2a44543b286cf079205745b4818705d7083c336876901c50576624862b0a2a0f940ae818705d615842fc82ed23021f5437b855516d21b2432543158b022c0203ac075099d06f603a81bc862701d483541c380ea070a183c0750b350bae2b08f32857702b4696428d9e4a104c795427587da1ec212cc13f118109362808529092107ce2b481f30ad5091647e8730847f2ec46728b3a82b7056c3e6420ba346245a102c3151ad101e60e5807883ff0f0c1e5855c8393060c1eb419995a20f6c2b641878ef6009204bc5f7231901ee04d8ba4806703f40194079990a096203ac07500f218042f1807480f301e43b286db048901e603a807b00f22f5488a40778a02310203ac07503921ee203ac075047e1eaa03ac18700ea01dc426807b012e2f6c41e4097830e01d40ff884d09aa27ac4984075833218e40ff807700f601e4102874b0e921ac4353824500ea025c26a8784812f072403b807b00f2204c4288bfb18ba201426d8615105901d60ff81990c7208143a486a30e961ac404b820b039201dc03c824d10262fec03a8805105a0d34206424d83fe08143a486a70d1a) (ReplayFast.packedGroup 6 0x26c39b858508ca0f3467a895e800f118c00341378b0a0f3422c90d10a4d04d66498a5e825f012411440ed83c212cc39a875701da227a092cf6708d20922091cfab0a86304208fc3ed025d044e25184d10621041e2c1834d05da086c12b909b185a048a080c50102b901de13582ed0c3a01da07fc3f50c7212fc78f908b036a04dc17440e9921e24f44b589271f7a25b206dca7108560fd205fc3bf226d02de027809f8026044a019c66d2266083c019408d99822cc202cc3f50093016402484b519f2172466c863922da023202cc04907c239b402484b500b233e424185d719b2027c1f080bf0d4a09b406d8599016d036e1bb84dd12a23c7205fc3e1009212d405f8cd9027610ba05fc04919b204ec09c84b500b203f40fc809f07c2158c16a89e509ba1614110806b126224dc05f90bb1156398205fc90f034e3b641d1406b8ebe44740d34049817e46ac0248009013e12dc7ea80fd00d616042c280ff11f230a433a87750d4e437406d8101029203a44a785f31409040649888ad1466207c53040e98c921b143ba8149129e287417285c281b72f2c53a8903161231ac50c406b9faa03f405f8049013e01ac06d80e9072a31bc81840e981b6027c035830f07c23f5422e8431009212dc247847b01fa002426880e9098e1c8c7fa90a881d301ac00480db013e017c413894281b701ac05f91ab1152176c1f0845d086212dc247847b1f560022035c049235602fc004809f00d624c44568a33127e28ba035c06b235602fc47c83e11faa036c22e8431096e123c23d80fd0012053c72f84c680d746ac03540db87c2118c0ee850f096e123c23d80bf2356012404f80ff1852002425d88f90f2e05dc33a850b0d4e3e9c26483ad21920ccc1b440bfa3560f8425786c301b602fc2878160817f012404f8e1f06ee0cbc0c88f18809346ac1f080bf095e1b0c0b08cbb201e27042428048817f027c05f858101d203fe187803f11f6200a078c6c1179103a647c809f097602fc2c0862b00120f8425b8fd5021a123c3c88c2908f619d43ba86a71f2213240aa8fa50f6502fe00483e1017e23e403584b7091e11ec22e8431098e1a9c6148674817f027c2f1830f0bb600fc2ff876700d623ec324406b896e01aa04fc4b707c2411c035809f0442123c2eb85d30b9e17247ea80bf01b608ec1138163030e36f48cd90370caa02cc325800b21be097a06dc791020a20d402488b8817f027c25b83e1208e01ac05b862706f2002c2b48327023e00fc1ff40b7896e0f8482383d308c9027e25b83e1208e01ac24787911faa161404f845d13ca309409d8125018e03147048fd507c212dc1288791091e175c2cc81f306f5027e1f084b70b0a118c510848f0bae174c2e785c90476058c22e404f813e01ec02785a7008a018400e821f06a232f405b813b028e124c29880be816f01143d88f330a62093409e8494813f229403d804f008a027c030802b00e602d46128ff100fd01ae51a806a809f0184027809f10c6012e1f583f51fe218bc025404f807e036c04f806100f602dc298801d084614cc0278f6f028a04d41ce838d1d0a38e47878f4901d2361c8388ed481d336b415c823d043e02cc1a88b6681b7018403d80b70a623cca05bc09f00f6083c05b8a3f01fa08c205bc09f00fd013e04f807b00c20fc40278a3f00fd027e030807b013e00741bf81df0216350421e8531014313747b9409f803a0d4c04f807b00c219e40ef810b010e318c5148a690141027e03083f5093620341f580f11912021c04f893101b6256204fc4a91006023e268800880f7018401286ab14761222030c01d1e96041c04f85fd00c202dc110856f001213743bc8c7f1d69018603085fd09ba15bc7b9406181d201ec0f1863d06a202dc88a87650d9e023c07f84f101fa041c0308ad481ff187403d81e30c7a0d440cf828b001d023e074807b03c60d4407f80fd033e075c0478bee81ff03a488a87650d9e01ec05b81071e022a14030c0611f7101ee0f1863d06a2161430a807b1a52026c46e8f1b1496088c7e240e9816e03a4079c00909aa3302074c107117644543b18f9105a618f430a8f81118502de08383f502be129c52e4009876e00244b3408183360cec14a4009925e03cc00481d1122d002607480f301fe0d7c2f782e50bbe00240808081016e18e48df810b08f6210c39781c50a1630ac16e40b782b20d7c172817309d202a487088431b4a0c2405b80d7039e419c619408181d203cc07f85ef05ca02040044159a37e3ecc39940818a1246fc0408e6c82030ecc07fc94501e603a41958c2101d2002426e84b9133a264407f8f371342128c13683f481ff46ec2b840f38012042c0748e6d237e12e40798101157203fc3fc81f90cf203241fa8ac1158a40a425183fc820300240748d91133e0d7c004810b01d239b48df84b907d60ecc41980c90e2e227207fcac301e703cc26e80e906563cc2079cc2101d30ed44d140a786a624dc043863d09e1020623d83cd03e9002604089a5001230840538944815322cc36640a7925e029c1d9886d014e0d7c49787870f1e1b3c35c8cb5070e05fc44540a7876e259a040c009015244543b280810382083c07487df014d03a636787370ab60bdc07e85bf0efa28fa040c3b70152147c2fe800b001212cc1db85e3015244543b280e90e6e1d8c2ed808105ce)) (q (ReplayFast.packedGroup 6 0x1c62078070830f103c0c34185881e061211ac3f707e908c61fd83f4845710541fa4229882e0fd2111c41107e9030e25183f48173030c05c410789a60c8a052c0a5020d04ce1dd8132843f0b1c29e40b981720ada10ec5dd141101d606a80748437174468f420b805e30a460f41138012044c105802e822700bc0898c290ce61e1c41581768417044c003814309a604640ae4113822600bc0ae8177031700240c0c4330301044e089818b0671044e4988113001107d626b811083e7291c2474113805e1f2c0ae804907ea044c0bb41e389a627e20afc82b005d050e0af814283bf0ddc77d864710350776681890f1a0e0e8a060c0c107e9075e6bf84691af502ae17382e5015507460ae821302c1073e62f83f4810301241fa8355010225640be84a30012042c131408181360d540e7817706ba34440488e8f058e07143c386dd0101073e1aa82be80671b3c36e8032839324c4097815d0bda135c5d44085829204f40b2816d09ae323c07e8084838338940044007800e26ca078c00701e106260038188836f001c1b441b5800e06da0cdc007136d065600388408323001c2bd403b800e00ea0c5c0070fe5061e00384aa830b001c256417f800e2afa0bec00715fd05ee0038ba082ef001c530416d800e2bb20b2c0071685058e0038ab682c3001c4fd415d800e295a0acc00716f505260038b26828f001c5c64143800e225209ec007148104be0038a328237001c5174111800e26b2079c0071429038e00389e8816f001c57d40af800e277a055c0071515029e00388d4813f001c4634099800e2582049c007131d01fe0038a0480f7001c4cd4079800e271a032c0071241018600388ac80bf001c49c4059800e23c2027c00701260c144d9402f800e26e2012c33f1ffd007615c82411df2007a009c7bf0b4e0722007c58d08663e642de8578800f001c02f800f0b062cfc2028c4900ee013a007c009003a004c007877900250076003801309d2021c00984e900fd003e2548058800f003c1fa8025000e00744ad91150ec63e443b58653132a3a3c4b58013064e05ea007c0ab000e00744ad91150eca1b3c336820f0ec63e44024800f132a3a3c4b54025800e00744ad91150ec63e444a48f8b13290076055801d222a1d943678449041e0bf407e802f11061d9c2ed88631c76255200ec0650bfa012405b401381e60184012801d222a1d94367887f111a01e40e0820f05ee0bf42df80fd109e004c44483f50456224203cc02510fe018400e85fd0b0201241f583f520ba004c44484a7041e15b41d88e6680c3001c01280f3111d0096012805fa22a1dac32980070d0a26c2012c13d10ce0184644807906aa160c012821d0436083c36b91150eca1b3c3b385db0c92017c726407980c23224032c025041e01e2030c01d002601840324079a22a1d9436787670bb600245e68bc71c9a19b44aa4065a22a1dac32987670bb600245e3891312c60c6c4c54061803a17f4024809e80bf0bf407e8100805f19b410780790049007600e8099005e017c03089311232251c4ac806306ce149436f8a6f1355018633c812e80bf00bc00e809900be248c4848925023602bc49b405f825e018c030804900be003a030d19700f500be00e800700ca050c017806112660124071402f805e0dfc0074065803a001c43380648133007400380a7013205cc4338111134d0266053801d000e019430e83a7001e02641bf80e3801e083c00385db1292223c1cb8988814f0074053814301c604be097806081c70d2c30e8761001e051c02f854510fd017e107814700be038c44041479256017c4a04143800e0192053c01d000e029c032c93100ca269a053c0a7028609c4030414383c618f41a58305001e083c5dd84f11299029e0f180a68133001c49987af0131044600e811110ce04f65ce89aa82231e4c446809989e6013a032c05f128d001e2ed8007222a1d9c5e38008807f134c0044007807e44543b28737000e003c1078c97131900fe0038261000e02641788355007e3974032409985e20d3400e82ed222a1d9c04c8007131902662f1828480cb44543b286dd0d9e2be449b82eb1649001e00383cd00ca08da003c2f1028e1614187800708ca026c0a4400785e23fcc1788147069a0c3c13580ab222a1d942c28007041e156c07e8719092a119424280990285001e1788585028e18741a6830f05da09ac024851f0bfa0a641d7809904ae1ec4003848f027a20d41fa8c43027e11bc0ac4065861e051c178834d04d602ac88a87650e6e161416d820f022205740328299075e026412b87b102c2123c2598c9e82c30d342c2829901320ebc03283cd07ba148c81e850709c624140afc4d50011057608880ab061e0b6c10782f1028e09ac88a876f0d721d9439b82c702ba05241e683dd07da148c81e850702be138c4da415f85da0d34135861d185a0d1c80f81b906ae192c1c287f1169105262c282ed069a119413d814882bb193c0a7c257023f3fcc1ee811e82230c3c88a87652092142c17880ab05b6083c39b8cf5079a04440a382ed029d05662b3828c829f0bc41a6858508ba10c45e78247029327541a381b90c9612520a3c30b015644543b286cf028e1b741788033029244543b287370a460f3405587630bc631620a4c00909aa142c449414785e244543b281471982002426a8882828f) (ReplayFast.packedGroup 6 0x3c4034800b022202142c280070bba020400f808f02c90216088800700ba03c42ee8069003e002c1aa80850132054c027411181e2043e034800b01af042c0f08c6120261d3c40388ae813303c40348098815706dc33f40918cda1b347c8807b86ba448c03d405d80ba044c03c405d800e03c413280ed01e201a4097801f027a0d740bb800700ba177405589310392135c26880911a22448c02480d7038e0b243c38231046a070c82481a10872043a078c01f001600540a180070bba1dd47c880f10226016404c819d000d040630f86b10c923fd41c0870c80b3007c00a8059013e17b41ae811e81e3007c00a80070bba259405381c102d902ae2ee90968077175c0dc864b1fbd002e00f800a804b00bc0a18708803f3d2c0a380090076007c0bb817b02fe177c134401f8076009400481470976007c498811b018613446ad401f803e051c00481110156177c23e84bb09a2048c017403b804a002400f895902fa13440db823a804b0124004801f028e009408985df005e08dc33981290f0e10cc3a180f0804b00bc11b805f0bbe187c3ba81290d621c7c2198f7f047d007e00f8025028600ec0038195217600ba01dc15f004a0d2c01d86ab02021b8c431415f804a024c0af85df02ee058e0c5802e82bf050c339878702be01ea0a9c1f50125054625b84830f6220d41444147864e051a0a7cfad005d051e26e8f30825305640b181a9016d00ee1cf8f4b028e01240cd803b0251051e0cd8593073e094209bc483091d04a62f5800909ba08dc6908c10823f306c017404f86ba187c19e86af0d620b0a007c04f001d043e535802e820f18842fa8cd70b9e1844248813b00d900e63cc85850bea18b47ce86d70c1a182c01c8a21041208047b0844d1c56193c8b486f50c8500e62c2862d0c1618343cc86d707da17d42e985d7090a122c13a8107007228f42438f8504a6054c0d885ad052d00e62c286d707ba175c13a85630abe122c24285d30bea004c0878039063a06c2087c55f0b0a158c00984850bae054c0d88297004216b404d8100820f1b5c61f82030472074a03bc9cd03f638aa00fc113005e007c2c685df0286327200ac077000e00bc00a82ed0b1a177400f81430eea110c7c882472002407a03bc113003e177c0a1834d005e0054339877505da01dc3c3868d1896066a00ac113003e050c2ef86730f0e00540174101804e0bcc7f381fd037205aa04ec90f034e0544421408d969a0db401640658ebe39142618e9480a705dc4b2807f059a393a00ac0151056051a00ac82b0119003e00f8053001201a4007820f013a3f0c00a853b0a6e0f941f88065020e05540b3802d0202091c113856c82030404017410780d2007c029800f041e3f0c00a853b069e441a032c61d003e021c6228188802b17541a4400f8c3a003c6228024801f0024032834f020e003c269814902ba09fc0b182ed002a1e3c0af8158820f345c034849b0c7d003e004800f014b177c0ae8177030200ba00ac2cd0d721ab4052400f9a2e18fc032834f0c3e1ab400780fd0ebe04f462b826f06ae21cc083400f9a2e00243ba868d0e3e01a400f8053069e00548888155005e003c0cc4015802a0fc421484970a7613ec631406980d20092083c11b06be04f2052c27304dd01a6003801f01d9013e313801f009d019600f806480a7187400d8c45010d0096043801f805e014c004812910ce0294003801f03020e240a4401f821e0024029847d003e0294003850b0252219c012835702aa17741a7895d0126161404d83e908c20b1c2328b2b026d014e0528007003e0d5c00481070712056200fc10f0012055409488670036007c23e802f00a60bb480f8247029e078c0ac40538252219c004801f08fa00bc2c680a5000e259423f84810b8216e40bf835f0e2e346c029811300d2085415e401f8252219c087800902aa006c0528007069e07cc1a0801f05c60bb425d811f005e177428586d90e461e247cc818c83e704a4433810f0012055400d80a5000e091c017850b029e46d43a4869f0d4e1e2c7cc882b02b106660ac858d046506362c681491f26058a0a3d19502fd043e0948c610bae04a4433801b069e0d1c12b810f012a1ec2094c009031a051c69281290c7d051e0c680a5000e08dc017858d03321ea40a34199805e0294003850b0bba1f2c0ac847d0bda057c3c390490eba2c548da418d814a001c0c68119005d06360aa818d028e132c017418d814a001c0c684d10bba3ea20c6c18d09a205540cc802e831b13440aa818d02b2057c3909170833310cc37e8f7f02f506366928ccb0c7d04a604d8d2511ba0e941cd8436814b0024052802f19120d3c2c681130b06024c26984330bbe2f1c33a87751fea1a9c34685791f4616f42df82471f320bdc0aa820f068a45940e941018b1a0bd404940a58012219c26e802f191202940808129049610cc7b38445088e0634063802b047a07fa0c6c473088904a60cd803b073e2da41284101985a01dc10640a58b060d3c2e485cb0b8e16cc54e825b033600ec1cf85fb05fe30b486f80a51906059c0f9810104a2203c0cc8427031a04a413b86e684b70d3c2e58a9d0b8e160c2e485b3088207cc080848d2309094629f856d1eed092e14781628493164c482423f82fe01fc1e8817c81a303446f2423b818605ba11bc4d109a6051a037c40f00dd))) (q (q (ReplayFast.packedGroup 6 0x14c00f8061042600c2022c00703f2001400c822104ca0abc0fe81eb041e12d4024803d053e035403881390216195c32f87bd130e1acc83c86cb045a08bc1688045134e07c4498404581ca01147348c03042101168b38359043a223a01ec00700a6035400c8005096a07e401e82af10be08840f581fd19563b441328eb7053a01c419581390216195c32e865f0f7a399435986810d960cd40449167030a061c16885f306b214d443f403d81aa006401e804300b6120c022405b800e001409385630c1212d4000848f062e106c7458ed11d9a383c01a84990039011600380430ac6001430684b50002019c23c811d02563b4a021c0070656001201ec007096a00040338005085e10b4195801909160f64002803d02561dcc769403d800e12d402181f9009217d414986550c4e18a4082810b011a01844c3806a80631e0c88e8bdc803337dc0038019096a125c2488df3000a106c6f6832b006212646e987e11be900c600380531872006402484b5092217242e985d7092e0f9c2b180311b260014195803d1bca109469b860d1be6061c340865d0c320c641458de0807b01f463a867d05c228f2018c007003212d424b84251a6e0334018841b1bda12446f98005087e19743408187093237d46e9832b0fc1006600380051bee18341928019007a37b41158d370f8a202405880b52116137c6fa403d80321dc46fa4019800e00146fb83251bd6088c6f682291a6e10846f180911bca0a7c3df8d9301a2016c3048019028201cc0988ddd0166374c0d28045078a0f0c6f88825007a37e42a48092807b30e4585846b0cc600f4617826510723782022c0071bee0c946f582291a6e01cc05a82231fb237b200cc007012237946fb83251bd608a469b87bf1b26088c6f684211bc630dc00c80451bc21f1c2b94091800e014c6f58df7064a08a469b82231bda196c00c85771fb101be0fc80068067014c122402980a6259200ec43f0cc2061a002c007000a09b400e839f1e690076003800504da1012009c03500dd001600384b9000e014c00285f501ea185c3138629003a1efc00982b1000e014c00280f5003a17d430b86270c52004c74f814d1e5e0b6468180331ddd004e0098220803b001c0028fcb1e5e35c4114822b1e463c9c0998f30800b3cbc0488005003a35c2002c0530122025c76280991d3e001417f840b0812031447e8029024222fa04cc091081602d41274097800e108404b8168800b1efc6e08cdf013203840028eee813302441d58072812711dc2d240919e4e3cbc1158d7104463c8c696836b080a3cd200ec22920523c8a00dc053000e15ac00d801d237e39b41f88e010a623e1416f405d800e12c4075805d1fc1023e0298007069a18747cd8491092e175c24184850e760fcc023804d0042067c0a5803b187a03dc12a8dba810b00ac3db8257203d020625c800680ff12c4003407b9cda001a03cd0291ebd01a60a88d0a80c324b419081e680bf24c4890805f01860c840b7405f80a62594512899706be1c5a02ec1390015016602980070bea053425c87bd01fe3ca409c8021227d014e0dd8006809f0b6405e86191df500fe5b18fcc8067030c30c402f8766274a012c5c70b963f0200fc88f12d6269c4a490fd1265005609d80c0801f3d6c7b6822b1b09003600386130bea0302005c7bd000f002c08985df003e0054003851f005e00342258c8909de050c07e86730b1a1d7c5f9825d191e3dd43a887870b5607bc0b6809f0b76306c1c180a2801b007c02f800d001e00fc0ac400f805e00240c08092801b002c08985df003e00543398751001a06dc2d4400d8016044c2ef86730f0e01ea005c01f001604f42ef8965004a007c005813d0bbe00340a48049000e0fac39a801f12ca059404781ce801b00bc005801f03162592005c00900160294005800d001e134c049400f80661d52006c07f00f2058423e85df029d002e005801f001e050c00680791816194c0c885ae801b002c69186f1001e050c00386710bbe01841c881cb01f224c2005c00d009e002c0be812f0bda177c0db8c108017007c1ae805316b6177c005404f801a01fc05780790bbe2d6a006c01f000e050c269800d00fe058405781b500f217b46b9863505ce083c7e8400d828613442698007001a02dc24d8958801b134c0a18007001602441078d731d8e0562005cec702ed001e003800b0102002400680f100d2082c26981d1016e02440ae400d8226013c0048059000e177400f8015009e02040a187750e3e002402e8085001a00ba027c355003e005408980090016001c2ee802f0a16013c2698159010a02dc2f6847d0651013e04080070bba305c0278f91015605f2042c08100160d7405b4081803e002c02fc14902c6259202ec35d02f9016600f80150286001c2ee867300ba1e1c02c8101212e05f202ec0070bba007c4b280a71c4a05b2005c00b01e100ce2c6802e8017017c08780330092001c0178119000e01a400585dd00ba05f44ac80c300121dfc36a849c80bb17741ae800908a201fc68680f2806701a401980d7006603b4003403380d2007c0b6800702ca00cc0718213011e32ba019c049003e1bcc034816d12ca002c0198715093a0022005c01f01e2017400580990222021402480330e5a046c04081650de613b2040c0f100d2002c08880850b0a001c2ee80808237) (ReplayFast.packedGroup 6 0x3f64023800e806f001404084e9000203f424b8029006a34b401b877700e2052a01bc02909d2000407e80810922120c0628fd9006e052c01f800e806f000407e8491090603147ec81bf001d00be0248081005d00a600284e90052137401a803701c201cc7a3403789d2021a014c00501022f9400485d708f600d402b8029059a13a426e84d11b4a334c301894316b6315c0aa8041127500a600284e901022f9400484dd09a2042c01a8057005200dc041807d0122177c12c836f011a0324028403780523c4c061806f0442035c74d4031869a0302011c6290c4e0ae403b82b322de04f200fc0231a5a007a017c0ad00322882012c673071e00ba011cd751e8208ac7a2401f9e8a3d041118f3e803300240198005006e007c00c80d9092202c40cb864b0a5a0c5400582250046032401a83c100be177c33987870c621634124401f816a00dc00c800b0162137c0158fd901b2005c025873b00c6189c3158585004a12440cf85c90c9600c411080f50262007c3d98357009e018465885df0265013e11083a31d5d007e05a80b109be034400f804e804b012c0318627006e122c036813b004a00c2036c0630c4e00dc09d80ae80c702d4015803700961cec06c8c2508c1012e01b8053092d00de00c800b006e02d405884df006a3cc201bc0b10032009c090814b006703f4000401f81fe03cc28284e716d6030c0804019805602d47ec81e501be02d47e6800e802b046403080bd00c61b44014401389160082003c0a52115000e0398101017a264a000c0050002006409d813f0272002c009800d01460184085806d0006012c4c380150a560bec77340038002001400c813b027e04e4009800d024e000c00c8061000a04ec09f81390016004c0858035003e0f3483285df00da001c3168bfd0c92285c1a6811900e6107c73b86cd22520222003c01900c20004002813b027e04e40058013001a042c01a801f079a4194051806d0c5600cc3898007130e0bec05f4007800e247a019c001000a006409d8627001a01e470080da802b000400280190276004c0938139001a00cc001c0050276036c2b5853f0a92153c00a8d791cf63d4c7168ecb034a034c1568595060e000c0de4015800a04ec00a80371a9e35646c481a5055a16542c6809f060e298c0678d671a62015c06e82650dca357204fc1eb03da0abc6aa4037845200dc7418ed11ee2069406982ad0b2a06f2019c0050276036c0918078802b35141148e348027000400c80050026029c04f8005006a04ec036810d020a00546c38f6f045608a47ae8f5107761cfc1e7848b0176031c10d845a80030064002813b0002006401981491a8900ce0008019006603346c28093026e016c6c340cd803200140368093085a11e4051805b040e010c1204033819a00146ac81471a9e00d40858089060635d40198d84819b024c6c180cd01da13e44cb84991af604de23a81368293049c0024137839a1cac09b414782720012029c13b0009013e029804e807f014c01f414380a644c204ec05312d1007e029801e8073014c04e40078072001a09ec05303a504d602981de820f041c003413380a60772074c05301d104be0298134825736440034129840a001a091c1af000d02260298088823f014c0c9408380a6020a08ec0531379032606480068043001c02980208237014c2bb411980a62542089c0530869044602986d6821f014c47e410180a6278207fc053103503e602981d481eb0de400340f380a61642078c2c1000d03b678f800681d7014c4ed40e380a618ca070c0531395035e029890e81a3014c3a640cd8526001a060c053182502de7ce80068167014c8ad40af8c36001a055c613000d029e3068006814b18e400340a38c12001a04fc607000d02662fb8006812f17d40034093896a001a048c05312790236029896a80fb014c3dd407380a60dda038c05303d101ae029837c80cf157c003405b8ac6001a02bc05305b10146029896c808b184400340318c2e001a009c60f000d000602980070062004c000806700320014260842f085a01441dd80450c4e18a430382d9009207e40858105091620440464045800e014c2bb8dee8063004c0188f0e806b0cac0034013800e00c400c800500260cac00385630aca001430686090002049c09c80571cca034c01a881100b500d60298ebb05b2000401a8287050618b201ac0531d760b6413280d30aee45a40008045006a10fc32b86b300e23adc03581ef056a0cc48b38fb705523b5a038c27d04f218b2035cec90bae099475b901f03de0a9c1fc8e4a80af001c2b18565000a182400080570cfa217c3d283171df2090c74b8e1703b23c4414d8035035a10fc32b8b0b1e122b9c78640459d1619f474b403d80a60b641108e968027001c2b185650062004c19b8935126646bc6114013807a19dc32c8012807b014c00381ed006a15940028611006200f410c896b04ca0b6418081a31e16071427587bd1a0500f602981ed006a00c401e82170b5e1d6435c8927234a0e2c1af82ab06c900f600380310b5e1d443678753000a184402485630c1a1824000806717fa0be473883cd05c60dd4399403180a6001c01e80d50032001425a80450656049c09c87bd0062382c0fb8eaf048a3a9a018c007007a00140fc80190656042c25a81390f7a01244c380d500e2195c83c86590cee)) (q (ReplayFast.packedGroup 5 0x13740098f72806b19f408d8a3d1dbe0a0c009862c805f01240a3800107ce006c01781151e52404c26e8d84805f0f6402481470922172400083e7090a0f94097802d0052111c0f582650042006c02181830c520d341aa80ab00e60d0c20d80cb10f2075c0178037007e00d4094821f007900d603980350932087c07f8d62807f34ec69f8d391a4e31340b88d32806b126401a403d8aea35346af81ab1d6100de69a8d2f02f2352a01ac07301fe30246a4402f80e603cc6ba402980060e7a012c2a1119210fc32b86590d661994829808b1b26040c0738d951b2e0a948b34005828a0012011c0ef000900860968004803705040024013814e0012008c0450009002e6c186411af5000e0028139000a002c02d80670022004c39d8821008a12440018b4a8027001400580450272125a008c005006a00140058107008a016c03380a7027200040178491092e18547cd812f004209d414582810e0e153c0398119003d002e00281450015003e0d9806a8017025c05580010c52189c088800b17360932005c043012e02ac0008023000a002c09c8497092225bc01080491e51002e0008097015618a431381110016046c059851b0171002e04b80ab0c52000431381110086002c0118dad0499002e00281390002025c05586290c4e0444096800b031e025407d809b218602940e285550ab2055c23b87f51c560d14004820f0922032400780e50021003e7b183711261002e04b80ab0c520004313811100860a5415c851b02ad000e026802080030014040803f0002125c09d80da8003004c0048005001600a42978035007e03c401b800101021374012801b000604c40074025800a000449885df00521c44005835b0a5e00d401f80f1013a089401289a88027001c0028029001614bc01a803f01e2004c27c80508027001401b8081038a00a4005852f014e00d401f80f1145a044c3168f9f03460b34485400b800a00dc01480a70002020401a856b0016069c06b8d03025602a40308cb501fa44fc28281e505ae004a005c005010200dc014856b000200f40a1812b00b2002c1f6813921f2004c89f403f806e00a4000808100ae01e40338221007e1dc407681431a063a6a01fc005005200dc040807900ce088401a862f023e15242a780a70146000402b848f00f6125c2eb800908da03f409c8503018a050c4988d030c96019201cc0050102109402a4037800200dc0a1806f1a0600f201bc00500de00a402d8081006a002c0e280e9108613e44a5402980ba000402b81431e1d000600284e9005200040378221006a137401c8eae800313a4040800101fa12442418037015a02c405a801909be) (q (ReplayFast.packedGroup 4 0x79400d801f0012036a009c007001f01cc26e8f468017004c05280a08013000c1f283d907ce051c248848500860004097802d0016091c12b8009132e038c20289af136a045c68d4009828e124400083e7090a0f641f2812f005a002c12b80490012010c1e681151e52404c08c83a103b500260a3849100020f9c24283d907ca04bc016800b04a6010c0148257001e0024132801b079a000c08c80210049002e1ec8049028e002424885c900020f9c24283e5025e00b4014844704ca006c02183cd0006007431380ab0836002c039801509ba0784794803d0046265c012c5711329008e001802181ca10146ba8dc506e6167200ac04300e60004010801b0092000c092801503f6090c33e84010536045409a8119054602f46c2807501aa391c6048e06802b12442e48043004201cc000812f0bae174c2e781c5147a083c00a400b8922189c315800900021214097802d03d60994010801b0086173c23d80030662008c85f87e51f0a05d401d8357023a04240aa81730da600941e0800b132646447cb401d8092051c00484910b9200041f383e5025e008400d80430bae174c2e783cd000600d401780370c520d341aa80ab00e63ca420d82a1119210fc32e8681007a3d1400e8185229e02f201ec0e301d603e42ee903d09a63f4a01bc0b70c5a) (ReplayFast.packedGroup 3 0x580090002025c007400180020014003400180220004040805309210006000800900160204006400180220024001800b012602ac247850d092202641ec8edf01760314087815b0fce0024049800b0156026406285cb000600c40004005802200140a384908023002400585c9001f020405540098022002401c8053001e0aec24b40098022004c0218003002a00040978069002e009c01582f3010a095c0ba8d9d01ee05ac085807b0012052a00ac0110026010c2b58001025e000c0058033011d004e001861d00160ee4000400f8102014c0238497003234b2001c043023201cc00580130006003c03f84fd026e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31345 : (runProg 6 (evenMask 217) (s31345,get4 s31345 0) p31345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h47 h52 h54 h56 h63 h64 h76 h84 h90 h104 h106 h107 h109 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31345 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4386 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5279 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,Z6028,Z1790,Z1790⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7195,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4906 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z5423 u109 109),Z1110,Z1110⟩,⟨(R u57 Z2102 57),Z6320,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3422,(R (R Z7474 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z457,(R Z5043 u117 117),Z457,Z457⟩,⟨Z1353,(R Z5559 u109 109),Z1353,Z1353⟩,⟨(R Z2503 u110 110),(R (R Z6636 u40 40) u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3651,(R (R Z7707 u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z667,(R (R Z5136 u20 20) u84 84),Z667,Z667⟩,⟨Z1606,(R Z5727 u109 109),Z1606,Z1606⟩,⟨(R u126 Z2815 126),Z6870,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4482 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5315 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1854,Z6104,Z1854,Z1854⟩,⟨(R u126 Z3195 126),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z296,(R Z4939 u90 90),Z296,Z296⟩,⟨(R u7 Z1137 7),(R Z5445 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R Z6412 u28 28),Z2242,Z2242⟩,⟨Z3488,(R (R Z7528 u28 28) u47 47),Z3488,Z3488⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5071 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,Z5602,Z1391,Z1391⟩,⟨Z2570,(R Z6705 u47 47),Z2570,Z2570⟩,⟨Z3735,(R Z7740 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z705,(R (R (R Z5167 u20 20) u84 84) u109 109),Z705,Z705⟩,⟨Z1649,(R Z5800 u107 107),Z1649,Z1649⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6925,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4598 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5350 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,Z6176,Z1898,Z1898⟩,⟨Z3317,Z7300,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z329 71),(R Z4971 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5481 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2288 76),(R (R Z6476 u40 40) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3531,(R Z7588 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5091 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1495,(R Z5634 u117 117),Z1495,Z1495⟩,⟨Z2626,Z6757,Z2626,Z2626⟩,⟨Z3801,(R (R Z7777 u40 40) u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u71 Z751 71),(R Z5201 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5839 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4643 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5388 u90 90) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6252,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3359,(R Z7408 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z366 71),(R Z5004 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5512 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z6552 u28 28) u40 40) u104 104),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3594,(R (R (R Z7647 u28 28) u40 40) u104 104),Z3594,Z3594⟩⟩,⟨⟨Z623,(R (R Z5113 u20 20) u84 84),Z623,Z623⟩,⟨(R u63 Z1562 63),(R (R Z5683 u109 109) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2695,(R Z6829 u28 28),Z2695,Z2695⟩,⟨Z3854,(R Z7827 u47 47),Z3854,Z3854⟩⟩,⟨⟨(R u76 Z797 76),(R Z5238 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 Z1749 106),Z5950,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z3018,(R (R Z7090 u40 40) u104 104),Z3018,Z3018⟩,(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4405 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5286 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),Z6044,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3106,Z7208,Z3106,Z3106⟩⟩,⟨⟨Z267,(R (R (R Z4912 u20 20) u84 84) u107 107),Z267,Z267⟩,⟨Z1118,(R Z5427 u117 117),Z1118,Z1118⟩,⟨(R u106 Z2166 106),(R Z6340 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3428,(R Z7487 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1364 u28 28),Z5575,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),(R (R Z6656 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,(R (R Z7718 u40 40) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5142 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5733,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2825,(R (R Z6877 u40 40) u104 104),Z2825,Z2825⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4518 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5320 u90 90),Z917,Z917⟩,⟨(R Z1865 u104 104),Z6120,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 Z3203 126),Z7261,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4945 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5450 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,Z6428,Z2259,Z2259⟩,⟨Z3498,(R Z7536 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1427,(R (R Z5617 u107 107) u109 109),Z1427,Z1427⟩,⟨(R (R Z2586 u52 52) u54 54),Z6717,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3741,(R (R Z7751 u28 28) u47 47),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5173 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R (R Z5812 u107 107) u117 117),Z1654,Z1654⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z6932,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4614 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5357 u90 90),Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),Z6192,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3321,Z7313,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z333 71),Z4979,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1184,(R Z5486 u109 109),Z1184,Z1184⟩,⟨(R (R Z2318 u47 47) u61 61),Z6500,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3548,(R (R Z7600 u40 40) u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5096 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1499,(R Z5643 u117 117),Z1499,Z1499⟩,⟨Z2645,Z6770,Z2645,Z2645⟩,⟨Z3808,(R (R (R Z7789 u40 40) u52 52) u104 104),Z3808,Z3808⟩⟩,⟨⟨Z773,Z5208,Z773,Z773⟩,⟨(R u65 Z1703 65),(R Z5848 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),(R Z7024 u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4658 u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1079,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6268,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3376,(R (R Z7429 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z392 1),(R Z5008 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5516,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2454,Z6572,Z2454,Z2454⟩,⟨Z3613,(R Z7689 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z646,(R (R Z5120 u20 20) u84 84),Z646,Z646⟩,⟨(R u63 Z1569 63),Z5691,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6835,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3861,(R (R (R Z7835 u40 40) u52 52) u104 104),Z3861,Z3861⟩⟩,⟨⟨Z808,Z5245,Z808,Z808⟩,⟨Z1754,Z5976,Z1754,Z1754⟩,⟨(R u57 Z3022 57),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4434 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,Z5293,Z881,Z881⟩,⟨Z1820,Z6060,Z1820,Z1820⟩,⟨Z3117,Z7240,Z3117,Z3117⟩⟩,⟨⟨Z287,(R (R Z4916 u20 20) u84 84),Z287,Z287⟩,⟨Z1124,(R Z5434 u107 107),Z1124,Z1124⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6360,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3446,(R Z7512 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z493,(R (R Z5061 u20 20) u84 84),Z493,Z493⟩,⟨Z1373,(R Z5589 u107 107),Z1373,Z1373⟩,⟨(R u57 Z2524 57),(R (R Z6676 u40 40) u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3677,(R (R Z7726 u40 40) u104 104),Z3677,Z3677⟩⟩,⟨⟨Z683,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z683,Z683⟩,⟨Z1637,(R Z5739 u117 117),Z1637,Z1637⟩,⟨(R u56 Z2829 56),Z6887,(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4527,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R Z5332 u90 90) u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,Z6140,Z1871,Z1871⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7275 u47 47),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4953,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5458,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 Z2280 106),(R Z6440 u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3505,(R (R (R Z7559 u40 40) u52 52) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1447,(R Z5623 u107 107),Z1447,Z1447⟩,⟨Z2602,(R (R Z6726 u40 40) u104 104),Z2602,Z2602⟩,⟨Z3762,(R (R (R (R Z7760 u28 28) u40 40) u47 47) u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1658,(R Z5821 u109 109),Z1658,Z1658⟩,⟨(R u57 Z2933 57),(R Z6972 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4627 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R (R Z5365 u90 90) u109 109),Z1049,Z1049⟩,⟨(R (R Z1945 u40 40) u54 54),Z6212,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨Z3333,(R (R Z7378 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z337 7),Z4985,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),Z5492,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 Z2351 62),(R (R Z6516 u40 40) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3566,(R (R Z7623 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5102 u20 20) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1541 126),Z5656,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2658,Z6794,Z2658,Z2658⟩,⟨Z3827,(R (R (R Z7810 u40 40) u52 52) u104 104),Z3827,Z3827⟩⟩,⟨⟨Z782,(R Z5214 u109 109),Z782,Z782⟩,⟨Z1718,Z5894,Z1718,Z1718⟩,⟨(R u121 Z2960 121),(R Z7035 u47 47),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4199⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4679 u117 117),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5401 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z6288 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3385,(R Z7446 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),(R Z5027 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5530,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R Z6589 u47 47),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3617,(R Z7693 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5125 u20 20) u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1590,(R Z5703 u117 117),Z1590,Z1590⟩,⟨Z2731,(R (R (R Z6843 u28 28) u40 40) u104 104),Z2731,Z2731⟩,⟨Z3866,(R (R Z7845 u40 40) u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1758 106),(R Z5992 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z3032 57),(R (R Z7158 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4455 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z5301,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6080,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z3121 u122 122),(R Z7245 u47 47),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z292,Z4926,Z292,Z292⟩,⟨Z1128,Z5438,Z1128,Z1128⟩,⟨Z2198,(R (R Z6384 u40 40) u104 104),Z2198,Z2198⟩,⟨Z3469,Z7518,Z3469,Z3469⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5066 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1384,Z5596,Z1384,Z1384⟩,⟨(R u121 Z2542 121),(R (R Z6685 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,(R (R (R Z7736 u28 28) u40 40) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1641,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1641,Z1641⟩,⟨(R u63 Z2836 63),(R (R Z6912 u40 40) u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4590 u107 107) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z956,(R (R Z5344 u90 90) u109 109),Z956,Z956⟩,⟨Z1893,(R (R Z6152 u40 40) u104 104),Z1893,Z1893⟩,⟨(R u126 Z3302 126),(R (R (R Z7285 u40 40) u52 52) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4959,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R Z5473 u107 107) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6456 u28 28),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3522,Z7581,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5628 u109 109) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2610 u122 122),Z6748,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3778,(R (R Z7764 u28 28) u52 52),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R (R Z5828 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2940 57),(R (R Z6987 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4635 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1060,Z1060⟩,⟨Z1957,Z6236,Z1957,Z1957⟩,⟨Z3352,(R Z7392 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z361 71),(R Z4994 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5499 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),(R Z6536 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3575,(R Z7627 u47 47),Z3575,Z3575⟩⟩,⟨⟨Z606,(R (R Z5108 u20 20) u84 84),Z606,Z606⟩,⟨Z1554,(R (R Z5676 u107 107) u117 117),Z1554,Z1554⟩,⟨Z2663,(R (R Z6813 u40 40) u104 104),Z2663,Z2663⟩,⟨Z3832,(R (R Z7823 u40 40) u104 104),Z3832,Z3832⟩⟩,⟨⟨(R u76 Z790 76),Z5220,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u106 Z1740 106),Z5926,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7063 u40 40) u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,Z5418,Z1104,Z1104⟩,⟨(R u71 Z2023 71),Z6304,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3412,Z7461,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z431 65),(R Z5034 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5538 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2490,(R (R Z6612 u40 40) u104 104),Z2490,Z2490⟩,⟨Z3635,Z7698,Z3635,Z3635⟩⟩,⟨⟨Z657,(R (R Z5131 u20 20) u84 84),Z657,Z657⟩,⟨(R Z1602 u127 127),(R (R Z5721 u107 107) u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6858 u40 40) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3875⟩,⟨⟨(R u1 Z830 1),(R Z5264 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1768,(R (R Z6012 u40 40) u104 104),Z1768,Z1768⟩,⟨(R u121 Z3059 121),(R (R Z7166 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4340 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4390 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z5281 u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z6032,Z1797,Z1797⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7199 u47 47),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4907 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z5424,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6324,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3424,(R (R Z7479 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z5045,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1358,(R Z5560 u109 109),Z1358,Z1358⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6644 u47 47),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3656,(R (R Z7713 u40 40) u104 104),Z3656,Z3656⟩⟩,⟨⟨Z670,(R (R (R Z5139 u20 20) u84 84) u107 107),Z670,Z670⟩,⟨Z1614,(R (R Z5728 u109 109) u117 117),Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R (R Z6874 u40 40) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4484 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5316 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1859,Z6108,Z1859,Z1859⟩,⟨(R u126 Z3197 126),(R (R Z7254 u28 28) u47 47),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z297,(R Z4940 u90 90),Z297,Z297⟩,⟨(R u7 Z1139 7),(R Z5446 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z6416,Z2247,Z2247⟩,⟨Z3489,(R (R Z7529 u28 28) u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1392,Z5603,Z1392,Z1392⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6708 u47 47),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3737,(R (R (R Z7743 u28 28) u40 40) u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,(R (R Z5803 u107 107) u117 117),Z1650,Z1650⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6926,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4602 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R (R Z5354 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u117 117),Z6180,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3318,(R (R Z7302 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z330 71),Z4973,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5482 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2304,(R Z6484 u47 47),Z2304,Z2304⟩,⟨Z3534,(R Z7590 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1496,Z5636,Z1496,Z1496⟩,⟨Z2631,Z6758,Z2631,Z2631⟩,⟨Z3803,(R Z7779 u47 47),Z3803,Z3803⟩⟩,⟨⟨Z754,(R Z5202 u90 90),Z754,Z754⟩,⟨(R u65 Z1698 65),Z5841,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7003,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4644 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5390 u90 90) u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1975 u110 110),(R Z6256 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3372,Z7416,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z368 71),Z5005,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5513 u109 109),Z1235,Z1235⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6556 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3596,(R (R Z7668 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z625,(R (R Z5116 u20 20) u84 84),Z625,Z625⟩,⟨(R u63 Z1563 63),(R Z5685 u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2700,Z6830,Z2700,Z2700⟩,⟨Z3858,Z7829,Z3858,Z3858⟩⟩,⟨⟨Z800,(R Z5239 u109 109),Z800,Z800⟩,⟨Z1750,Z5960,Z1750,Z1750⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7102 u40 40) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4407 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5287 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),Z6048,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3114,(R (R Z7210 u40 40) u104 104),Z3114,Z3114⟩⟩,⟨⟨Z268,(R (R (R Z4913 u20 20) u84 84) u109 109),Z268,Z268⟩,⟨Z1119,Z5429,Z1119,Z1119⟩,⟨(R u106 Z2171 106),Z6348,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3430,(R (R Z7496 u40 40) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z5058 u20 20) u84 84),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1368,(R Z5577 u117 117),Z1368,Z1368⟩,⟨(R u57 Z2512 57),(R Z6664 u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3671,(R (R Z7723 u40 40) u104 104),Z3671,Z3671⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5143 u20 20) u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5734 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2826 56),(R Z6878 u47 47),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4522 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z5321 u90 90),Z935,Z935⟩,⟨(R Z1866 u104 104),Z6124,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z3208 126),(R Z7262 u47 47),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4946 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5452,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6429 u40 40) u104 104),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3500,(R (R Z7547 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1430 76),(R Z5618 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2589,Z6719,Z2589,Z2589⟩,⟨Z3756,(R (R Z7752 u28 28) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R Z5817 u109 109),Z1655,Z1655⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6939,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4615 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z5359 u90 90) u117 117),Z1044,Z1044⟩,⟨Z1924,(R Z6196 u28 28),Z1924,Z1924⟩,⟨Z3322,(R (R Z7327 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z334,Z4980,Z334,Z334⟩,⟨(R u56 Z1191 56),Z5488,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6508,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3550,(R (R Z7607 u40 40) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5097 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1530 126),(R Z5648 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2646,Z6772,Z2646,Z2646⟩,⟨Z3809,(R Z7791 u47 47),Z3809,Z3809⟩⟩,⟨⟨Z774,Z5209,Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5858 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),(R (R Z7027 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4659 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1082,(R (R Z5395 u90 90) u109 109),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6272,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3378,(R Z7434 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z398 1),Z5010,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5517 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2467,Z6576,Z2467,Z2467⟩,⟨Z3614,(R Z7690 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5121 u20 20) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1574,(R Z5694 u117 117),Z1574,Z1574⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6837 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3862,(R Z7837 u47 47),Z3862,Z3862⟩⟩,⟨⟨Z811,(R Z5249 u107 107),Z811,Z811⟩,⟨(R u106 Z1755 106),Z5980,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7147 u40 40) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4284 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4439 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R Z5294 u117 117),Z882,Z882⟩,⟨Z1822,Z6068,Z1822,Z1822⟩,⟨(R Z3118 u122 122),Z7241,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z288,(R (R (R Z4917 u20 20) u84 84) u117 117),Z288,Z288⟩,⟨Z1125,(R Z5435 u109 109),Z1125,Z1125⟩,⟨(R (R u106 Z2186 106) u122 122),Z6368,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3451,Z7515,Z3451,Z3451⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5062 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,Z5591,Z1374,Z1374⟩,⟨(R u57 Z2525 57),(R (R (R Z6677 u40 40) u47 47) u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3716,(R Z7727 u47 47),Z3716,Z3716⟩⟩,⟨⟨Z689,(R (R (R Z5158 u20 20) u84 84) u107 107),Z689,Z689⟩,⟨Z1638,(R Z5748 u117 117),Z1638,Z1638⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6896 u40 40) u104 104),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z5338 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,Z6144,Z1879,Z1879⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7278 u40 40) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4954,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5459,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6444 u52 52),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3517,(R (R Z7560 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1459,(R Z5625 u109 109),Z1459,Z1459⟩,⟨Z2605,Z6731,Z2605,Z2605⟩,⟨Z3763,(R (R (R (R Z7761 u28 28) u40 40) u52 52) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5181 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5823 u109 109),Z1659,Z1659⟩,⟨(R u57 Z2935 57),Z6976,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4628 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1050,(R Z5366 u90 90),Z1050,Z1050⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z6216 u40 40) u104 104),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z3335,(R (R Z7383 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z339 7),(R Z4987 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5494,Z1210,Z1210⟩,⟨(R u62 Z2356 62),(R Z6521 u47 47),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3568,(R (R (R Z7624 u40 40) u47 47) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5103 u20 20) u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1542 126),Z5658,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2660,Z6795,Z2660,Z2660⟩,⟨Z3828,(R (R Z7811 u40 40) u104 104),Z3828,Z3828⟩⟩,⟨⟨(R Z783 u12 12),Z5215,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1724,Z5898,Z1724,Z1724⟩,⟨(R u121 Z2961 121),(R (R Z7048 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4203⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4695 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5404 u90 90) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6292,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3386,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),(R Z5030 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5534 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z6592 u47 47),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3619,(R (R Z7694 u28 28) u47 47),Z3619,Z3619⟩⟩,⟨⟨Z652,(R (R Z5127 u20 20) u84 84),Z652,Z652⟩,⟨Z1591,(R (R Z5717 u107 107) u109 109),Z1591,Z1591⟩,⟨Z2732,(R (R Z6846 u28 28) u52 52),Z2732,Z2732⟩,⟨Z3868,(R (R (R (R Z7846 u40 40) u47 47) u52 52) u104 104),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z825 1),(R Z5259 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,Z5996,Z1761,Z1761⟩,⟨(R u57 Z3034 57),(R (R Z7163 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4462,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R Z5303 u117 117),Z897,Z897⟩,⟨Z1847,(R (R Z6084 u40 40) u104 104),Z1847,Z1847⟩,⟨(R Z3123 u122 122),(R Z7246 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z293,(R Z4929 u109 109),Z293,Z293⟩,⟨Z1129,(R Z5439 u117 117),Z1129,Z1129⟩,⟨Z2204,(R Z6392 u47 47),Z2204,Z2204⟩,⟨Z3470,(R Z7519 u47 47),Z3470,Z3470⟩⟩,⟨⟨Z519,(R (R Z5067 u20 20) u84 84),Z519,Z519⟩,⟨Z1388,(R Z5599 u107 107),Z1388,Z1388⟩,⟨(R u121 Z2547 121),(R (R Z6688 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3729,(R Z7737 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1642,(R Z5796 u107 107),Z1642,Z1642⟩,⟨Z2837,Z6918,Z2837,Z2837⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4594 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z5345 u90 90),Z958,Z958⟩,⟨Z1894,(R Z6160 u47 47),Z1894,Z1894⟩,⟨(R u126 Z3303 126),(R Z7287 u47 47),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4960,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5474 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2285,Z6460,Z2285,Z2285⟩,⟨Z3524,(R (R Z7583 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5088 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5630 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2611 u122 122),Z6752,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3780,(R (R Z7767 u28 28) u47 47),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z746 71),(R Z5193 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5830 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2941 57),Z6988,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4636 u109 109) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R (R Z5383 u90 90) u107 107),Z1070,Z1070⟩,⟨Z1969,Z6240,Z1969,Z1969⟩,⟨Z3353,Z7400,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z362 71),(R Z4998 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5504 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2368 62),(R Z6544 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3589,(R Z7631 u47 47),Z3589,Z3589⟩⟩,⟨⟨Z609,(R (R Z5109 u20 20) u84 84),Z609,Z609⟩,⟨Z1556,(R Z5678 u107 107),Z1556,Z1556⟩,⟨Z2664,Z6818,Z2664,Z2664⟩,⟨Z3833,(R (R (R Z7824 u40 40) u47 47) u104 104),Z3833,Z3833⟩⟩,⟨⟨(R u76 Z791 76),Z5222,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1741,Z5930,Z1741,Z1741⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7068,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4715 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5419,Z1105,Z1105⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨Z3413,(R (R Z7463 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z436,Z5036,Z436,Z436⟩,⟨(R Z1312 u28 28),Z5540,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2499,Z6616,Z2499,Z2499⟩,⟨Z3642,(R Z7702 u47 47),Z3642,Z3642⟩⟩,⟨⟨Z659,(R (R Z5132 u20 20) u84 84),Z659,Z659⟩,⟨(R Z1603 u127 127),(R Z5723 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6864 u40 40) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3876⟩,⟨⟨(R u65 Z840 65),Z5266,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z6016,Z1770,Z1770⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7167 u47 47),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4391 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5283 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),Z6036,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7204,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4909 u20 20) u84 84),Z247,Z247⟩,⟨Z1114,Z5425,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6328,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3425,(R (R (R Z7481 u40 40) u52 52) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5047 u117 117),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1360,(R Z5561 u109 109),Z1360,Z1360⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6648 u52 52),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3663,(R Z7715 u47 47),Z3663,Z3663⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5140 u20 20) u84 84) u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5730 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2818 126),(R (R (R Z6875 u40 40) u47 47) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4500 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R (R Z5318 u90 90) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1860,Z6112,Z1860,Z1860⟩,⟨(R u126 Z3199 126),(R (R Z7255 u28 28) u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z298,(R Z4941 u90 90),Z298,Z298⟩,⟨(R u7 Z1141 7),Z5447,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6420,Z2248,Z2248⟩,⟨Z3491,Z7532,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1393,(R Z5604 u117 117),Z1393,Z1393⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6712 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3738,(R (R Z7746 u28 28) u52 52),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,(R Z5805 u107 107),Z1652,Z1652⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6927 u40 40) u104 104),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4603 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R (R Z5355 u90 90) u109 109),Z969,Z969⟩,⟨(R (R Z1921 u109 109) u117 117),Z6184,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3319,Z7309,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z331 71),(R Z4975 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,(R Z5483 u109 109),Z1177,Z1177⟩,⟨Z2313,(R Z6488 u52 52),Z2313,Z2313⟩,⟨Z3545,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1497,Z5638,Z1497,Z1497⟩,⟨Z2632,(R (R Z6759 u40 40) u104 104),Z2632,Z2632⟩,⟨Z3805,(R (R Z7787 u40 40) u104 104),Z3805,Z3805⟩⟩,⟨⟨Z758,(R (R Z5204 u90 90) u117 117),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5843 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2954 121),Z7008,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4650,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R Z5391 u90 90) u109 109),Z1076,Z1076⟩,⟨(R (R Z1976 u104 104) u110 110),Z6260,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3373,(R (R Z7418 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z387,Z5006,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5514,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6560 u28 28) u47 47),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3609,(R (R (R Z7679 u40 40) u47 47) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z628,(R (R (R Z5118 u20 20) u84 84) u107 107),Z628,Z628⟩,⟨Z1564,Z5687,Z1564,Z1564⟩,⟨Z2706,Z6832,Z2706,Z2706⟩,⟨Z3859,(R Z7831 u47 47),Z3859,Z3859⟩⟩,⟨⟨(R u76 Z802 76),Z5240,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u106 Z1752 106),Z5964,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z3020 57),(R (R Z7123 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4408 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R Z5288 u109 109) u117 117),Z859,Z859⟩,⟨(R Z1817 u107 107),Z6052,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3115,Z7216,Z3115,Z3115⟩⟩,⟨⟨Z269,(R (R Z4914 u20 20) u84 84),Z269,Z269⟩,⟨Z1121,Z5431,Z1121,Z1121⟩,⟨(R u106 Z2177 106),Z6352,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3441,Z7505,Z3441,Z3441⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5059 u20 20) u84 84),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1369,(R Z5582 u117 117),Z1369,Z1369⟩,⟨(R u57 Z2515 57),Z6672,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3672,(R (R (R Z7724 u40 40) u47 47) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z679,(R (R (R Z5144 u20 20) u84 84) u117 117),Z679,Z679⟩,⟨Z1633,Z5736,Z1633,Z1633⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6880,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4523 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R (R Z5323 u90 90) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1869 u104 104),Z6128,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7267 u40 40) u104 104),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4950 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5456 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z6432 u40 40) u104 104),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3501,(R (R Z7557 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1439 76),(R Z5619 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2592,Z6720,Z2592,Z2592⟩,⟨Z3759,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5176 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,(R Z5818 u109 109),Z1656,Z1656⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R Z6941 u40 40) u104 104),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4623 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5361 u90 90),Z1046,Z1046⟩,⟨Z1929,Z6200,Z1929,Z1929⟩,⟨Z3324,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z335 7),(R Z4983 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1197 56),Z5489,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2320 u61 61),Z6512,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3563,(R (R Z7613 u40 40) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1535 126),(R Z5654 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2648,Z6775,Z2648,Z2648⟩,⟨Z3823,(R (R Z7798 u40 40) u104 104),Z3823,Z3823⟩⟩,⟨⟨(R Z779 u12 12),Z5210,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,(R Z5864 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2958 121),(R (R (R Z7028 u40 40) u47 47) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4666,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,(R Z5397 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R (R Z6276 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3382,Z7437,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z5021 u107 107) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1274 121),Z5519,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z6580,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3615,(R Z7691 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5122 u20 20) u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1580,Z5696,Z1580,Z1580⟩,⟨(R (R Z2717 u84 84) u120 120),Z6838,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3863,(R (R (R Z7843 u40 40) u47 47) u104 104),Z3863,Z3863⟩⟩,⟨⟨(R u1 Z814 1),(R Z5250 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1756 106),Z5984,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7153 u40 40) u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z5296,Z884,Z884⟩,⟨Z1827,Z6072,Z1827,Z1827⟩,⟨(R Z3119 u122 122),Z7242,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z290,(R (R Z4919 u20 20) u84 84),Z290,Z290⟩,⟨Z1126,Z5436,Z1126,Z1126⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6376,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3456,Z7516,Z3456,Z3456⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,Z5592,Z1375,Z1375⟩,⟨(R u121 Z2535 121),(R (R (R Z6680 u40 40) u47 47) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3718,(R Z7731 u47 47),Z3718,Z3718⟩⟩,⟨⟨Z692,(R (R (R Z5159 u20 20) u84 84) u107 107),Z692,Z692⟩,⟨Z1639,(R (R Z5789 u107 107) u109 109),Z1639,Z1639⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6904,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4530,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z5340 u90 90),Z943,Z943⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7283 u40 40) u104 104),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4955,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5460 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u106 Z2282 106),Z6448,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3519,(R (R Z7564 u47 47) u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1461,(R Z5626 u109 109),Z1461,Z1461⟩,⟨(R Z2607 u122 122),Z6741,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3775,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R (R Z5824 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2936 57),Z6978,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4631 u109 109),Z88,Z88⟩,⟨Z1051,(R Z5367 u90 90),Z1051,Z1051⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6224 u47 47),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z3341,(R (R Z7388 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),Z4989,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z5495 u117 117),Z1222,Z1222⟩,⟨(R u62 Z2358 62),(R Z6524 u47 47),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3570,(R (R (R Z7625 u40 40) u52 52) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z599,(R (R Z5104 u20 20) u84 84),Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z5659 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2661,(R (R Z6801 u40 40) u104 104),Z2661,Z2661⟩,⟨Z3829,(R (R Z7818 u40 40) u104 104),Z3829,Z3829⟩⟩,⟨⟨(R u76 Z785 76),Z5216,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1734 u42 42),Z5906,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2962 121),(R Z7050 u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4208⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4702,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5406 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6296,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3388,Z7454,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),(R Z5031 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5535,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6596 u52 52),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3620,(R (R Z7695 u28 28) u52 52),Z3620,Z3620⟩⟩,⟨⟨Z653,(R (R (R Z5129 u20 20) u84 84) u107 107),Z653,Z653⟩,⟨Z1600,(R Z5718 u107 107),Z1600,Z1600⟩,⟨Z2735,(R (R Z6851 u40 40) u104 104),Z2735,Z2735⟩,⟨Z3873,(R (R (R Z7847 u40 40) u47 47) u104 104),Z3873,Z3873⟩⟩,⟨⟨(R u1 Z827 1),(R Z5260 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z6004,Z1765,Z1765⟩,⟨(R u121 Z3046 121),(R (R (R Z7164 u40 40) u47 47) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z5308 u117 117),Z909,Z909⟩,⟨Z1848,(R Z6092 u47 47),Z1848,Z1848⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7247,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z294,(R Z4933 u117 117),Z294,Z294⟩,⟨(R u7 Z1132 7),Z5441,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u47 47),Z6404,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3471,(R Z7520 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5068 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1389,(R Z5600 u109 109),Z1389,Z1389⟩,⟨(R u121 Z2548 121),(R Z6689 u47 47),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3732,(R (R Z7738 u28 28) u47 47),Z3732,Z3732⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5165 u20 20) u84 84) u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1643,(R Z5797 u107 107),Z1643,Z1643⟩,⟨(R u63 Z2839 63),Z6920,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4595 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z5346 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,Z6168,Z1895,Z1895⟩,⟨(R u126 Z3306 126),(R Z7291 u47 47),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4966,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5475 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2286 76),Z6468,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3528,(R Z7586 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5089 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5632,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u122 122),Z6753,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3783,(R (R Z7768 u28 28) u52 52),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5199 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2945 57),Z6991,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4641 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5384 u90 90) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6244,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3355,Z7404,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),Z5000,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),Z5509,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6548 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3591,Z7636,Z3591,Z3591⟩⟩,⟨⟨Z620,(R (R Z5110 u20 20) u84 84),Z620,Z620⟩,⟨(R u63 Z1557 63),(R Z5680 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2665,(R (R Z6824 u40 40) u104 104),Z2665,Z2665⟩,⟨Z3835,(R (R (R Z7825 u40 40) u52 52) u104 104),Z3835,Z3835⟩⟩,⟨⟨(R u76 Z795 76),(R Z5231 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u106 Z1743 106),(R (R Z5934 u40 40) u104 104),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7077 u40 40) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4904 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,Z5420,Z1106,Z1106⟩,⟨(R u57 Z2095 57),(R Z6312 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3415,(R Z7471 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z440,(R Z5038 u117 117),Z440,Z440⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5551 u107 107) u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6620 u47 47),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3645,(R Z7703 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z663,(R (R Z5133 u20 20) u84 84),Z663,Z663⟩,⟨(R Z1604 u127 127),(R Z5725 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6866 u47 47),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3877⟩,⟨⟨(R u65 Z843 65),(R (R Z5277 u107 107) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z6020 u47 47),Z1773,Z1773⟩,⟨Z3071,(R (R Z7183 u40 40) u104 104),Z3071,Z3071⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4392 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z5285 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z6040,Z1814,Z1814⟩,⟨Z3104,Z7206,Z3104,Z3104⟩⟩,⟨⟨Z263,(R (R Z4910 u20 20) u84 84),Z263,Z263⟩,⟨Z1115,Z5426,Z1115,Z1115⟩,⟨(R u106 Z2164 106),(R (R Z6332 u40 40) u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3427,(R Z7483 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R u106 Z473 106),(R Z5052 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1363 u28 28),(R (R Z5562 u109 109) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,Z6652,Z2507,Z2507⟩,⟨Z3665,Z7717,Z3665,Z3665⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5141 u20 20) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5732,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R (R Z6876 u40 40) u52 52) u104 104),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5319 u90 90) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1864,Z6116,Z1864,Z1864⟩,⟨(R u126 Z3201 126),Z7258,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4944 u90 90) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5448,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,Z6424,Z2250,Z2250⟩,⟨Z3495,(R (R Z7534 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1426 76),Z5606,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2585 u54 54),Z6714,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3739,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5172 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,(R (R Z5807 u107 107) u117 117),Z1653,Z1653⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6929 u47 47),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4607 u107 107) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5356 u90 90),Z1023,Z1023⟩,⟨(R (R Z1922 u109 109) u117 117),Z6188,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3320,Z7311,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z332 71),Z4977,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5484 u109 109) u117 117),Z1182,Z1182⟩,⟨(R (R Z2316 u47 47) u61 61),Z6492,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3547,(R (R Z7595 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5095 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1498,(R Z5639 u117 117),Z1498,Z1498⟩,⟨(R Z2634 u52 52),Z6763,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3806,(R (R (R Z7788 u40 40) u47 47) u104 104),Z3806,Z3806⟩⟩,⟨⟨Z768,(R Z5206 u90 90),Z768,Z768⟩,⟨(R u65 Z1701 65),Z5845,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),(R (R Z7017 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z4652,Z141,Z141⟩,⟨Z1077,(R (R Z5392 u90 90) u109 109),Z1077,Z1077⟩,⟨Z1977,Z6264,Z1977,Z1977⟩,⟨Z3375,Z7427,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),Z5007,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5515,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6568 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3610,(R Z7688 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z631,(R (R (R Z5119 u20 20) u84 84) u109 109),Z631,Z631⟩,⟨(R u63 Z1566 63),(R Z5689 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2713 u120 120),(R (R Z6834 u40 40) u104 104),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3860,(R (R (R Z7834 u40 40) u47 47) u104 104),Z3860,Z3860⟩⟩,⟨⟨(R u76 Z803 76),(R Z5243 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u106 Z1753 106),Z5972,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z3021 57),(R Z7126 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4282 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4414,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5290 u109 109),Z864,Z864⟩,⟨Z1818,Z6056,Z1818,Z1818⟩,⟨Z3116,(R (R Z7222 u40 40) u104 104),Z3116,Z3116⟩⟩,⟨⟨Z270,(R (R Z4915 u20 20) u84 84),Z270,Z270⟩,⟨Z1123,Z5432,Z1123,Z1123⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6356,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3443,Z7508,Z3443,Z3443⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z5060 u20 20) u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1372,Z5587,Z1372,Z1372⟩,⟨(R u57 Z2518 57),(R (R Z6673 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R (R (R Z7725 u40 40) u52 52) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z680,(R (R Z5146 u20 20) u84 84),Z680,Z680⟩,⟨Z1634,Z5738,Z1634,Z1634⟩,⟨(R u56 Z2828 56),(R Z6882 u47 47),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3886⟩⟩,⟨⟨⟨Z35,(R Z4524 u109 109),Z35,Z35⟩,⟨(R Z940 u20 20),(R Z5325 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1870 u104 104),Z6136,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z3229 63),(R (R Z7273 u40 40) u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4952,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5457,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 Z2279 106),Z6436,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3503,(R (R (R Z7558 u40 40) u47 47) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5621 u107 107) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2598,Z6724,Z2598,Z2598⟩,⟨Z3760,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5178 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1657,(R (R Z5819 u109 109) u117 117),Z1657,Z1657⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z6955,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4624 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,(R (R Z5364 u90 90) u107 107),Z1047,Z1047⟩,⟨Z1931,Z6208,Z1931,Z1931⟩,⟨Z3326,(R Z7367 u47 47),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),Z4984,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1202 56),(R Z5490 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z6513 u40 40) u104 104),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3564,(R Z7615 u47 47),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5100 u20 20) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1536 126),(R Z5655 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2649,(R (R Z6788 u40 40) u104 104),Z2649,Z2649⟩,⟨Z3826,(R (R Z7808 u40 40) u104 104),Z3826,Z3826⟩⟩,⟨⟨(R Z780 u12 12),(R Z5213 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1713,Z5878,Z1713,Z1713⟩,⟨(R u121 Z2959 121),(R Z7031 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4667,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5399 u90 90) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z6284 u47 47),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3384,(R (R Z7439 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5025 u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5527,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6584 u40 40) u104 104),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3616,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1585,(R Z5698 u117 117),Z1585,Z1585⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6839 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3864,(R (R (R Z7844 u40 40) u52 52) u104 104),Z3864,Z3864⟩⟩,⟨⟨(R u1 Z817 1),(R Z5254 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5988,Z1757,Z1757⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7155 u47 47),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4453 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R Z5299 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,Z6076,Z1833,Z1833⟩,⟨(R Z3120 u122 122),(R (R Z7243 u40 40) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z291,Z4922,Z291,Z291⟩,⟨Z1127,Z5437,Z1127,Z1127⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6380,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3458,(R (R Z7517 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1376,(R Z5594 u117 117),Z1376,Z1376⟩,⟨(R u121 Z2541 121),(R (R (R Z6684 u40 40) u52 52) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,(R Z7734 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1640,(R (R Z5790 u107 107) u109 109),Z1640,Z1640⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6905,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4539 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,(R (R Z5343 u90 90) u107 107),Z954,Z954⟩,⟨Z1888,(R (R Z6149 u40 40) u104 104),Z1888,Z1888⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R (R Z7284 u40 40) u47 47) u104 104),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4958 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5462,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6452,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3521,(R (R Z7573 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5627 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2608 u122 122),(R (R Z6743 u40 40) u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3776,(R (R Z7763 u28 28) u47 47),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5185 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5826 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),(R Z6979 u47 47),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4634 u109 109) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5371 u90 90),Z1054,Z1054⟩,⟨Z1956,Z6232,Z1956,Z1956⟩,⟨Z3351,(R (R (R Z7389 u40 40) u47 47) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),Z4991,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),Z5497,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2362 62),Z6532,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3572,(R (R Z7626 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z605,(R (R (R Z5107 u20 20) u84 84) u109 109),Z605,Z605⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨Z2662,Z6807,Z2662,Z2662⟩,⟨Z3830,(R Z7820 u47 47),Z3830,Z3830⟩⟩,⟨⟨Z788,(R Z5218 u117 117),Z788,Z788⟩,⟨(R Z1736 u42 42),Z5910,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2963 121),Z7054,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4713 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5413 u90 90) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6300,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3390,(R (R Z7456 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5032 u109 109) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5536,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2487,Z6600,Z2487,Z2487⟩,⟨Z3633,(R Z7696 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z654,(R (R (R Z5130 u20 20) u84 84) u109 109),Z654,Z654⟩,⟨(R Z1601 u127 127),(R Z5719 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2738,Z6855,Z2738,Z2738⟩,⟨Z3874,(R (R (R Z7848 u40 40) u52 52) u104 104),Z3874,Z3874⟩⟩,⟨⟨(R u1 Z828 1),Z5261,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1767,Z6008,Z1767,Z1767⟩,⟨(R u121 Z3048 121),(R (R (R Z7165 u40 40) u52 52) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4478 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5314 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,Z6100,Z1853,Z1853⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R Z7248 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z295,(R Z4937 u90 90),Z295,Z295⟩,⟨(R u7 Z1135 7),Z5443,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u47 47),Z6408,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3472,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1390,Z5601,Z1390,Z1390⟩,⟨Z2560,(R (R Z6704 u47 47) u52 52),Z2560,Z2560⟩,⟨Z3733,(R (R Z7739 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1646,(R (R Z5798 u107 107) u117 117),Z1646,Z1646⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6922 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4596 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R Z5348 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z6172,Z1897,Z1897⟩,⟨(R (R Z3315 u120 120) u127 127),Z7293,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4968,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5479 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2287 76),Z6472,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3530,Z7587,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5090 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1487,Z5633,Z1487,Z1487⟩,⟨Z2613,Z6755,Z2613,Z2613⟩,⟨Z3789,(R (R Z7771 u40 40) u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5200 u90 90) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5838,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4642 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u117 117),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6248,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3357,(R (R Z7406 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z365 71),(R Z5003 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5510,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z6549 u28 28) u40 40) u104 104),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3593,Z7639,Z3593,Z3593⟩⟩,⟨⟨Z621,(R (R (R Z5111 u20 20) u84 84) u117 117),Z621,Z621⟩,⟨(R u63 Z1560 63),(R Z5681 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2694,Z6825,Z2694,Z2694⟩,⟨Z3837,(R (R Z7826 u40 40) u104 104),Z3837,Z3837⟩⟩,⟨⟨(R u76 Z796 76),Z5233,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u106 Z1746 106),(R Z5942 u47 47),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7084,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5422 u107 107),Z1108,Z1108⟩,⟨(R u57 Z2100 57),Z6316,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3418,(R Z7472 u52 52),Z3418,Z3418⟩⟩,⟨⟨Z446,Z5040,Z446,Z446⟩,⟨Z1341,(R Z5557 u107 107),Z1341,Z1341⟩,⟨(R (R Z2502 u104 104) u110 110),Z6632,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3649,Z7705,Z3649,Z3649⟩⟩,⟨⟨Z665,(R (R (R Z5134 u20 20) u84 84) u117 117),Z665,Z665⟩,⟨(R Z1605 u127 127),(R Z5726 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6869 u40 40) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3878⟩,⟨⟨(R u65 Z845 65),(R Z5278 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z6024 u52 52),Z1788,Z1788⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7185 u47 47),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31345 ok31345)
