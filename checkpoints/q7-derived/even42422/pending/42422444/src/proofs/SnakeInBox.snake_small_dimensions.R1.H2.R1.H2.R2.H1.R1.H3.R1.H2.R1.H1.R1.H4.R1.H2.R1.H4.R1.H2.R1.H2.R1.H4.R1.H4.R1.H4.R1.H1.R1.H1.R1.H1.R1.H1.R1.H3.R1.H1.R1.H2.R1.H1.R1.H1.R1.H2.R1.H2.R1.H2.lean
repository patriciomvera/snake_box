import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28578 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008911876090232856) (lf 90117) (lf 90117)) (node (lf 103915460059301) (lf 16643981402) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106603593) (lf 1130514568150859812) (lf 48934106603593) (lf 48934106603593)) (lf 3187075)) (node (node (lf 647185) (lf 8486403079600620503068) (lf 647185) (lf 647185)) (node (lf 135801968320663) (lf 1008908578226700346) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913288357382577635406) (lf 7010429357724455305228) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3424567)) (node (node (lf 12215107735) (lf 7114244136) (lf 12215107735) (lf 12215107735)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 61030076801099) (lf 936831191234117654) (lf 61030076801099) (lf 61030076801099)) (lf 3391859)) (node (node (lf 11476967587) (lf 9150620983040286703660) (lf 11476967587) (lf 11476967587)) (node (lf 13826089098) (lf 1130494775867523092) (lf 13826089098) (lf 13826089098)) (node (lf 991349) (lf 8781623046772594769956) (lf 991349) (lf 991349)) (lf 17046683659))) (node (node (node (lf 1597579) (lf 1144030862041055256) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 7379535399074901999670) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 138001058709546) (lf 53332287234073) (lf 53332287234073)) (lf 3326217)) (node (node (lf 3288473613) (lf 9371954881531346681884) (lf 3288473613) (lf 3288473613)) (node (lf 32439015923739) (lf 8265096213702441074752) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 972854491231813644) (lf 7181492323) (lf 7181492323)) (lf 3457353)) (node (node (lf 10404369013426366930954) (lf 11543461932) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 6644392003) (lf 1026943867054456922) (lf 6644392003) (lf 6644392003)) (node (lf 15906676909) (lf 7969876227838769135638) (lf 15906676909) (lf 15906676909)) (lf 3416479)) (node (node (lf 125355869642914) (lf 139650191573046) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 1130494776001740822) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 7453367404769078444074) (lf 7986667575) (lf 7986667575)) (lf 123151745499147))) (node (node (node (lf 11074183301) (lf 864776894657396764) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 8486457137089800208438) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905995) (lf 1130534360165761072) (lf 52232909905995) (lf 52232909905995)) (lf 3195163)) (node (node (lf 5570256915) (lf 15033172008) (lf 5570256915) (lf 5570256915)) (node (lf 12685107357) (lf 954873079279550536) (lf 12685107357) (lf 12685107357)) (node (lf 15906676901) (lf 7674755338759085572108) (lf 15906676901) (lf 15906676901)) (lf 3490135)) (node (node (lf 10478164980977407000588) (lf 9371783753541599313964) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 1144050653250650218) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960177) (lf 7453250302382673575962) (lf 16040960177) (lf 16040960177)) (lf 9328836632)) (node (node (lf 1035927981531652258) (lf 126456722931776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15101206729) (lf 1130500273828397082) (lf 15101206729) (lf 15101206729)) (node (lf 2056315) (lf 114361558089808) (lf 2056315) (lf 2056315)) (lf 1144000075715018776))) (node (node (node (lf 352267) (lf 125354795368476) (lf 352267) (lf 352267)) (node (lf 65425170161703) (lf 900822186095870010) (lf 65425170161703) (lf 65425170161703)) (node (lf 761941) (lf 138002266046538) (lf 761941) (lf 761941)) (lf 3260711)) (node (node (lf 954848892909928580) (lf 105559156588584) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372719) (lf 9150593976835685220424) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892519) (lf 828753600833699860) (lf 1892519) (lf 1892519)) (lf 3424613)) (node (node (lf 104464276209814) (lf 9371900847131911159852) (lf 104464276209814) (lf 104464276209814)) (node (lf 5973286981) (lf 1130493675819008012) (lf 5973286981) (lf 5973286981)) (node (lf 811091) (lf 972888576092618784) (lf 811091) (lf 811091)) (lf 1008900880973791243)) (node (node (lf 837765199746654346) (lf 125358553464916) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311307530437) (lf 138001863180320) (lf 119311307530437) (lf 119311307530437)) (lf 1941725) (lf 15435874328)))) (node (node (node (node (lf 155659) (lf 954873077803057176) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 15033253984) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769431) (lf 1130496976098770982) (lf 66526963769431) (lf 66526963769431)) (lf 3252619)) (node (node (lf 1433745) (lf 8486457122796149047324) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 1144016568390074426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018337) (lf 7969660049559096819724) (lf 53332690018337) (lf 53332690018337)) (lf 3211583)) (node (node (lf 2214797335) (lf 136347495645224) (lf 2214797335) (lf 2214797335)) (node (lf 175926222913568) (lf 1144030862041235540) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261609034) (lf 7969732112650693017622) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619)) (node (node (lf 12013854883) (lf 9372062976718496792620) (lf 12013854883) (lf 12013854883)) (node (lf 6241787979) (lf 138001058529300) (lf 6241787979) (lf 6241787979)) (node (lf 2007269) (lf 7969786164642314584102) (lf 2007269) (lf 2007269)) (lf 1144016569262653498))) (node (node (node (lf 873787397950750852) (lf 7114244120) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16040452263) (lf 7379562420672666271798) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 1130517867088445482) (lf 136904298930389) (lf 136904298930389)) (lf 3260685)) (node (node (lf 3288604689) (lf 11543085096) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 1026926274868330560) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (lf 3457357)) (node (node (lf 6862900449933387776138) (lf 11543593004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 1035953265466703962) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324303) (lf 8781623039076013375510) (lf 69826438324303) (lf 69826438324303)) (lf 3539325)) (node (node (lf 1368103) (lf 12482986042) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 138001058545686) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 7969876242132420296752) (lf 17114783975) (lf 17114783975)) (lf 139646433181707))) (node (node (node (lf 1677860869) (lf 1144000075715117084) (lf 1677860869) (lf 1677860869)) (node (lf 1466419) (lf 1026920777310191670) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 134704671424600) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375389)) (node (node (lf 14161191059) (lf 16643981352) (lf 14161191059) (lf 14161191059)) (node (lf 864795044787617948) (lf 1026930672914841672) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61029808365607) (lf 6493929535256949604372) (lf 61029808365607) (lf 61029808365607)) (lf 3473755)) (node (node (lf 103914386186381) (lf 864785693569187884) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 137999716098084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941713) (lf 972878684917268506) (lf 1941713) (lf 1941713)) (lf 1144000076588236828)) (node (node (lf 3288670245) (lf 116561655005256) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 1130517866014703642) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 7969930296323065118788) (lf 1007675) (lf 1007675)) (lf 11543085080))) (node (node (node (lf 1400971) (lf 139648446742556) (lf 1400971) (lf 1400971)) (node (lf 11437512780695877238806) (lf 9371846811632964010042) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 1130534362313244752) (lf 15101304989) (lf 15101304989)) (lf 3244331)) (node (node (lf 116558702747780) (lf 109956934729768) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117023) (lf 1035937872572366920) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 7969786154746709934100) (lf 1892581) (lf 1892581)) (lf 3359079)) (node (node (lf 53330676293657) (lf 1116987273641639980) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564270277) (lf 138001058463756) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 7969741127546529169444) (lf 2007219) (lf 2007219)) (lf 14227767307)) (node (node (lf 26941055131685) (lf 139652204838996) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 138003205521440) (lf 119311307415701) (lf 119311307415701)) (lf 2089087) (lf 837769590141796376)))) (node (node (node (node (lf 548899) (lf 1026930672914726936) (lf 548899) (lf 548899)) (node (lf 8707655931444491223180) (lf 136354743648356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882073) (lf 138001058676774) (lf 66526426882073) (lf 66526426882073)) (lf 3449251)) (node (node (lf 1695883) (lf 1144000075715493916) (lf 1695883) (lf 1695883)) (node (lf 12886417590) (lf 900825484630753344) (lf 12886417590) (lf 12886417590)) (node (lf 12986944727638820388896) (lf 6051225687487578062860) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3350935)) (node (node (lf 5972893717) (lf 136347495776296) (lf 5972893717) (lf 5972893717)) (node (lf 869299194305118384) (lf 136347495645270) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315742821) (lf 7969786155846221561878) (lf 7315742821) (lf 7315742821)) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7315480645) (lf 1103500665894404116) (lf 7315480645) (lf 7315480645)) (node (lf 8121147495) (lf 936849888703545382) (lf 8121147495) (lf 8121147495)) (lf 109960491614280))) (node (node (node (lf 303109) (lf 7114276888) (lf 303109) (lf 303109)) (node (lf 11215908654132547092496) (lf 900819987072614454) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123159866671304) (lf 138001058758704) (lf 123159866671304) (lf 123159866671304)) (lf 3244303)) (node (node (lf 14026940557) (lf 1144008871808172072) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 1026926274868363328) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134604257418382426180) (lf 7453277316283856453644) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375445)) (node (node (lf 837756402512576650) (lf 7822239236948668891180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161633475) (lf 139646433312858) (lf 14161633475) (lf 14161633475)) (node (lf 17114718439) (lf 6272631660065350516762) (lf 17114718439) (lf 17114718439)) (lf 3441023)) (node (node (lf 1324114368224616482) (lf 136351925076026) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1695947) (lf 1103500666028621846) (lf 1695947) (lf 1695947)) (node (lf 1693419988264583256) (lf 936853188446388286) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 125351439925259))) (node (node (node (lf 4899282969) (lf 100066027552796) (lf 4899282969) (lf 4899282969)) (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 1130511271360757822) (lf 1810525) (lf 1810525)) (lf 3277089)) (node (node (lf 12013756563) (lf 900819985864507432) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 1008916274136957000) (lf 69823350956087) (lf 69823350956087)) (node (lf 1612353544697692198) (lf 828747003763834900) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3318163)) (node (node (lf 846763051944411276) (lf 8265042159511796252716) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13826064578) (lf 138002266234954) (lf 13826064578) (lf 13826064578)) (node (lf 130857723101360) (lf 972870983906312224) (lf 130857723101360) (lf 130857723101360)) (lf 102263909990440)) (node (node (lf 10994520700901422022666) (lf 125357748158536) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5839151123) (lf 137999715434528) (lf 5839151123) (lf 5839151123)) (lf 893021) (lf 12482723864))) (node (node (node (lf 80999653353768227677749252) (lf 7379562406379015110684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 1116994970223034426) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 5534689831825006821388) (lf 53332690034767) (lf 53332690034767)) (lf 3522861)) (node (node (lf 1252030384833749010) (lf 1117002666804314152) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 140200551833775) (lf 116554273046612) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892553) (lf 101165002637332) (lf 1892553) (lf 1892553)) (lf 3359083)) (node (node (lf 10625756967207516176400) (lf 1035922479141044268) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1777865) (lf 137998105296908) (lf 1777865) (lf 1777865)) (node (lf 2023603) (lf 7969786163542802956324) (lf 2023603) (lf 2023603)) (lf 15033524320)) (node (node (lf 26941055082509) (lf 15435874390) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 1130494776941264932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884496544902529118) (lf 1144014369366392856)))) (node (node (node (node (lf 1335429) (lf 116554004594712) (lf 1335429) (lf 1335429)) (node (lf 11879702699) (lf 139653412798566) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 1103500667102363686) (lf 66526426865737) (lf 66526426865737)) (lf 3178761)) (node (node (lf 927837191354318986) (lf 1116978477548650524) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 136352328261814) (lf 900825485704495168) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101264080) (lf 7453178237092054122508) (lf 15101264080) (lf 15101264080)) (lf 3506497)) (node (node (lf 50031738724379) (lf 105564659515436) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115490054320) (lf 1144039658134208598) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315693613) (lf 936849887629803542) (lf 7315693613) (lf 7315693613)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 125356540198966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124504285802479684) (lf 1130488178931875862) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8523800663) (lf 972868785286086694) (lf 8523800663) (lf 8523800663)) (lf 116557561413716))) (node (node (node (lf 4630683653) (lf 1144037459110920216) (lf 4630683653) (lf 4630683653)) (node (lf 106114751783085) (lf 9150485880549023481910) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454554312) (lf 1103496269726875696) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162391)) (node (node (lf 1543675923) (lf 13422362664) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 1144019866924957760) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 909828289194442764) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490133)) (node (node (lf 51129505521691) (lf 837764094731173932) (lf 51129505521691) (lf 51129505521691)) (node (lf 6778593349) (lf 1144037459111002208) (lf 6778593349) (lf 6778593349)) (node (lf 17114718383) (lf 6272640667264605274138) (lf 17114718383) (lf 17114718383)) (lf 2684551179)) (node (node (lf 100067236438178) (lf 12885606464) (lf 100067236438178) (lf 100067236438178)) (node (lf 6510223433) (lf 137999044313114) (lf 6510223433) (lf 6510223433)) (node (lf 16712130777) (lf 107764488323140) (lf 16712130777) (lf 16712130777)) (lf 900805692213133336))) (node (node (node (lf 1188989886728962064) (lf 116558702215196) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1499191) (lf 9371972910223507357750) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1130534361105285182) (lf 6241869853) (lf 6241869853)) (lf 3227941)) (node (node (lf 10182728842672787832836) (lf 102260621656104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1432213955031851062) (lf 1144024264971337800) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1958119) (lf 936830091722489876) (lf 1958119) (lf 1958119)) (lf 3490145)) (node (node (lf 990895282651824268) (lf 954857684774584364) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15436726466) (lf 1130484879725854732) (lf 15436726466) (lf 15436726466)) (node (lf 974947) (lf 118759604551712) (lf 974947) (lf 974947)) (lf 11543085067)) (node (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 16443179040) (lf 1744981) (lf 1744981)) (lf 2056381) (lf 704536))) (node (node (node (lf 702640716170477700) (lf 900805693153017884) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669479) (lf 102261695660090) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 6124985642184786214924) (lf 69825364451415) (lf 69825364451415)) (lf 3260721)) (node (node (lf 100615985488019) (lf 1035944469373550632) (lf 100615985488019) (lf 100615985488019)) (node (lf 9371810785588751548574) (lf 1008922871206723668) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2040009) (lf 738672804677025814) (lf 2040009) (lf 2040009)) (lf 3285391)) (node (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 6107521091) (lf 1130488178797658132) (lf 6107521091) (lf 6107521091)) (node (lf 1859795) (lf 972878685588357156) (lf 1859795) (lf 1859795)) (lf 868363)) (node (node (lf 11068532859376786243596) (lf 15033172058) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12618104422856315822162) (lf 134702523777060) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1148555360443678910) (lf 1144016568389681176))))) (node (node (node (node (node (lf 155653) (lf 105560230330392) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 17046683738) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 1130517866685792292) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 148439304372234) (lf 900805694495195164) (lf 148439304372234) (lf 148439304372234)) (node (lf 7010591510958326464662) (lf 9371954898024021098554) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 100066162565266) (lf 136347495612456) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356162593) (lf 9371954912317672259668) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076801067) (lf 972859988789952534) (lf 61030076801067) (lf 61030076801067)) (lf 3424627)) (node (node (lf 12013838499) (lf 9371981911925203976236) (lf 12013838499) (lf 12013838499)) (node (lf 13624688778) (lf 1130496974890811412) (lf 13624688778) (lf 13624688778)) (node (lf 958565) (lf 828755801064947750) (lf 958565) (lf 958565)) (lf 864791188308672523))) (node (node (node (lf 1335443) (lf 6040502296) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 837769592289312822) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 1130507971483648042) (lf 66526963769369) (lf 66526963769369)) (lf 3178765)) (node (node (lf 270353) (lf 1026906484061798428) (lf 270353) (lf 270353)) (node (lf 11585104751532957909034) (lf 9150539929242110165056) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 828752500785184780) (lf 15504023779) (lf 15504023779)) (lf 3490121)) (node (node (lf 10404369013426299748362) (lf 123156845821996) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1614019) (lf 123152416637018) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 7969903249436533407766) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 1026915284114751620) (lf 105565599039546) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 1130496975025029142) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 972870984309342250) (lf 17114800375) (lf 17114800375)) (lf 123154631229530))) (node (node (node (lf 13221666949) (lf 900805692213231644) (lf 13221666949) (lf 13221666949)) (node (lf 11879686289) (lf 954863183674900534) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 138001461477438) (lf 52232909905947) (lf 52232909905947)) (lf 3244315)) (node (node (lf 10134659219) (lf 15301640232) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 9150539933640156676168) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 909804096851623948) (lf 15369543845) (lf 15369543845)) (lf 3359067)) (node (node (lf 86322065875085) (lf 864785692495446060) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 137998105485324) (lf 125908377182341) (lf 125908377182341)) (node (lf 1958097) (lf 7969759136447480545306) (lf 1958097) (lf 1958097)) (lf 10469212171)) (node (node (lf 26940786663461) (lf 12885770304) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399313) (lf 138001058578458) (lf 14027399313) (lf 14027399313)) (node (lf 1040507) (lf 118759604600920) (lf 1040507) (lf 1040507)) (lf 327704))) (node (node (node (lf 614411) (lf 126454307012636) (lf 614411) (lf 614411)) (node (lf 65425170161687) (lf 8265042167208377647162) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241820701) (lf 1130534361910591562) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 116558702747794) (lf 1008911876090232872) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372703) (lf 9371954905720602493000) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911075) (lf 7969741118750436147220) (lf 16040911075) (lf 16040911075)) (lf 3457381)) (node (node (lf 35736342732825) (lf 94564040491052) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973352521) (lf 1130494775330652172) (lf 5973352521) (lf 5973352521)) (node (lf 111830139851395718072385586) (lf 972891874627551264) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144008872681259052)) (node (node (lf 837764100167843978) (lf 126458065109076) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119311307530389) (lf 138002265882656) (lf 119311307530389) (lf 119311307530389)) (lf 1941693) (lf 868376)))) (node (node (node (node (lf 286731) (lf 109956934729752) (lf 286731) (lf 286731)) (node (lf 130303739076749) (lf 136354475212896) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348761) (lf 1103478676869480486) (lf 53332287348761) (lf 53332287348761)) (lf 3285391)) (node (node (lf 1695889) (lf 954848890023739420) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 9372062984415078187066) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 666609716973174796) (lf 53332689952801) (lf 53332689952801)) (lf 3244351)) (node (node (lf 48930482233367) (lf 139646433181736) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691421873) (lf 9372062998708729348180) (lf 106115691421873) (lf 106115691421873)) (node (lf 109412288176133265261609002) (lf 828753600967917590) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481)) (node (node (lf 15235080355) (lf 102266795671606) (lf 15235080355) (lf 15235080355)) (node (lf 7315529803) (lf 1130507970007253012) (lf 7315529803) (lf 7315529803)) (node (lf 2007253) (lf 855785095410728998) (lf 2007253) (lf 2007253)) (lf 105559156588555))) (node (node (node (lf 1089541) (lf 136347495612440) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 9371810780636921724982) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026697) (lf 1130522265135022122) (lf 136903762026697) (lf 136903762026697)) (lf 3293453)) (node (node (lf 5436088337) (lf 94563771711528) (lf 5436088337) (lf 5436088337)) (node (lf 105016045559979) (lf 1116998268757917760) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007331) (lf 828755799320117260) (lf 15504007331) (lf 15504007331)) (lf 3490125)) (node (node (lf 711654513434574986) (lf 136350985551916) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1663171) (lf 1144039658134208602) (lf 1663171) (lf 1663171)) (node (lf 69826438291535) (lf 765696601867157530) (lf 69826438291535) (lf 69826438291535)) (lf 3359103)) (node (node (lf 30239321546787) (lf 123157785346106) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027448523) (lf 1130507970141470742) (lf 14027448523) (lf 14027448523)) (node (lf 17114783927) (lf 972874282844225584) (lf 17114783927) (lf 17114783927)) (lf 139647305891930))) (node (node (node (lf 2751668229) (lf 94568469331996) (lf 2751668229) (lf 2751668229)) (node (lf 3959873587) (lf 1035927976699150390) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 138003206307928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178785)) (node (node (lf 10403111059) (lf 17046683688) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 109958277021768) (lf 1564735) (lf 1564735)) (node (lf 65428391780391) (lf 828744804740546580) (lf 65428391780391) (lf 65428391780391)) (lf 3490139)) (node (node (lf 121506572230797) (lf 9371810775139363586092) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696404100) (lf 138000521404464) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941681) (lf 101166075904032) (lf 1941681) (lf 1941681)) (lf 94567328481320)) (node (node (lf 1333091880732508196) (lf 13422477384) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5839167571) (lf 137999044821018) (lf 5839167571) (lf 5839167571)) (lf 2089211) (lf 1035922479140667416))) (node (node (node (lf 1663115) (lf 7379517370382741323804) (lf 1663115) (lf 1663115)) (node (lf 105015777091763) (lf 8265096210403906191418) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 134704670687320) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 1237015) (lf 109957203165224) (lf 1237015) (lf 1237015)) (node (lf 140200551866551) (lf 9371981927318366765128) (lf 140200551866551) (lf 140200551866551)) (node (lf 16711999717) (lf 855785094202769428) (lf 16711999717) (lf 16711999717)) (lf 3408231)) (node (node (lf 10625612834976674545680) (lf 1144008871808516140) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1646789) (lf 1130507969470382092) (lf 1646789) (lf 1646789)) (node (lf 2056439) (lf 828755800930730020) (lf 2056439) (lf 2056439)) (lf 704523)) (node (node (lf 26941055131661) (lf 737366) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 16845094944) (lf 121510330671253) (lf 121510330671253)) (lf 69826975227999) (lf 864791188308672536)))) (node (node (node (node (lf 9518817198302440800260) (lf 109958276907032) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 8707709976289488486540) (lf 139653278580836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287332425) (lf 1130507971215212582) (lf 53332287332425) (lf 53332287332425)) (lf 3514795)) (node (node (lf 1433759) (lf 1008892084881145884) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 8265042170506912530496) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709823844560) (lf 6272586616372495335436) (lf 123709823844560) (lf 123709823844560)) (lf 3375425)) (node (node (lf 5972959257) (lf 139646433312808) (lf 5972959257) (lf 5972959257)) (node (lf 106115624304824) (lf 1026943867054456918) (lf 106115624304824) (lf 106115624304824)) (node (lf 893035) (lf 855785094336987158) (lf 893035) (lf 893035)) (lf 3473785)) (node (node (lf 1351717) (lf 12214517814) (lf 1351717) (lf 1351717)) (node (lf 5033730061) (lf 972858891627593748) (lf 5033730061) (lf 5033730061)) (node (lf 8121147479) (lf 972878685722574886) (lf 8121147479) (lf 8121147479)) (lf 109957203165195))) (node (node (node (lf 565253) (lf 139646433181720) (lf 565253) (lf 565253)) (node (lf 1369121227708629008) (lf 8265042165009354391606) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 136354476007636) (lf 1130507971886301232) (lf 136354476007636) (lf 136354476007636)) (lf 3260687)) (node (node (lf 14027202705) (lf 12214255656) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150620029098) (lf 1144019866924826688) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13134604257418382426148) (lf 7969786150348663422988) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391829)) (node (node (lf 1286173) (lf 8412535047308448284716) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1144050653250650202) (lf 15235375299) (lf 15235375299)) (node (lf 16040911055) (lf 6493992588950267789338) (lf 16040911055) (lf 16040911055)) (lf 3506559)) (node (node (lf 1324114369164148775) (lf 139650460008506) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 16040714443) (lf 1130522263792844822) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 909834889216999492) (lf 206716307161204) (lf 206716307161204)) (lf 139646433312779))) (node (node (node (lf 1188972293469110276) (lf 102265050841116) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 12550824099) (lf 8486511180285328752694) (lf 12550824099) (lf 12550824099)) (node (lf 6510321755) (lf 1130514569895690302) (lf 6510321755) (lf 6510321755)) (lf 3293473)) (node (node (lf 14161240211) (lf 100061598367784) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 1026930672914874440) (lf 69823216705591) (lf 69823216705591)) (node (lf 1612353545167495206) (lf 7969687075554907602964) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3375457)) (node (node (lf 990878240020267148) (lf 900814490588217388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126457663258818) (lf 16845283422) (lf 126457663258818) (lf 126457663258818)) (node (lf 958563) (lf 104465953177632) (lf 958563) (lf 958563)) (lf 123151745089547)) (node (node (lf 10994736873683535806474) (lf 126457259802696) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14295916739) (lf 137999849668640) (lf 14295916739) (lf 14295916739)) (lf 1711434936395595868) (lf 12885426200))) (node (node (node (lf 95118293082253) (lf 8265006121918684200988) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015777091735) (lf 1008908577555562554) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 5682263784414951669772) (lf 69825498701915) (lf 69825498701915)) (lf 3178801)) (node (node (lf 1252047977019793426) (lf 116554004594728) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 140200551833759) (lf 1008922871206690900) (lf 140200551833759) (lf 140200551833759)) (node (lf 16711999689) (lf 7969903248337021779988) (lf 16711999689) (lf 16711999689)) (lf 3391851)) (node (node (lf 1335331) (lf 94565114265644) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 1130534357749841932) (lf 14564270277) (lf 14564270277)) (node (lf 2056419) (lf 855785095276511268) (lf 2056419) (lf 2056419)) (lf 15301640203)) (node (node (lf 59926672416805) (lf 868438) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002017000365523092) (lf 1130496975964553252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902529086) (lf 864793387331960856)))) (node (node (node (node (lf 1597573) (lf 1008922871206674456) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 16643981418) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 137999850127398) (lf 48933972287513) (lf 48933972287513)) (lf 3227913)) (node (node (lf 1187857) (lf 1144000075715526684) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 9150485886046581620800) (lf 16644571321) (lf 16644571321)) (node (lf 123709823844560) (lf 7969687071156861091852) (lf 123709823844560) (lf 123709823844560)) (lf 3522881)) (node (node (lf 50031738707987) (lf 109962706092076) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1144040757645852758) (lf 1597507) (lf 1597507)) (node (lf 892973) (lf 972878684648833046) (lf 892973) (lf 892973)) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 126456051843126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12249124504285399777292) (lf 137998775877654) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8523800631) (lf 7969786166841337839658) (lf 8523800631) (lf 8523800631)) (lf 1026937269984591883))) (node (node (node (lf 10000375941) (lf 1144040757645852696) (lf 10000375941) (lf 10000375941)) (node (lf 11879702701) (lf 9371846809433940754486) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189259) (lf 1130517867491098672) (lf 52233044189259) (lf 52233044189259)) (lf 3227927)) (node (node (lf 1812111379) (lf 14227767336) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 954873077937373256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13134604257418382180388) (lf 936849886958714892) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3359063)) (node (node (lf 15944730714125) (lf 8264979109117012951084) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 9372063005305799114848) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144045712428351662) (lf 828753601236353050) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 94560952975371)) (node (node (lf 126455515504802) (lf 12885639232) (lf 126455515504802) (lf 126455515504802)) (node (lf 12396644407632502259728) (lf 1130493676758532122) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130745) (lf 936859785516154954) (lf 16712130745) (lf 16712130745)) (lf 85767678558232))) (node (node (node (lf 1138699) (lf 10469687324) (lf 1138699) (lf 1138699)) (node (lf 34638307680295) (lf 7379562422871689527354) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 1103500669115629636) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 117108525670547) (lf 1144016568389681192) (lf 117108525670547) (lf 117108525670547)) (node (lf 1432213954964701238) (lf 8412724213885960978504) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 16040911015) (lf 972858889278324756) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 10671579287) (lf 954857685043019820) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 1130485979237498892) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 12348801056) (lf 974931) (lf 974931)) (lf 11543863340)) (node (node (lf 102815948431523) (lf 14227783764) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974726248130400632900) (lf 12349038624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007277) (lf 737304))) (node (node (node (lf 774698310208405636) (lf 900805693421453340) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015642841255) (lf 1116994970223067194) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364418639) (lf 6272559594774731063308) (lf 69825364418639) (lf 69825364418639)) (lf 3309873)) (node (node (lf 100066162565266) (lf 1117009263874179112) (lf 100066162565266) (lf 100066162565266)) (node (lf 9371810785588751483038) (lf 116555346821204) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136354878750920) (lf 747680004065984534) (lf 136354878750920) (lf 136354878750920)) (lf 3309935)) (node (node (lf 3422904355) (lf 1026915280154820652) (lf 3422904355) (lf 3422904355)) (node (lf 7181262915) (lf 137998641659924) (lf 7181262915) (lf 7181262915)) (node (lf 1859763) (lf 7969849213937586257956) (lf 1859763) (lf 1859763)) (lf 1138794)) (node (node (lf 97318390292645) (lf 15301640282) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 101166076616740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204511772862) (lf 900825483422728216))))) (node (node (node (node (node (lf 286725) (lf 1116998268757737496) (lf 286725) (lf 286725)) (node (lf 130303739125901) (lf 125359358771296) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106603545) (lf 137999715909668) (lf 48934106603545) (lf 48934106603545)) (lf 3219847)) (node (node (lf 1187979) (lf 9371846795140289593372) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 1026922976736215098) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690051105) (lf 7453151215494289850380) (lf 53332690051105) (lf 53332690051105)) (lf 3391803)) (node (node (lf 18143619768341) (lf 139646433148968) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028272) (lf 9150621005030519259220) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 828752501456273430) (lf 61030076604459) (lf 61030076604459)) (lf 3506547)) (node (node (lf 15235063971) (lf 1116987273641803820) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 1130500273425743892) (lf 113263322349706) (lf 113263322349706)) (node (lf 958549) (lf 7969759143044550311974) (lf 958549) (lf 958549)) (lf 864793387331960843))) (node (node (node (lf 1597587) (lf 123151745466392) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 9150422830154240180278) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 1130511270018580522) (lf 66526426767385) (lf 66526426767385)) (lf 3195149)) (node (node (lf 401425) (lf 1116978477548781596) (lf 401425) (lf 401425)) (node (lf 11585104751532957909018) (lf 105559156768832) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789635) (lf 7969732107153134878732) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 102815008792731) (lf 125355869110316) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 1117015860944044122) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 7969930271034297679894) (lf 69826438324327) (lf 69826438324327)) (lf 3473789)) (node (node (lf 125355399856260) (lf 109963645616186) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 1130500273559961622) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 855785096081817648) (lf 16712130791) (lf 16712130791)) (lf 125351037190155))) (node (node (node (lf 13221798021) (lf 1008892084880736284) (lf 13221798021) (lf 13221798021)) (node (lf 12953460881) (lf 9371900852629469298742) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 138002266783818) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 10403094675) (lf 15435874344) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 9371900862525073948744) (lf 12953559197) (lf 12953559197)) (node (lf 9003074083391570215076) (lf 8781559983183671934988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391835)) (node (node (lf 103914386186389) (lf 8265006130714777223212) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276696404162) (lf 137998776573974) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1958065) (lf 882806692369694746) (lf 1958065) (lf 1958065)) (lf 954848892238331932)) (node (node (lf 2751782949) (lf 136352327729216) (lf 2751782949) (lf 2751782949)) (node (lf 15101206673) (lf 1130507970409906202) (lf 15101206673) (lf 15101206673)) (node (lf 1007723) (lf 1071975470918910040) (lf 1007723) (lf 1007723)) (lf 105557411561496))) (node (node (node (lf 1155211) (lf 10469851164) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 900822187169611834) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761885) (lf 1103500669920936016) (lf 761885) (lf 761885)) (lf 3457321)) (node (node (lf 116558232961156) (lf 1026926274868150312) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117047) (lf 1026930673317609544) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577847527) (lf 7969759133148945661972) (lf 16577847527) (lf 16577847527)) (lf 3506533)) (node (node (lf 53328528777241) (lf 1026915279752052780) (lf 53328528777241) (lf 53328528777241)) (node (lf 1477229061658452036) (lf 1130496974353940492) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2023669) (lf 118753564753952) (lf 2023669) (lf 2023669)) (lf 12482723851)) (node (node (lf 837765199679471754) (lf 14227947604) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510330785941) (lf 138002668584992) (lf 121510330785941) (lf 121510330785941)) (lf 1810621) (lf 16643981336)))) (node (node (node (node (lf 286739) (lf 109957203165208) (lf 286739) (lf 286739)) (node (lf 6936768500368374268044) (lf 139653010145376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 1130500274633703462) (lf 66526426882121) (lf 66526426882121)) (lf 3293443)) (node (node (lf 1302667) (lf 9150539909450900865052) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 7822320312737077985344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 8781316788803793485836) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277119)) (node (node (lf 5972893719) (lf 1026943867054456872) (lf 5972893719) (lf 5972893719)) (node (lf 106115691389105) (lf 125351037190230) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288167125515646877738) (lf 7453232285785140805654) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249)) (node (node (lf 12013887651) (lf 105565330604086) (lf 12013887651) (lf 12013887651)) (node (lf 5436432397) (lf 1130514567077117972) (lf 5436432397) (lf 5436432397)) (node (lf 2023543) (lf 882806693175001126) (lf 2023543) (lf 2023543)) (lf 1008911876090232843))) (node (node (node (lf 106501) (lf 139646433148952) (lf 106501) (lf 106501)) (node (lf 1450033) (lf 7822320307239519846454) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 138000118562858) (lf 136904298930377) (lf 136904298930377)) (lf 3162383)) (node (node (lf 5436219409) (lf 94564040146984) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 1144019866924793920) (lf 105015911276715) (lf 105015911276715)) (node (lf 1035953273856082082) (lf 7453250294686092181516) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178833)) (node (node (lf 837756402579759242) (lf 139649520484396) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1728707) (lf 1144040757645852762) (lf 1728707) (lf 1728707)) (node (lf 1648378493627318350) (lf 101165404782618) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3383707)) (node (node (lf 56628540153895) (lf 125356808634426) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712335) (lf 1130514567211335702) (lf 1712335) (lf 1712335)) (node (lf 16577781943) (lf 882809992917844030) (lf 16577781943) (lf 16577781943)) (lf 1026943867054456843))) (node (node (node (lf 2751668241) (lf 774704903854850076) (lf 2751668241) (lf 2751668241)) (node (lf 12550856883) (lf 1026920777310224438) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 16845832286) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211553)) (node (node (lf 12013723795) (lf 837769590141796392) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 1117002666804428872) (lf 35738356244535) (lf 35738356244535)) (node (lf 1612353545167495266) (lf 7674521155976508391444) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3211615)) (node (node (lf 103914386137229) (lf 7822320301741961707564) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893181635) (lf 138001460928574) (lf 13893181635) (lf 13893181635)) (node (lf 15906513073) (lf 101166210138144) (lf 15906513073) (lf 15906513073)) (lf 327691)) (node (node (lf 1400875) (lf 13422510152) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1130534358689366042) (lf 6107603027) (lf 6107603027)) (lf 2056379) (lf 1116987273641295896))) (node (node (node (lf 1155085) (lf 9150404801462079504412) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 9150539925943575281722) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160135106716) (lf 1130534362850115672) (lf 123160135106716) (lf 123160135106716)) (lf 3309867)) (node (node (lf 30238247673875) (lf 1008916274136809512) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200551866543) (lf 1144024264971468872) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504023753) (lf 882806691967041556) (lf 15504023753) (lf 15504023753)) (lf 3424615)) (node (node (lf 10625756950164750401552) (lf 1008900880974168108) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564335817) (lf 1130514566540247052) (lf 14564335817) (lf 14564335817)) (node (lf 2023651) (lf 7969759141945038684196) (lf 2023651) (lf 2023651)) (lf 1138774)) (node (node (lf 59926672416811) (lf 15033172054) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002018649834406084) (lf 138004682096672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69826975227967) (lf 900819985864507416)))) (node (node (node (node (lf 1138821) (lf 1117002666804314136) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 15435907174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769429) (lf 1130514568285077542) (lf 66526963769429) (lf 66526963769429)) (lf 3547567)) (node (node (lf 1695903) (lf 1035913683048022044) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 8412616123096857378880) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101296856) (lf 6493947545257412608012) (lf 15101296856) (lf 15101296856)) (lf 3408193)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 106115624304816) (lf 1117015860944044118) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315742765) (lf 882806692101259286) (lf 7315742765) (lf 7315742765)) (lf 3506553)) (node (node (lf 55528357437477) (lf 12214550582) (lf 55528357437477) (lf 55528357437477)) (node (lf 7315529797) (lf 137998642167828) (lf 7315529797) (lf 7315529797)) (node (lf 8121147447) (lf 101166210596902) (lf 8121147447) (lf 8121147447)) (lf 116554004594699))) (node (node (node (lf 2483134469) (lf 123152416636952) (lf 2483134469) (lf 2483134469)) (node (lf 1369129474381414416) (lf 8412616117599299239990) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 136354006204616) (lf 1103489672657010736) (lf 136354006204616) (lf 136354006204616)) (lf 3293455)) (node (node (lf 114361021636748) (lf 12482723880) (lf 114361021636748) (lf 114361021636748)) (node (lf 9224227824150620029082) (lf 1008911876761583680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134568224772871192612) (lf 855785093665898508) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424597)) (node (node (lf 18143888236565) (lf 9371765739143089799212) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 9371972933313251541088) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 828752501724708890) (lf 16040911023) (lf 16040911023)) (lf 3539327)) (node (node (lf 1324114369164140578) (lf 109964048269376) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1958095) (lf 137998776385558) (lf 1958095) (lf 1958095)) (node (lf 1693419988264583256) (lf 936856486981271620) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 85764591550488))) (node (node (node (lf 1188989885655154692) (lf 105563585773596) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 12550824083) (lf 9371954895824997842998) (lf 12550824083) (lf 12550824083)) (node (lf 6241869909) (lf 1130517868430622782) (lf 6241869909) (lf 6241869909)) (lf 3178789)) (node (node (lf 1220629) (lf 1144014369366392872) (lf 1220629) (lf 1220629)) (node (lf 1432179870104240182) (lf 109958277054536) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1892579) (lf 792714901499150356) (lf 1892579) (lf 1892579)) (lf 3408225)) (node (node (lf 990895282651873428) (lf 9150485875051465343020) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15436677314) (lf 138004682154094) (lf 15436677314) (lf 15436677314)) (node (lf 958547) (lf 107764488110112) (lf 958547) (lf 958547)) (lf 126453166161960)) (node (node (lf 10994736881380184383498) (lf 13422641224) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14295916691) (lf 138000118136864) (lf 14295916691) (lf 14295916691)) (lf 2056429) (lf 13422362648))) (node (node (node (lf 95118293049477) (lf 864776897476165660) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505339063) (lf 1026922976333479994) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701911) (lf 666609712812425228) (lf 69825498701911) (lf 69825498701911)) (lf 3211569)) (node (node (lf 1252047979033067543) (lf 1008922871206674472) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 7084410014100092207262) (lf 116555346788436) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2040037) (lf 8781623037976501747732) (lf 2040037) (lf 2040037)) (lf 3441003)) (node (node (lf 2617548835) (lf 1116987273641672748) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1103464382010146836) (lf 14564335817) (lf 14564335817)) (node (lf 2056403) (lf 882806693040783396) (lf 2056403) (lf 2056403)) (lf 15301959780)) (node (node (lf 11068532859376786292772) (lf 16643981398) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834291348) (lf 1103478676735262756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14093884496544902398014) (lf 102260621656088)))) (node (node (node (node (lf 1204363) (lf 116555346771992) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 17046683754) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 1130534359494672422) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 139277) (lf 1008892085552283676) (lf 139277) (lf 139277)) (node (lf 1531963) (lf 9371846814931498893376) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 101164465258508) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 10404224881745549475850) (lf 116559775957036) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033730115) (lf 136347495776342) (lf 5033730115) (lf 5033730115)) (node (lf 1941733) (lf 101165136855062) (lf 1941733) (lf 1941733)) (lf 3375485)) (node (node (lf 125905692565667) (lf 12214681654) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 1103472078725873686) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 855785095679164458) (lf 7986798679) (lf 7986798679)) (lf 116555346771979))) (node (node (node (lf 11074117765) (lf 139646433312792) (lf 11074117765) (lf 11074117765)) (node (lf 12953460911) (lf 8265096208204882935862) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189211) (lf 1103500667773452336) (lf 52233044189211) (lf 52233044189211)) (lf 3277079)) (node (node (lf 1812127763) (lf 704552) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 8265096218100487585864) (lf 12953559227) (lf 12953559227)) (node (lf 15369789637) (lf 972878683977744396) (lf 15369789637) (lf 15369789637)) (lf 3408215)) (node (node (lf 18143888187405) (lf 8486340038001930223660) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778691653) (lf 1117018059967381604) (lf 6778691653) (lf 6778691653)) (node (lf 1958125) (lf 6494019610548032061466) (lf 1958125) (lf 1958125)) (lf 109960491499544)) (node (node (lf 126456052375714) (lf 123158187999296) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027448521) (lf 1130494776270176282) (lf 14027448521) (lf 14027448521)) (node (lf 16711884985) (lf 972888582535184458) (lf 16711884985) (lf 16711884985)) (lf 85769020735512))) (node (node (node (lf 106507) (lf 10469720092) (lf 106507) (lf 106507)) (node (lf 34638307680279) (lf 7822320309438543102010) (lf 34638307680279) (lf 34638307680279)) (node (lf 794717) (lf 1130534361507938372) (lf 794717) (lf 794717)) (lf 3211559)) (node (node (lf 117108525670533) (lf 900825483422728232) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691405495) (lf 8486511190180933402696) (lf 106115691405495) (lf 106115691405495)) (node (lf 2023655) (lf 828752501322055700) (lf 2023655) (lf 2023655)) (lf 3375461)) (node (node (lf 12819095707) (lf 954857686116761644) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 1130488178260787212) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007715) (lf 130854232637472) (lf 1007715) (lf 1007715)) (lf 94564040146955)) (node (node (lf 6862972516324592599178) (lf 14227816532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102762974726248130400632852) (lf 16845832224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007261) (lf 15033171992))) (node (node (node (lf 774704907479523466) (lf 8265042150715703230492) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 100617327796375) (lf 1144016568389943354) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393756520526) (lf 6493920523659648335884) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3359031)) (node (node (lf 10604437650) (lf 1144030862041055272) (lf 10604437650) (lf 10604437650)) (node (lf 9371810785588483047582) (lf 1117009263874228308) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61030211084331) (lf 792716001010778134) (lf 61030211084331) (lf 61030211084331)) (lf 3482023)) (node (node (lf 6644129827) (lf 9150611975841031946284) (lf 6644129827) (lf 6644129827)) (node (lf 7181393995) (lf 1103472078591655956) (lf 7181393995) (lf 7181393995)) (node (lf 1728691) (lf 7969903257133114802212) (lf 1728691) (lf 1728691)) (lf 16643981323)) (node (node (lf 97318390292621) (lf 15435874394) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 138001058660388) (lf 1777753) (lf 1777753)) (lf 140204511707326) (lf 954868679756480536))))) (node (node (node (node (node (lf 548869) (lf 1144019866924613656) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 126458870415456) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 1130534359360454692) (lf 53332287348809) (lf 53332287348809)) (lf 3227907)) (node (node (lf 1302673) (lf 954848888949997596) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 9371972912422530613306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 7674512144379207122956) (lf 53332690018385) (lf 53332690018385)) (lf 3506491)) (node (node (lf 1677910037) (lf 7114276904) (lf 1677910037) (lf 1677910037)) (node (lf 175926223028256) (lf 1117009263874359380) (lf 175926223028256) (lf 175926223028256)) (node (lf 58830516477995) (lf 7453223278585886048278) (lf 58830516477995) (lf 58830516477995)) (lf 3539315)) (node (node (lf 11476983971) (lf 1144008871808679980) (lf 11476983971) (lf 11476983971)) (node (lf 5436432453) (lf 134702523645972) (lf 5436432453) (lf 5436432453)) (node (lf 2040053) (lf 828759099599880230) (lf 2040053) (lf 2040053)) (lf 102263910252602))) (node (node (node (lf 1597603) (lf 125351037157400) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 9371783759039157452854) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493385) (lf 1130514568553513002) (lf 123709622493385) (lf 123709622493385)) (lf 3244301)) (node (node (lf 663569) (lf 1144000075715657756) (lf 663569) (lf 663569)) (node (lf 11585104751532957843482) (lf 1008911876090413120) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789603) (lf 8781388846397831544844) (lf 15369789603) (lf 15369789603)) (lf 3375437)) (node (node (lf 102814874558611) (lf 126455380754476) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 1144037459110920282) (lf 14161584323) (lf 14161584323)) (node (lf 61030076833871) (lf 972859989193064470) (lf 61030076833871) (lf 61030076833871)) (lf 3506557)) (node (node (lf 125355869642884) (lf 12482953274) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 134702523662358) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 972878686393663536) (lf 16712130743) (lf 16712130743)) (lf 9329000538))) (node (node (node (lf 882795696851353733) (lf 1116978477548240924) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 864788446912544912) (lf 1008906378532274230) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 138002669437008) (lf 50033349713947) (lf 50033349713947)) (lf 3293467)) (node (node (lf 12013707411) (lf 868392) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 1008916274136924232) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 675621310113693716) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 121506572230805) (lf 8486367059599694495788) (lf 121506572230805) (lf 121506572230805)) (node (lf 954873085387358340) (lf 137999045009434) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040730801) (lf 936849887898239002) (lf 16040730801) (lf 16040730801)) (lf 85771235835932)) (node (node (lf 3288670247) (lf 139650862661696) (lf 3288670247) (lf 3288670247)) (node (lf 1008921229322158224) (lf 1130514567479771162) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007707) (lf 972881979425620030) (lf 1007707) (lf 1007707)) (lf 123151745089560))) (node (node (node (lf 1269899) (lf 136349911810076) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 9150485882748046737466) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 138002668699728) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 954848892909928580) (lf 954873077803057192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117039) (lf 9371972920119112007752) (lf 140200686117039) (lf 140200686117039)) (node (lf 16040911015) (lf 828759098391920660) (lf 16040911015) (lf 16040911015)) (lf 3539301)) (node (node (lf 53330676293661) (lf 1035922479141011500) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399365) (lf 1130500272888872972) (lf 14027399365) (lf 14027399365)) (node (lf 2007267) (lf 828753601907441700) (lf 2007267) (lf 2007267)) (lf 12885426187)) (node (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 134704670638112) (lf 117112149942421) (lf 117112149942421)) (lf 1126034063100707004) (lf 17046683672)))) (node (node (node (node (lf 548883) (lf 1008916274136809496) (lf 548883) (lf 548883)) (node (lf 8707709976289488486564) (lf 15301689444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106505241) (lf 134702523793446) (lf 48934106505241) (lf 48934106505241)) (lf 3318163)) (node (node (lf 1433739) (lf 1116978477548617756) (lf 1433739) (lf 1433739)) (node (lf 136902151184567) (lf 900825484362317888) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600517664) (lf 7453160222693544607756) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309887)) (node (node (lf 2214797333) (lf 1144037459110920232) (lf 2214797333) (lf 2214797333)) (node (lf 106115557171377) (lf 7114276950) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 7969741119849947774998) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 15235113123) (lf 109963377180726) (lf 15235113123) (lf 15235113123)) (node (lf 6241738821) (lf 1130517865612050452) (lf 6241738821) (lf 6241738821)) (node (lf 8523817079) (lf 909828290939273254) (lf 8523817079) (lf 8523817079)) (lf 1144019866924613643))) (node (node (node (lf 172037) (lf 123151745499160) (lf 172037) (lf 172037)) (node (lf 35737416605737) (lf 900819986804178998) (lf 35737416605737) (lf 35737416605737)) (node (lf 1117015867454554312) (lf 1130534359763107882) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211535)) (node (node (lf 11879456909) (lf 1026915279751708712) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276699) (lf 1008911876090445888) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 7969759128750899150860) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 837755303000948874) (lf 7379517379178834346028) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1859779) (lf 136347495776346) (lf 1859779) (lf 1859779)) (node (lf 1648386740300070990) (lf 972862187813208090) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3408255)) (node (node (lf 1324087979945549858) (lf 12483117114) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 16040730831) (lf 1130517865746268182) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 909831590682116158) (lf 2039929) (lf 2039929)) (lf 123152416636939))) (node (node (node (lf 4899282961) (lf 9150359765465805717532) (lf 4899282961) (lf 4899282961)) (node (lf 12282388643) (lf 1144014369366687798) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 138004682702958) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244321)) (node (node (lf 14161207443) (lf 864791188308672552) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 1144024264971305032) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012121219110) (lf 7969669061156398088212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277151)) (node (node (lf 121506572181645) (lf 900814489246040108) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843529) (lf 138001863581764) (lf 15503843529) (lf 15503843529)) (node (lf 1712305) (lf 101166478606368) (lf 1712305) (lf 1712305)) (lf 100059182333963)) (node (node (lf 58827831877675) (lf 123158724870216) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 134701180551200) (lf 6107619411) (lf 6107619411)) (lf 1007725) (lf 12214255640))) (node (node (node (lf 3020136461) (lf 7379535384781250838556) (lf 3020136461) (lf 3020136461)) (node (lf 101717107957911) (lf 102260621885498) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 138004682096734) (lf 53332690034775) (lf 53332690034775)) (lf 3391789)) (node (node (lf 47832447000599) (lf 1026930672914726952) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551866527) (lf 9372062992111659581512) (lf 140200551866527) (lf 140200551866527)) (node (lf 2040039) (lf 972878684514615316) (lf 2040039) (lf 2040039)) (lf 3457383)) (node (node (lf 10625756967207516209168) (lf 1026915279752085548) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1712329) (lf 1130517865075179532) (lf 1712329) (lf 1712329)) (node (lf 2023635) (lf 828759099465662500) (lf 2023635) (lf 2023635)) (lf 737291)) (node (node (lf 24741897609229) (lf 15301640278) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 1103473179177041956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69826438225983) (lf 954863182198259736)))) (node (node (node (node (lf 1204357) (lf 1144024264971190296) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 136354877866086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287332377) (lf 1130517866820010022) (lf 53332287332377) (lf 53332287332377)) (lf 3383707)) (node (node (lf 1695919) (lf 85769021243420) (lf 1695919) (lf 1695919)) (node (lf 16644513974) (lf 8486403099391829803072) (lf 16644513974) (lf 16644513974)) (node (lf 15101296848) (lf 828747003226963980) (lf 15101296848) (lf 15101296848)) (lf 3440961)) (node (node (lf 50029725442067) (lf 102266124582956) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624272048) (lf 1144037459110920278) (lf 106115624272048) (lf 106115624272048)) (node (lf 893029) (lf 909828289865531414) (lf 893029) (lf 893029)) (lf 3539321)) (node (node (lf 10773096719422698307588) (lf 123157516910646) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436383245) (lf 1130534358286712852) (lf 5436383245) (lf 5436383245)) (node (lf 8523800679) (lf 1071957877524906022) (lf 8523800679) (lf 8523800679)) (lf 116554273030155))) (node (node (node (lf 4630618117) (lf 1117015860944044056) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474381381648) (lf 900819988146356278) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 136354476007624) (lf 1130514568956166192) (lf 136354476007624) (lf 136354476007624)) (lf 3227925)) (node (node (lf 1204243) (lf 12885426216) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 9150593972437638709312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13134604253569890156580) (lf 882806691430170636) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473749)) (node (node (lf 18143888236557) (lf 7084387488397454164012) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704851525) (lf 1117015860944126048) (lf 5704851525) (lf 5704851525)) (node (lf 17114718415) (lf 7969732114849716273178) (lf 17114718415) (lf 17114718415)) (lf 85771235328024)) (node (node (lf 127005875298467) (lf 116561118134336) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 1130534358420930582) (lf 1712209) (lf 1712209)) (node (lf 206716307144792) (lf 972885284000301124) (lf 206716307144792) (lf 206716307144792)) (lf 10469212184))) (node (node (node (lf 1188989886728896516) (lf 109961632350236) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 837769598262853778) (lf 8486529194683838267446) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 761947) (lf 138001460740158) (lf 761947) (lf 761947)) (lf 3195173)) (node (node (lf 46731190542357) (lf 864793387331960872) (lf 46731190542357) (lf 46731190542357)) (node (lf 1432213955031851066) (lf 1117002666804461640) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15504007335) (lf 101165002129428) (lf 15504007335) (lf 15504007335)) (lf 3440993)) (node (node (lf 990895282651873420) (lf 9371846803936382615596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15436726472) (lf 1103463281961631756) (lf 15436726472) (lf 15436726472)) (node (lf 1007735) (lf 114361557975072) (lf 1007735) (lf 1007735)) (lf 9329000488)) (node (node (lf 10994736881380117200906) (lf 136352864600136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 116562394103954) (lf 138000520839200) (lf 116562394103954) (lf 116562394103954)) (lf 2056413) (lf 14227767320))) (node (node (node (lf 6346382602072256233604) (lf 9150449837458353291292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107859607) (lf 1035930175722438714) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 6051198665889813790732) (lf 52232909938767) (lf 52232909938767)) (lf 3244337)) (node (node (lf 1252047979033059346) (lf 1026937269984591912) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9371810785588751548590) (lf 1117009263874195540) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1876169) (lf 6272586621870053474326) (lf 1876169) (lf 1876169)) (lf 3457387)) (node (node (lf 2885984291) (lf 1008900881645305900) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1130485979774369812) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 936849888569327652) (lf 2056371) (lf 2056371)) (lf 15435874315)) (node (node (lf 11068532857727317475340) (lf 17046683734) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775720983) (lf 1130500274499485732) (lf 52232775720983) (lf 52232775720983)) (lf 140204511772910) (lf 102261695397912)))) (node (node (node (node (lf 1335435) (lf 1117009263874179096) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 1130500274902138922) (lf 66526963769417) (lf 66526963769417)) (lf 3293449)) (node (node (lf 2214731789) (lf 9150593952646429409308) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 954868679890862144) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 909804095509102604) (lf 7181475939) (lf 7181475939)) (lf 3408201)) (node (node (lf 10404368996933625331722) (lf 11543429164) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5570650179) (lf 1144050653250650198) (lf 5570650179) (lf 5570650179)) (node (lf 1941677) (lf 1071957876451164182) (lf 1941677) (lf 1941677)) (lf 3391869)) (node (node (lf 94569074278532) (lf 136351656640566) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1130493676490096662) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 972878685991010346) (lf 7986798647) (lf 7986798647)) (lf 1144030862041055243))) (node (node (node (lf 13221601413) (lf 10469310492) (lf 13221601413) (lf 13221601413)) (node (lf 106114751766673) (lf 8412670160794827784246) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398212635) (lf 138000521216048) (lf 51133398212635) (lf 51133398212635)) (lf 3293463)) (node (node (lf 3422773267) (lf 737320) (lf 3422773267) (lf 3422773267)) (node (lf 12685107373) (lf 8412670170690432434248) (lf 12685107373) (lf 12685107373)) (node (lf 15369789605) (lf 7453340366678639755276) (lf 15369789605) (lf 15369789605)) (lf 3424599)) (node (node (lf 10478164982626875817996) (lf 837764095804915756) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125908377182403) (lf 9372063008604333998182) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040960209) (lf 828755800259641370) (lf 16040960209) (lf 16040960209)) (lf 116553869885451)) (node (node (lf 126456052433063) (lf 125357211287616) (lf 126456052433063) (lf 126456052433063)) (node (lf 15101206735) (lf 1130496975293464602) (lf 15101206735) (lf 15101206735)) (node (lf 1121531563521802424) (lf 972891881070067792) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1116978477548142616))) (node (node (node (lf 221195) (lf 123155772080156) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 900822185827434554) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 1130517869235929162) (lf 6510321693) (lf 6510321693)) (lf 3227943)) (node (node (lf 85771907383428) (lf 105558888153128) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117051) (lf 1008916274808094792) (lf 140200686117051) (lf 140200686117051)) (node (lf 16577781927) (lf 7969732111551181389844) (lf 16577781927) (lf 16577781927)) (lf 3391845)) (node (node (lf 12819095703) (lf 9150539918246993887276) (lf 12819095703) (lf 12819095703)) (node (lf 5436416069) (lf 137998104789004) (lf 5436416069) (lf 5436416069)) (node (lf 1007699) (lf 972885277557686304) (lf 1007699) (lf 1007699)) (lf 94567328858156)) (node (node (lf 783720904639398026) (lf 123159530176596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237843) (lf 138001460477984) (lf 121510599237843) (lf 121510599237843)) (lf 2007229) (lf 15301640216))) (node (node (node (lf 774704907278172292) (lf 8412616103305648078876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015642742935) (lf 8486511182484352008250) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357932669026382) (lf 828743704692031500) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3408183)) (node (node (lf 12215050386) (lf 125351037157416) (lf 12215050386) (lf 12215050386)) (node (lf 9371806279240076607646) (lf 1144030862041104468) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 59930564976683) (lf 101165136347158) (lf 59930564976683) (lf 59930564976683)) (lf 3359091)) (node (node (lf 11208532131) (lf 9371972904725949218860) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1130493676355878932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 972867685774458916) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 16644137080)) (node (node (lf 130304007577771) (lf 868442) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287348821) (lf 1130507971080994852) (lf 53332287348821) (lf 53332287348821)) (lf 3162371) (lf 105558888153112))))))
set_option maxRecDepth 524288 in
private def p28578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a9e1138ea584e206e2751c227037209c46104ea18df2191274fc061074e14144b981d30cce1814317808301522ee42228bea9d3b07246184e7f8bb21754113806509da083c00c80650baa1544058807a9cdf018461b8c0117c631840f480a907523972276c5cd1d3d0be62ec85d50b9a13b473f806505f239bc1138e9d041e3a7e0c381e49d3b39bc74a8c4e9d370d9c1a44e99860205aa74ac5cd0b960c3413882f69cdf0be46038c1d038a307474a8c411d2e13b473f81fd185e01842e685cb18de394404186310c12197c73082591cdd3a5e0518bec9cdf39bc17b4e9585f2301c60e81751cfe019427681e70bb217542e6822d041e088c0f280231cee2f3402f8e8f1d2602a45f64e938b9a172c0418e5d0c620c0430482f70cbe09640d742f99cfe13b40f385cd0b96080c1038c2f188201846378bed1ca202a404186310c12197c17c8c1d038e39747308e918602096417b48ab80ca01e232dc8ab0cb53a3e7288c6e85f3089c0bf82f903713a361188e05035d3a2e38c865a9cff2dcc5f6809f00ba3a2c0af815d18de2edc5e681371cfd3a2e2768e87043a17342e58e6f05f53a2638d86409d0f17642ea85cd0426085c03482231d0b06040f24e838e3618ba276c4ed189d3a06325816c9cf302f473c4e758b9a172c17d809906020e740b580831cb2192a739c5cd025b019c0964e559caa04dc0328b7289db17342e58e7509da310418682fb0c17021c12344ed9cda30bc27681e9180e07ac5b9803d00ca39d42e68bed0c1604cc03b808712d604b412c827304e22f345db8c1d017a05e4739460b81520184305815f02ba31bc5db8bcd1cff394473ec1091cf702f40418e798c5a18bc31886010c0a182432586410c7605b408f846f01e5182e2e685cb05fe0bec139827106022edc60e81090c1539de0ae8b549ceb13b47368c2f0b9a172c044808f0126089c10e8c1d188207a40f58c0716e600f403b81331cea0bdc1808bed0c16043c0848b97176e030c07d460b838e02a40b586510c1619e411b4e759cda30bc276821d188207a460381eb16e6089c60e8179012609641398bb7007a067c0118b55179a02f45f68e738212071c07881af1ce318f437c86609caf03c402988b18c7222ae38c861889db395c627830d188222c445584ed0b9a172c0d08c0703863074738827105fd395e45885cd0b9639c417d48b19162395a738c8ab09da089c10e8c1d1882070c0d08c069caf1d7c043815d18de395c7274e6f861a313a736c5cd034f01a40d34e698c1e198a458c08d012a05746378bcd115b111473448ab8b9622c445688ab18dd39ae39786f38e421bca734c38118c5399e13980fa9ccb198c041860f0c69397e2e68e5e834f088c0f041a1834200640d34e6380ce397a730c179035d397e06581309cbb08c472dc0830ce6396638c862c9caf2f345f68e550bb2175c222884d02ae055401d807a9cab04cc09a8137172e2dcc729c03b00ed39461d28e4f9c16318a455c479115525ae2e685cb0c2f021c04482fe8c2305fc0dc44ed8c2213b42de8c4e8c23185c2e589890c22261230bc4ed07fa172c2e082cb1c9a185c2c9896a93070c6417d46178596170427683fd1c9a172c4c385b10e16185c37484e9130612842664e4d8b1e17cc376cdd90b6113b627684f50dda2612725c32306a9260600d8027033d1bb627685cb1312184627489810b2e128472587310c221bb42664e4b8b9626242e082cb0be539262f98e478e56185c38ec71d0ba52d562e6895780ce04c2276c2cb16aa172c2e08ddb130e391c4ab84ed130612842c885b30e16185c37484cc9c8f172c636840d12d5376e2c78dda85f309c462742f785f2024c17b4683812a0bea30ac5310bf1184e30a8682831706240c5857e8b6b0f7435c85b50c261c52722c45f02ca123a721c5910b6139062c78e2e9c7f1c3c3088697060938f62ce83f89c77169c2c3828f0b7d1a6636c86130d320c1a71cc183005138de2cd85f49c6b05a41834e338d2619f6396867c9c63123435987210da938be2e185f49c5b03bc13347038e06158a35ac7110d691b0e361872d0c9138ae2e585a30bf11a1e36586db0d0d38a63588e278e5a1b0a712c6c30e5a1c2a340c6110d02099a35dc72d0d7512b62e682b5056e094c0ef4245895a15fa11ec245047a0262711c53d0bcd12b60118025095938862d0840b1c3f03bc1fd4e1d858a179a70dc22303b9386611081de9c2f123470ac70f0e221b5a709c58508020f2c1ed4e11802e00941a34e0f856a380c03481810446077a100c18104020772706c2df0569382e03583b106560e12704c0df00460692703c2331c0b196c38c86728573173415f82b89c07173415c4e018b9637fe16185e69bfb1be431e4dfb86a6137626a84dd0afd37e62c184bb1bef174c37087110e45060e0c181850afd37d61d883509be7161c2d185be9be3172c2e68a889bdf1c643564ded875a0d9c19183529bd7174c182871f0e421a526f4c4570b8e0df428984491bcf174c3618de58e5a1c726f1c22503c137862c085b30966377e38686df8e421b7a6eec5c708ae0df42274ddb8b6617cc6ecc70b1baf1cb43954dd58b02107c2db4dd38b0216542da4dd187a60f540144dcf8b92092c16682a28383061c11081c09b9b114c2e3846f079e11226e5c40707720d922d8c5810b61) (q (ReplayFast.packedGroup 6 0x4bc16c81330d1e1b4431a8653010611c40b74f5580ce2f7c5f582d90d1e3ab6368863501060e947564f4f8bb2057418a8f4f17be3d4e5f585ef1ea315145f64f4f8cf617640ae831502123c545da85ef0a8a2eda7a6c7f716aa1f8a342c7210d093d2e051816b01e23acc3274efd8df219aa5aacb55018a19ec77e8b771e8f043c5cd4f378fee19ec77f85770ad6172c2e68f37050e0a240ae822705f53cde3fb87e30cf63cbc7a48f2c8fef3bfc46385d91e6e2f045dc81c717862ef41388277178a0c545cc81090fed3cde79b8b99177204243f14f379e6e2de406188c70bb2175c7a38bbd038a2eec0208f3581be055c03280af1e693d262de829a9e8f3bfc13b8bc28fef172c2e687f69e8b0eb47a1c32306a118ae33686d10c553d065dd8f3f815e081c1234f3d86de0d5a4b5c065015e081c4b54f3b8e1e1a5a3fbc83d0fee0b3c4014f39830e08840f24f378fc6043c5dc4f35840e01ea799c21b03713cc62d98f258ba61c34390871e8ccb1bf43324eff9dfe3c942e5899d05a62872797c10d02262e6a796cbb302122fa2795c5bd052d3ca606180fe8b6b16041e6841d08aa16d2793c21b0c213bfe77f8f258b9a26ba78fc5d90bae024c0438f1f048d3c8e2e585cd061a0bda77fceff13393c862c785b29e3f081c0ac4f1d9cee303278dc4e1037d3c6639786c58e421b1277fcf190b823c6c71b8eff0e5d3c6e4ff847913e53bfe39086851dfd3c662e58a1c8e1f1c443874f178c6a020a78acbc50cf62eaa789c3c109353c4633d8bc28d831b0436d87328d671c843594f0f83ca308a786c5cb0b9a24fc4c382cf12913c2e73082d1046d17d62cc84750be93c2662983a718b13c1603385cd1e093c1e0ae82fe9e0b078c0f0802301262d5233dc15b0cf53c0603385cd1e013c0e03385cd005a00bc5b58b8b1e0303140a1812e9dff092c16982a49dfb04240838b7a8e571cb43958e409df72efc2828bc69df30ebc04c4ee1874a3b8277bc5cb0b9a057c13982fe9ca7021c0468e529deb3bd477b8b59026a2d7277bc13d026e2de277acb7b177204ec5af4e6782be399a772ce0b1c0d14ae3198661010614ac0da4e8383a6020c74186668c13382c6134601810618c4304865f0c5a18043398ee49d2701a411185cd03c207940f381731d253b962e685cb1dca3982779c7090cbd3bc65d18b831ddf041c0784eed82be09cc0804eeb8c9e3b9e384861a9da3071c7684e7785f213b42e685cb1cee057c13982ff011e025c1118c0901f619ec5de8bd30bb2175c01280c3070a2e040aa8c15026a141444b8edb888a306a73bc4ed1d76029473b4ebb8b9a016c02f8061177a30240ae8eba9cef39dc2768ba105f23b7c041862d0c621804304864b0c763b9c6048bd302123b6c2e685cb01e203cc12c82f7060205c460d846f08ea2cc47058ee98a0a3052773c5cd00d2088c0f281811dbb07245f84e7789da0be476f85cd1dba3024034822303c207940f3802317a639dc0548bbd00be396a76ec4ed17423b6c17c8edf0b9a172c0308bd30152020c31686010ce63b74772c25905ee0c0411b4ee3821205aa76ec0611dbe3b7407b4ee19c16305276fc3a9183503de0418eb701ed3b762e58c1b1c163054282890708f2244a76dc0b7017a39dc5de4ed9812a0bfa76bc06b07013b562228c2c9da7019403d4ed1805e014a767c71b0c49396e72d82329d9b09647304de58ac6174c6f286fe9d9718b40414e479c8e17d24b5c03d00ed18160f380630b9a172c31786310c0a1824320865f036606c412c800d12d60bfc08f808f026601bc03e8b649d931c6c3334eb59d6a197a703cc151d8202947034ec78c5a1c643114ebf87563afa762c63101053b0e0b981e49d8305e40d84ebf80ca0e0275ec5d90b9a172c2bb856b05120c6417b4ebb96aa088c754c02303c93a1e11181e49cbf0e9c618ce0b186d19ee0338e5e89db13b47438e6d05f219ec6188c209d4b18ec0784c3185f213b433d82270bb217342e5806118620c6417b82fb04b209fc0ae8ea89d3f382c5e34e7f80a6000c0784c3185f213b433d8c309cdf01ac1d580988cf73a1c73682270bb2175c2e685cb04e20bdc17f81b90602023404a815d004e05cc0bf8157070a19ec5eb8bc116ce2fdc60f8c3f186e04dc22281ef109919ee33d8e6f1d3e07a40f58b609cdf30040e48e6e8cf717642eb815716ca2fcc5df8bd5184e30b40f88137088a2132276c2271cfe05fc752822705f217642e685cb0cf6057c0ae831905ee09642764eb99d6e020a4c1c98301053ace384863a89db01942768eb318613ade31d8eb58e1218c2759ceb11d532ea40528bdd17863aa408480bd130718cc6fe80f08cf7089c2ec85cd0b96260a307c0830c6a08d4307867a9d63017c0308bbe9d5705fc01e819e9cff089c2ec85cd0b9639fc17d82ff04e20c62751c525124d3a7638c86389cff39fc2ec85d5044e0194276820f05f2021c0af815d1d4601847588eab037209c474e4eb197ee2e7c5dd8bd1180a02a41d48e7d00ca04cc09a807700762dfa755c2f9044e01942768e7f1d4601840af8eab17ae2e9461f83a90062028c0848eaf80a639660418e590c313aae17c822700ca13b473f8ea302ee057404a85d90baa083c0f48ea51d5601940548e9f1d5b0e045f14eab80c208cc33986010c5a3aa662683a90105) (ReplayFast.packedGroup 6 0x18cc33081af0366002c26380830a7623561d48e5091a70b6451587850cf605742bb856b03520a342e588d31eea291c46a4a4f9d6a06ca523c7850cf605742bb856b03520a342eb85ef08f211cc5f68547092e291a469c2d90f0a19ec0ae85770ad606a414688d294571e1433d815d0aee15ac0d4828d011a172c2e68f0317be315c051810900a6186430d861d0e321c2437c86390c9e3dd407880f5149e02dc23a8a5485b30454238815d038a3c7c16c8093038a3d4c3c2867b02ba15dc2b581a9051a0454238809514563a3c37c8a231ef23d447ba854518dd288e2e585cd149e0b3c5114f79838a3d4c08a8471012602543c2867b02ba15dc2b581a9051a28ac74786f9011a14147bc838118c13de63c2867b02ba15dc2b581a9051a172c2f78a4f1eea382c5f14f758ca218f404685cd021203c407a80b708de2956097813302d928ae2eb85cb1f0a3e242eb85cb180a15142a78c0714aa300a16ccf8d038a3d4c3c2867b02ba15dc2b581a9051a172c5158f7505b23e147c58f7918093e360e28f530f0a19ec0ae85770ad606a414683011eea0b647c28f8b17e609047824f8b8bae172c7c4cf61185a15142a78c2f1852295624b85ef091629527c3c6330df21a327c2cbd51ec22f427a9c0a3014e153c5f242d98f0a0454238809501263a3c37c863d0ca21a3416c8f531e9302342e681091e913dd63c2811508e2057404a8093011a17345ef8bff014604247b08c231d1e1be431e86511e9303c40b580b71ee91e1608a847102ba1e1412f8f49038e07146198f1f97fe2dde7b08c23012a02342a28c590a0a3cd23c2c15d0cf617642e585cd17362eac0518b77062a3c7c0e383031f061e14169878e9f0719ec5cd815d17560c0c5da8f7b1f03020c31687190ce608da5bbc67b176a3dec5cd80a3022a11c404a8093011a17347bf80830c5a1c643118e9916b600b47c08f4716ee0314097813300e2079c1c08f05175a2e8c1c68505175e151c5db4f818cf63a645ad802d176a3dec5cd80a301263dfc041862f0e36180c31687190c961864311811508e2021c04685cd00a606ac1bd812f026605ac038830103ce091a1bdc67b012a023401280b7070a004c1bd8bac9d3319ec5da8f7b1736028c0498f7f010618b438c864b0c323c045bb802f021e014c0e28b9f1d3225aa7bfc06100ba2e8c7becf7716b53dee1d28e0b17593d260ae825f1e062f7c051810900a6186438c862d1e913dd6099812e9e9305745ef80a318ae382c6298063074a020a79ac38118a53c7e619825f17493a66099867b173e2e6c74c8f1e9deb021c04985d90baa08545e88e99048d3a3e0bc80610b9618cc3308083036a131c293853b1d1d2fde2e585cd043a3c1a025c04b17ed3a160848bdc97ef2fdc5ee466d8da219b25fbc5770ad6043c0848b891752030c07e80ff02be0a125bfc5cd17ee307c0e5c0691d09012e02581c70b5e17645bf8bd7021e04245c28ba503963dfa5bfc5af009607145bf8f3517fe2f447a48ef49e6b2f840878ef51e6a3d261398f229e6b19ec2ec85d71e6a2e2a77ac1091e5a2eac1868f4897c32f7c186829a96ff012c0e280510bb2175c2e68b7f01aa04440878f4717d22f4433d8f6102aa2ee45ea896b053e2d7c77a886f06e60dd45f0839717c92dfe2d7829b16fe16bc025804d052e0b2c2bb856b04b20a347ba8b950cf617642eb8f349eeb19ec7b08eb1060217642eb8f751ef62e0c79ac04101863cd27bdc1791ef60b5416c829f0bde15145e64f7b8b961a2c34787090da2197c31a81b50106131c1d48e51043e14ea7bacf6106020e7475880830c661be434682d505b217bc2a28f7517993d860c08f6096ff16bc02581c5009a2dfc5e88109173e19ec0618bbb180a03fc12c829b0602017c7bd868f0da218d404183a90a8a39427bdc2d91ef317bc2a28c069eeb0a7c6174f73870a30da7b8c1810425399e10c8c0880973dc4608804b1eea072e0618e6680973dcc5b18f711ef62ef4608804b009a16bc2ec8c131efa2f4c0e58f791eff0c5414d41cb826e030c02e85cd010618b431987190df2188c346807103ce03f407f808d012609640f08c0903de07ac14f81cb05b53df62bb856b051a0a5a7bdc67b1ee93dde03285cd03fa07827b9cf711e022ef460885af0b9617347bd8bf11ede0a6c14b8c091eee304c7b9829f045a072c4d94f7b9e022ef402f804d00a207246068f79010618b438c86ad1ef2153c60b83bb17a6122c60d4f799dbe151460e4f7784e63dd65e9810917413dce2ec83149d8f3b1c0414f719702043c5e94f6f807a080c0c0819e9edb18bc0414def81060eec6f7862c9ed7028c5e94f69817602e45de867b17413d9e60f829f18653d9603486529ec704cc09b896b16d13d862e6806903f6078a7a3c1071e8d3cbe775816a9d4f05fc7534f2d9e5e3cb27afc15f01f53d6e04e8f5a9ebb028c04e8bd717a225ac5af4f5b80e20154313cee70c4d3d6605e80f09eaf0a7c0e84f5588a60f3c237844a9e9f11bc59a4f4d8b9617340ae821d05f5199603081d083973c840e586650e253c862c08f209e7308bc1844f3780ce17642eb85cd002e010401e8159025d3bfe16783048ca7173479c44718fee19ec0338eff04b2231c2e585cd1e6e0c047a6809502ba1f8c0268f4f16621ecc7aa810f02122ddc78a8bb5018a))) (q (q (ReplayFast.packedGroup 6 0x1c242ff86390c9e004c079817106360fdc2458c4b188e0db41a8462581ea2f0c02f8109014602540468f631cf2020c1d28381188914ae08480a301ea0254049866b0c4a11c43218bc117763d845df8e8f0df219445e1816b061a04cc29546258cd60424051805f017a3d647a586390c7a04cc09b87190df214ac30c86330cc23c04312830d16d13c060e2803100a52da65b4896b17f93bd612083149db73b9c33b412f8b961734180812f04b20bdc7524ec3812602342e6817302f23c3a752c0eb01ea058273fc135026e2e2c5b5803b00f104be1808109014603d4097852b177a017c7ac863d0df218cc73f808296f700b45bd4e7f9dc2306a295c0f5012a0234335852b178211c43218bbb1ec215145e683811df5190e08480a3038a0b62295c66b0c860424051805f1eb218e431e87190df2186431986610a562d9c312802d038a014a335c1090146071c16c452b82123d6431e86f90c721c643118643014619ac16c80a3010e024c0e2824703ce14ac02f8093011a17340b9800503ca2d945bdc13700e114ae319805f0106198404a80930b9617340da84c70a761e14293852b16622a2408c88a68f0b30bc7b08c068cd704247ac863d0df219ac02f80a3012a021c0498179048e079c74781d28c870424051808701261e1402f8f590c7a1be431986610cd62dec0e381c50c4a3ddc1238f3f03ce2fcc0bc854503a6020c0da8527180d189604a80930b962dfc0bc8083036a397c263853b188104be18080f50bb2175c0ab812f0f0a017c2ec85d701ea055c08487851eb22dec0e281c70c761c2432180bd0266189408f8445187e024c79f8c048f0b042405182d901ea024c0e381c51cfd189608480f50c4a1be431e8f591d3d189608480a30c3a18943c24e7f9e822f02312c5d90bae03d40ab8095011a0e04018809318022dec0e3862496f7042405182d88f0b17642eb80f502ae024c02981c7038a06a460086259e7e30da0d4c095011a0e02097c0f50266042404a808d177a017c05e8f590c761c24321811f1db60e0460a40f5812a024c04685770ad6173433d815d03521e1431280f5051a3dac6098c1b17a63ab47618c091e0a07940f38023004e04bc1c28133182a018c5bd8303144630347ba8f770df22d8c314807096f704247568f6b02d63d2c3288f690df22e043148f0100e22d8a07ac0950126172c7b28f1f16f63a6407a4b7b80c2018c30440f59eca18943c280f517aa028c08480830c622dec38480031d492dee3c28f6517aa0424051815d18463c7c3128087012602342e6862d0c621c6438486230c9618ec0788f49016e0c04181812f183e04cc1238f8303ce01c207ac7850cf602342e68e7f01ea3d1c0848f7916f600b40628083025e18b409987190c4601c40f381ef1e6e2f4207ace7f0c4a1e1407a8003130503d673f86250f0a02342e680f5025e02dc4c14ec78c66020a73fc0a3014a027473f8bd681eb3bd4523815d1dea04cc78f86250f0a045423880830c5a18c43198f830e321c2437c8ec70c9618ec34681eb039e03d45eb8c3302da11d416d4ef582663c7c77a8e7f01063e0e31287850b9618b431886330e321c2437c864b0c7603c407a80b91ef23dd40b68f7f88ea20ca7bccb5f1e022dea73fc11508e2028c0538be516be3afc73f8be29deb04cc7b2806d013a3b1c0f381ef010618b438c864b1dea3cde0bf8f37033d3b1e04e8ec700e13c7e7b286250f0a05740438093011a173462b8beb185a028c084806117e2020c31686310e321c24311864b0c763d240788301060602dc00180b9187e04bc5ca824702663c040f3807116e12fc65f88f039c1631825f8c0950126172c1d381b318dd189631282590352306c7b28c2d022a11c404a8093011a06e40138783070a31bc52ac50518c118960d4815d012a024c04685cd14aa3dac6098bd31dc23ab47618c091e0a07940f38023004e0604097838517e204cc60a80631eda1c6c312807116c63ddc606830303923972761c1a9022a11c404a80930b96382c60a8505183a3ad626c853a9d5b00b40178b631e022e0274cc3a90366394273fc5050a8e2fb2738c303046d395e7058c009757024c3084a5584b2024c78d4a2b89160eea3c2c67b03522e847b28ba3022a11c404a808d0f062edc282838117591e0e04a809306f7172c0d9c4db0a7506a608a847102ba19ec04a8093011a15dc2b585cb0b9a06a4146878503662e6c5d58bb501463dec3c18f7f1d32020c5ad862d0c5e18c401687190e361c2431186030cbe28ac0e28b9f1ec22e8c0bc837b036a04bc26381330a7601c45db81cf0bde289a515c093011a173473081af1d862e8a3c1c67b02ba06cc5d58b9b01461e142bb856b03520a342ec8315174a071c18187831f0506ce0d98a2b148f028c0528bd6945706cc3c2867b02ba15dc2b581a9051a04542388095012628ac0e381c5186630fc5eb8b7f1d1e1be431e86511eea288c7a44a2b8f0a19ec04a808d05b23d1c0848b7b17d63c045af805d11a63ab433148d3812602342e68e61035e187e7618bd485b3187c3688663035e00340028e5683671e14049808d0b9a0b6446981b317d6042430f86d10cc639840d78ec31859187e30f863f1cfd234e16c87850126028c04e8b5f1e023ddc5bd8bd5020e02e47308e7101e106ce16c8785012a024c2e588d30df2) (ReplayFast.packedGroup 6 0x17fe04a80930b963ad2024c0950b96024c75a80488a570a7c53941399c16314a024c5ff0092057c07a8093011a173409c8c1d179a2fb462c8c6f1ca2017c041862d0c621c6438486190cbe14ac61781e502e6060460381c51e0206bc0898259189e3cac636452b81ea2f3402f8e51010618bc38d86670c820254043808d053e05e40e881e71caa22b409041398bfe01240af80f50272306c62b8bcb0a5630b414f88d3168b0e9c78148d38a5630b40bc80f51796017c041862f0e36199c0eb878f8a0a3c0a295c0f51796017c04a8093011a17340f2802702e606041c28c0518c2071401883a716c104e62ff804902be17642e588d3062a04e43c78b450a562f4c6098c15181a17bc5b34ab386062aca295c09316f214ac0e381c516fd2de62ec815f062a024c04685cb0b9a05cc0ba8ec303ca2dfc2f78bd5184e2d9e1818445156514ae1d4805f010618c4384865f0bb2057c18a8661035e09645bc85ef16ce14ac5f18445025d2de62638095012602342e68c2303ca2dde013835896cf17bc295830316ce04ba295c05f0752172c559852b16cf111461b478f8bb201240af8315075203d42e58bbd178a2ee45e085ef038e0c0c3c7852a827301240af88d3075203d40308139177a2f145dc8bc1038e0c0c29548d3875217fc07a88d308e22ef45b38e0b1df52d9e07a8095012602342e681e51eee3d84013817316ba2eec02e802d038a2d8604186438cc218b426387190c32190a469c3a90bfe0124049808d0b9a017c04186310e12197c09c8b6117a62f547c281e5038a008c469825901fd2d861d485ff00be020c09c8b450c661be4367862d0e321864311804902be03d4049808d0b9a2d9c5bb85ef16c2111461381e11eee079c5bd8b6c96ef017c049808d0b9a308c0f08f7703ce2dec5b54b618bfe11fc2458b6116d3153c6144b6181ea024c2ec85d70b963ddc7b081571136059409b8f0116c12d9e2ec85d70b96304c60a8c090bde11147bb815716c604dc44d4b45812a024c04685cd06ee0e1401381e50c1104e61d485ff00be020c31986f90d1a18bc38d86a50cce1904024815f012a02341c0805f075217042e585cd0352288c6098ec3169a314c222850514f2074c598837f054217ac09c4a238b82172c2e685ef053e29f416d8a89088a110c21e850309fa30545a8826184c2096c6f241a98b9a06a45ef48cd8a0a29e22ffc04902be03d404985cd0146029404e80a717722f7c5f58bed17ae2d7c5f28f771d7e2f540d4cbe3053e14142228a788093012407a8093011a17345cc8ba1176a017c2ff8f7b03522e8c0f2802703022e7c0e288cd0cc2029404e8f7d1749233604a8663898e0d62330ce65036106a60248bb51ef62e842ff80f51732017c04a80930b9606a45db853b098e19840d886630da218d404180a5014e2e942a38bae8cc3071c2a28ba4835301245d08bb51ef617fc07a8b9900be2d142e085cb0b9a06a45d684450a0a2cc453c85eb05422e6c05180830c5e1c6c32086670d4a074c1bf81398a36003c18f83211bca04e408f45ff812602342e6817302f207945d140498bfe0122079cf8701050126079804917bd187e2828c228a5702947c040f79c0a08da024c0f317d6198429580f5177203dc02480f51772017c04a8093011a172c2e68bdd061a2f5c05288cd17da14ec26382370cee1c2432f81b11d82187a466cbd707523a4c3008bd481ef03d45dc80bd00be071c5ee8bd701ee3c8a330c0f301ea2ee405e805f0bfe0c0429580f30b9617345f58661038e071446682f717ba2f5c07bc2591ea63d441d480f707ee2fa42de8be0919b021c0498ec318662ffc1238f611e7e15145bb81e718462dac62c809d07523a0a330c0f30bfe2fac180804917bd190e1a9835b00ad1896390860d8e02158a024c52b01e6172c2e682f704b202f47058be3088a0e9402f80eb012a234c33186d10c6a183431f864701063d6408f80a5014e0124796813317ca3d741b6817506a20c6c0094607859e23322ffc2cb1d4914ae0798bd2825f172c2e68a23059a0b4453e40f3825e3a94079852b0bfe09647918c108bff04bc75280f318363b8475d80f5177a04240518eb91eb114ae752812f01e603ac04a80930b96303475e8eb51ced06ae19183e9068d03ce08480a301ea0254046852b0bfe190c079864f0ca21c2437c86070c36197c31986790c4a014c0e381ab178230fc02f80bd0106004c1d2831b1ee518960518095000218940e38c3f01060e9476b8c368c4b04240518095012601641ad862516fe3b0431cc4c706ad1896051823681e717fc08480a302e205ac09980f30c7218f438c86f90c3219cc319862500a600ac0168237010e023403c8b668c4b028c07a81c7178230fc02f848b010630ec72f8543188103ce051810902e2172c2ff80f50c4a071c5e08c3f017a03cc2378f7e8c4b028c084816b026605c432180f5010e023433080bd026e03cc3128b71180a00f403c466197762f2c31280f3016e02e45bc804101bd190e2e685ff0212028c07a8093011a071478086190c361c6438486390c9e19dc0b8816b0c862f0411881e703d207845df4643826602f409a813701e6189461f8b71172a08c40f38e528c4b172c2378475121517fe29582590212028c07a80951e462f0c626805f017a18945fe803102ea3c0430c861b0e32)) (q (ReplayFast.packedGroup 6 0x96407d82ff12d6097c629411b8352150c1c08c61087e111c5a9811b00be170463380a7073e17b410f82290456089461f8c1b18ae30b40e38179010618bc318871b0e12199c32f8e5b03ae39840f6850704c103de0e380f71cc12de61868c4c81eb173432981e51836060407a8c048703150c2f6822b012e023c2228f350bda08a410f8097011e10f422184450236017c5bc838116f50236046808296f717045a88c5f186e305405383a102f2071c04186610c5a18bc31887190e361c2433986670cbe08cc0eb81af0a2a12841304b798bda08942228608926f05e40da461b986e309c16585d90baa17340588be3062a2db410981eb126d17fe2ec85d50b9a01a40f081e50132060430d45ed8b960ed475a411b8232046c5bc85ed16f608ac2ff8c5696f72ed402485cb0b9a17fc62b82ff05f609641808b6117d517b60d485ed088a2de408d81190092172c2e6896b18a608ac17f82fb04b20c045b08be296f32de42ff8c5704563bdc6264b5f871a2dc22ffc05f009217642ea85cd053e30b40348653044a07842ff81e5183631840b98181180a07145bd8b5f18cd2dee2e580a7073e198426383b50a752de622285ed0352314c1158ef7188917b6222805f009217642ea85cd053e2eac0348653044a07840f28173030217fc2f68b5f875a02642a3861b8162085a2ffc5cd00d208940f2802707660e122f6c5cb18be305460083b5014e0e840e2853b098e19820d4c06b07660e0207ac083038a00c4046c6311dce015a024c0f5011a029404e80a700922f045ae8bc91d7e151c5bc417d89c20d5a024c08d014a028c0248bd702fa3a545ee417d811a028c04e8b5f014e2f9475f80491eca2f542ff8bed03522faa046c049012a024c0468e0b06f62de20b0cbb718b202f414f8122811b17fc024817d17c2058407a8f651d62020c0468e9502be0be42f68bdd1c1603d40248f651d62020c317871b0d4a18b438c861902c22ea4084861b06fe311230dc0950636001c1a8835b00a917b602481d59eca3082046c6330df21b3c317871b0d4a199c3208eb1012a021c0468121023e003c0ea829f18b2382c1bf8c5283ab18cc37c86cf18462f546168c2f0bde11fc241848b091230a4615836d078d0236043808d026607542f6861b1cfe2f7a30dc5cb0b9a0a7c53e861b14f129562f78a548bdb2fb462c8e55053e079c091800d03a107562e58c2317aa30b461785ef08fe0594419417b88b20a7c2e085cb0b9a14142228447151207540eb8b530bda05ea4b5cbb5088a2eb23c7c35b06a10b5e30483a7185d058607a80491eca3ac42e585cd17c20b5c0b080830c5a18c438c87090c9618ec3c7896b176a2e7c5f5496b8f1e01247b280f505ae2f8475884451c162f8c73e8bac8f1f03d40248f651d622f845d582d702c217fc17c80830c5e1c6c333813302322e5408c813301ea01247b28eb102fa2f845d585ff010618bc38d8667088a382c5f18135026e2e345b6896b1ca6079c5bf42d780922f847b28bab01ea3ac40af8bbb053e020c5e8862f0e36190433385ff023a00340e881d703ce0b5c3c78c6e85af03d40248f651d62020c31986f90d1a05f40438093088a393c2f78b7b05ad2f8604a809306f623545f84bd1826601247b28bab02be2eec14f80f51d62020c31786330e361be4333868d0bfe2f446378b9597d6382c09a813718c22e545b885051ca6079c0ea4bd197760a7c2228e4f0bde0b5c5e88e0b03512f462e585cd02c61fe25ddcc571c1611146294bab9daa18225cfc10902d63a447ac4b7f81ea01247b28eb103a207540bb8c070a0a395a5bdc301048d2de60248f6501ea2d9e2388efb17990dfe282837e9687021c04680789283172c2f7844511351fde12c81b88f07122c6f742639d2a31320bec04904c605f4619878309d905f60248263012a024c3fb8e5f06f631020bdc17d02f6146c6f247f781ea01247b28eb1010618cc37c868d01ea098c5e08049012a024c0468783188230fc7b28c1f053e172c2e685ef14fa0b6c2228259186e0e1401381b884c701243c182628c3714145a142638c362fb407a80490c3613b47b28bdf0fee2f5428289411686098c5dc4b438bde3c0a4a0c3a91e05098e14f861b01ea01247b28eb1010618cc37c868d05b609647b285d90b9617542e68bab17a2083c0f4894084bb098c12e8de48fef3ac43fb8bd5010e023414f8df10bda17bc78185cd14f217041d3843f088e020c317871b0c82199c0eb81d5001a05f40bd81e703d607b408e8de5026601f45a14b6182123d2a30dc0491eca024c2ec85d516c217fc27683150c36083c0bf8b5b89c206ea4a5c1091eb1186e07a80491eca3ac430d8c57185a252c5b381e916b52d9e0f5894a8c3701247b2861b16cd252e2e585cd060624dc786860f129614a45e6461b80620724029861b0e1219dc1198e7103d2308a5b3c09316f630125adc04916b630145b38c4c96b704245ad8eab173d24de181829f126d2d8602480950126172c74c80f500923d9475880930bfe13b40b080830c661be43468b6103922de4181860f03ce2dec6038bbb17e617bc14f82d696f705fc0dd84e903412de65bc8bfe96c3020c31687190ce63d945b08e7102fe06e413b8c4296f3310c5b3c27717552d860418e5b0c5a1c643398e71184607a45ff48d382f21982456c3a51d3d) (ReplayFast.packedGroup 6 0x4c2e68c6906f202cc14f81790f0e04840e8806f0266079c03e8b728637001c009805f0b96173404880970a8a020c31687190caa0eb46338c1718d217bc53e829f1852111c7b081e503c200b4601817303ce07140cb40f580d2086404c40078026017c07a852b069e304c7058c530a8a0e04041862d0c5e1c6438d86190d4a1e1418d878f000d14ae1d0839f1e050d3e07a801300be151404186330df21b3c1a78e0b00be020c317871b0d4a004c2e585cd0a56180c345829f14fa1a3402f80130c5e1c6c320829f024602dc02480fd02c11a2e31986f90d9e004c34583788c070d6c18d83508a57382c317871b0d4a004c02f85cb0b9a14ac301829f14fa140c346c37f0d19180e70586330df21b3c00980490b960de430185ef08fe2b6424385ed0c1230ac1b48387184914ae317871b0c8218b438c86ad0c3214aa2f6c2190b9a01a40f082438486026207ac01300be17042e5839d01ea315c5a68e0b076a314c1c080830c5e1c6c32086670d4a1e140078011063e0c8409185ed18460a842828b3103a617ac28d83891bc91e161bf8c230bdb0e3408b8b6a800f382c629831b000e0c7402b8c51038a2ffc1b584c3090301141a440f5873a004c02f85cb0b9a0ed4041862f0c661c6c37c86a50d9e382c24080f500f217b4345829f06fe29f4346c5ef18c11a2e30185ef077211fa301cc61185a045c5af45ed80260ed41ce805f010601e4317871b0c8218cc37c86cf090203d41ad86350da21bec31887090cbe0c6c007801102460d5426381b505a614ba240c39d069f306c60e85ef08fe122c5e940f59c1618bc38d86a50026172c2f6848100f203d42f78b3115b20d3c596859d094213dc27c851312162cac59981c51bc103d61ce80970122004c02f80f480f318bc38d864101160244009805f1c9e0de414f8387071a048462e8b73026600fc03c44819c1618cc37c86cf0c5e1c6c35280130b9a12041bc829f14dd12061ce80970122004c02f848101eb03d4630837f185912062f784808bdb18bc38d86410c5a1c643568619073a14ae009805f000e003c02a80570246047c0e2829f1f0a05941dd4503876e175c24b80130b9a31bc5f68379091614aa265c543070113262e5822b1d690e160358384888f2dbc08b8c28887f172c11481b286f318c4384865f185e01a43298c1d009217343c28219038a05d40f281af0046096412f80fb176d097612f82d88237172c1128eb48027382c12e8013014a30fc053854f18cd045e10c8f768027046c12e8c6f18c20e9c0098c57022e306c13184ec822f097408b8c2d00be05ec3008c3e82f701242e585cd043a2de417d411780be01242e585cd00d2194c1118c1b03ca0bfc0b9818104b230140e28e65035d004e08d825d18de0e9c02f80830c5e1c6c320866700263d946168505053e05ec0eb800d0239004e08d825d18de0e9c02f80830c5e1c6c3338c1b002630b4282829f02f2075a009c25d1836046c63783a700be020c21f8447002630fc0e3811683e716846f2411780d2020c31887090cbe2d4c2e085cd1cb6079c0f18173030219840d78c050996132412d81f31bc9004e034862f0e36180c31687190c46097402f85cd04323ddc0f081e516e2079c0b9802d00e20de408b801289fb3c74608443d80d610f2221c3ab1dad10f61d580b301310e0617c8c5884bb382c12e42618baa154212ec4450236235402f83810bda309c12e8c53044e08745bf8b9e84bb11142f68c270702046c6318b51087a110c46a805f009217042e585cd053e17bc54484fd0a06098410d8c37014a020c31986f90d1a0b6c12c825d12d5098608d844518c617bc2f68c27053e235402f8049182a05e413080830d16096412f896b820225aa345c5cb0b9a0b6c34587090ff2197c02681ae84c3111460a85cb0bde173414f8a890a0613f45a8843d0886170431986f90d1a098416d45ed8236235402f8381088a086461b80a518c6088c62985ef012e17b430d8a23898e3cf230dc0830c6a1b4437d852e870317b408d844518c610f422188d500be01242e585cd0702309c511861b18a60bfc12c8b7f010618bc31886330e361c2437c86670c76197c3468b9516f52dfe0518be28c37309c2e585cd053e17bc3c480990166186a511c3ad0bd90e0608d844511aa017c51183810c85288e052809d186e3ddc5b645ed8236111446a805f18be029c2f680830c661be43468b7f184e288c6298227043a2e7e60a8c370c03071c3004a238baa288c10d8550944711145118c6296ff175410c85508bdb111462f80a70236318c21e844311aa017c02485cb0b9a17b43218c27010618bc31886330e361c2437c86670c76197c3468b7b16fe314c17f8259172b09fc4b5894b17c52dfe631829f0bde317c2eb85cb0b9a125c5f1848b15052dee02485cb0b9a30545bf8c5305fe0bec12c8b7a96ff30540bc8b5100be170414f85ef03a2075c16d85150a060982321c5cd00d2194c0f28c15004e05cc0c08c010106071401886428bdb111462f80a70236235402f80490b9617341c08c27010618c431987090df2197c34685ed17760bfc17d825916f630541388c4496f739840e38c45061a30da2f6c44518c60a7c2f782db04b23c6c51143818122046c22288d500be01242e585cd0ca6079460a802302e606046008083038a18c4384865f035e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f462a40778096004c02f85cd053e1e1c0918121001a02ec09981d103ce07ac0f48543171e2dbc601843f0082022c03b40bf84523d942e58c29017b0ebc0d94079809605c4009805f00f2020c316862f0c621c6438d87090ce61904352865f017a02fc62a8c130702382c0e38c531d820dfc263831d1bda314205fc0130096073428185cd053e29e476b80bf1dd2307205fc05f00260a7c09180b70b9a172c53e8049038e398476082590a5603ec0b040bd8096017c041862d0e3218640b880bd18aa0e2c6098c23038e02fc6f68c51006613f205fc0690b9a131c1c440bd8096017c03c80830c6a1b4437d80bd183a305c1d681ed183502f602f8079010618b438c867302e2004c2e581c702f601a405e812f012e131c05f890b0a5717342928a79059e08da05fc171038e017c041862d0e32186405f84fd80ae0d6c1ab417b80f205c400380130bb2172c617817b0bde0c545598bd4825f01a4041862d0e3219cc2e683790cc209640b9812f03c6079c11840bd80d205c42e680bc896b02c403b43898cc20dee0b981e303ce396a18fc0830c621c2432f862d0e3219cc0e38f0a80f30c7c2a181710096004c2e68c1700f2315218fc54302e2012c2e68c17185231540348225017b07940f0817303ce02f20b8c04b000e004c0248c3b063e05c46208c31075a0c8460f8505120e0dbc56a805110610c8611185fe863f012c0038c3b00be05c404186350da21bec1d68c33188230fc0f6c5ef144614ba0b8c0070096150c61d404b8a56012a03cc1c700f1012e1db80070baa012c2a840c1838e13f205fc05f010618bc38d8641002600ac0018005005a047c05e8b730266079c03f40bd80be020c31887090cbe004c0e38e5d035e0964097404b80960ed4264404b809601ee1da843e809705c41da805f0b96012c609811b038e308c26c853b011e022472d81e703d607a45b58bff007a01ea025c1710a46004c02f85c10b961734041862d0c5e1c6438d86190c82199c05e829f14f229f4025812306be003406080bf03a207b40f484d914ee12842cb84cd0dd21bac39687210dba1c0425a856314ea2d242618b4e817b05c41da811b017a13641ad835f06a60c8c61241718a46001c009805f0b82172c2e68b4b1c160ed408d8c37183e3d9c53c8a7d09b2020c2838a770c5e165c38d84cd0c821bac0918721018202fc306404b8026017c2e68a610246000c02b805509f2012c53d40bd80be020c31887090cbe18bc38d86410c5a1c6433986190026302461181c700ae000c0028123035e0b3411b4079853e2362003c0130092172c0038f65043601e41ce80bd06f60c7c1c083a702e202cc04c87ab0a521e9a18fc8d5063d05c676b8c5e817b0e741d1839f087e393a03cc079000e086c7b2801300be045402485d90bae172c2e6817105f60bfc180825904fe0e241bd82f9017a020c31887090c760c84059843d013201943d381570a0a1d1c5f1813716d902f60248c2917aa2e8c0598109017a02647a58065026e2d921c4c05f010618c4384863b075a0c865f2894b175d05c603c800704363d9400980490a060dec1c4832102e217aa1c4cc55070202cc21e8389013105c62e6829f05421e1c0b845eb8b9630bc6118c290bde02cc3d580988a070ed40ea8263071611fe150817a87170eb462a42a18b96173414f85ef14f9098e1da83ad18d107561d68c2882e302640598c6880f305c4003826302e2075400380490b96086c2e682fb00f20edc00985d7092e0a8411e82410f4e073c3af417180f2001c0b8843f0642315a1c4c31b18a50c867b2831f802605ee2e68c2d18de382c14f88cd18c105c602f8007010618bc38d86a51eca004c2e085cb0b9a15140b88b4d18460e04705817b18a505c631986f90d9e001c7b280130b9617340b8850280f3001c10d80490b96173403c82ff1d2a096413f805f010618c4384863b17523a147ac41d5800e3a540ea42a18b96173453e8a7308ea29ba03cc0071eca1514009805f0b82172c2e680830c5e1c6c3528079169a308c1c08e0b18a6315c0bdc5050f0a29e4598831f06420a842f583890716379203cc0071eca151402f80830c661be436780130b96173403c817b185a0a7c53c8a7d0a4a138453b417b9eca172c2e681718bde29f423f829f09162f52003c049000e05c42958545043a0be446a83a718ce10f46304171800e004c0bd81710c3e0be42e6821d0092172c17d830d188e382c0598c45013201a43d385051841187e2e6821d0092172c17d830d0a8e311a0bdc171000e173410e80490b960bec18683ad188d05c6003854505f2173410e80490b960bec1868c110c060edc02485cb043a173417f825905f60c042eb849702e205ea301c0490b9608742e682fb061a2f720b8c05f010618b438c86ad0c96004c2e5848b164e2c8c0b8852506f201445154379949e020a18dc0690c3e1e9a003c0070636153c62a431b863615141a7c8d5168a31ba18dc007002601242e585cd063615141a78c1b182e30742f780b314fa1eac04c829f1ccd0d3e003831b0a8a004c2e585cd1c160d3c1bc829f14f2295453e43799c16017c024860306f2182410c86428c07319c61680b301e90de600980490b9617bc3d58379013208645b44379822a17642eb80b3015e111c5f28157026e25021a7c05f010618bc38d86670c82) (ReplayFast.packedGroup 6 0x4bc17c80830c5a1c6430c80110a0a180460a40778b9a019c0248131016e008c73981330cf6003c2e582fb05fe0794180825916aa01ec03080830c5a18c438c87090c9618ec0b580f11735013e026800f0596001c5e08bc7177a013c1d3839f09962f22027c1c7000e2f1c031800f0092172c2e680831d2618c403b8bbf0e1208ac32f8ecd05fd01360078007009215dc2b585cb0b9a087417d82ff061a3c44144400f800e01242e6804d178a019c0988025001e0e0c629400f800e013478a8bc50b9a019c0248131018a2e2c08380b70046003c523847100c6013c6098f65184614141c08229018202fc04140c1873a10fa05fc6310e1218ec3fb80f0809f003c0268c33000e3c545e285cd00ce012409880c51716041c5238ed10c321c64316806301060e9462b404d9c1603ec0268f6500ee173403380490262031405b80250046003c523867b009e2eb45c68c27005e041c03080bf0106235463040bf8c5a18c438c87090c3218ec02a80f106b6096408d404f81f601347b280770b9a019c0248131018a02dc0128023001e291c33d8063009e02fc041404f800e11c47b2804f0c5a18c438c87090c3218ec060850517063bc4017810704b201541ad811b8372025c1a840c18c5a1c6430c8b97005e041c03cc05506b613841aa404d801e03ec09c85cd00ce012409880c5148e19ec02680c11861013607d800f027201e402680bf874a0e9c637404d9e0a079c03185cd00ce012409880c5016e39cc0998a470cf6020c31686310e321c2431186190c76013405f8ead17422e04038810716c6014c1018edc817f018c08d404d974a2e140268c0c80f302fc03c4139800e2f3403b8bc1178e2ef403183a7038e029403480070b9a020c31686310e321c24339865f02722e6412f837b035d04e60e380a500d2173409c802303c6079c1194139809203f2027c04f176d04be61b8c1f0a0a310208dc1e7038e396a07dc3b5087e003c1da80fb00ce01242e68131004a045e26c835881f7001c5e38bbd000e046c5df817908e213fc28380631782071c0528b470b82172c2e68bcb115a1984041831f0c621c2432f8e5b1cc2073c2cf825b14fa110421d8de4818330545d68b8d038e097c08382d88023173403380490262031433d8c1f17062e8c0088c088123136c0dd4011820e3b42007c00708e215140088381001e141409c400f8022003c10c8c2280231514024801101223d9410d80131dae01da048ce0b0a8a004402485770ad6024433d8013051a08642e6867b000e11c42e58079017e18247818c15175a17bc12f8a27039e08ec49a40bf8b9a019c0248131018a02dc33d800708e2018c1d3850518122e0c5d1810704be03c431e86f90c66020c0518bd480f3173403380490262031405b867b185e31bc03c806111aa18f437c86331d2e020a048c0490bda01da009c5d90bae17340094077800e2d9a008c00708e201dc0088f6504c607542828e0b075a317a03dcba316c22f52008c00700ee025c04885450092173403d867b0262008c05b80c503ca382c00883ad009501ee1d68bc880ef025c04885450092173403d80770262008c5ad407b8a8a029c04b80910092173403b867b0262008c05b80c503ca382c008c39d000e11c40088061010618c4384863b00f2141460a8bad009a2e3203ccbb7172e013460e4011873a025c048801118122e8c031825f01063adc7784077800e11c45e68e0b1df62f1c08b838d16b9013e2828ba2809b097c777401380ce39cc09880c500260262025c0a3014e2f92009c0af02b1003e00380490b9a2f146118067001d004600380490b9a2f1c613800f9d5204c2003c007014602945eb800f000e028c301400f8026001c052809d014e003c00885cb009630cc6208c3f0bde242c00380130b96013c1b78ad88097004c00380a5013a029c007854f002330ec62a8c69088e0a84633400f80960ebc2a38007014a01242e68013014e00440078c328097001c053809d014a004c2e68c3b18aa111c007c29f11b2001c00985cd009a1fd2003c0130092001c007839d00ee012c17c84ed00f602fc76f832105ae071c03c4077801e004c2e585cd00ee012c46a80c1053e29e453e852918dd0306007804b1c163c22025c543001e012c7058c5f074a319a03bc00f00ee0d3a05fc00f009631a41d38e0b18bd01ee72f8c4080ef003c03b8609074a30b203bc39d0235004661d8c1f044a17fa007c007002605c4007807705f213b400880c100f3172c2e688d91216241c29281cf0a0a3b92008c007001e01dc27682f902e2012c009805f0092172c0088079064230240e3890b120e149430480830c0a396a03cc00f009605c41d680119852088c0084077809601dc2a1807b182d01de0b880770092172c00785cd04560bfc12c82fb060203da03bc00f045605c40258543002301242e585cd05fe096417d8301185201a43298e6d03ca305c0f38173038e3a32007c1710096001c009805f00f23d94041862f0e36190433386a500ee02fc07d8c550702382c629831b0a0a0dfc0078011023e074c09981e703d62dac058807c81f7017c2e6829f0f0e048c0908261001a02ec09981d103ce07ac0f4847f172e2dcc6038041096902fe02580791eca004c6148503017b0dbc0be40778096017c0b88079010618bc38d86670c82172c11480bf00ee)) (q (ReplayFast.packedGroup 6 0x377c29544b9893e12e2527c8d50132019c7014a47871a28ae1c38c82944f1604511cf251ba525ae350850a92c732240868c7092833c6422549358522054a332c1eb0cc9242e1b1835f1a41236e02080e48ccb01c431586648c4f189c03848d988e20c7a46ac06904460262466c51f1da522b60688956906312a43fbc5ad0afd1fd60ad80cb02051c6e1d8871a8f4f0574158822305e91e3e15882628f0b142c3afc2cb039a04c2396c5590a511ca60578ed28e4f0b7412681308e4b0b4c6e98dd91c5d1c8e24e84b28e430e0c36e471f88ce179a074c46702d5038e074801701c51c6e19583528e3313b437a47118a3a179a384c58706970b1c28f85e6868b0d1400d834a8e0f110418f470587de0e6a381c4730e03114c24746ff8a221a8a37ec6b30dbe12c42b083da854f0b3c15346fb868205ea37cc31b07e6143237bc2cb03d91bc635984750ddf1b5424646e99c2a16c2371c47308991b8622087150b611b6e02f80630d1a0f3436386d98d6a0f72368c58f0b611b3e25384a50051090e11d82428d970afc2f346bf8d72096a346c4550d191ae629c853701320f1424b46af8a720262356cf3b060d1aae1f9831a8d5309042a846a58b06171438e46a380c6018434746a18e1e1bd234ecf250b611a6e15a86c70d231c3c2d8468f893e1432346c3cd089d1a2e11182b11e0d19ee00b819e8ce30c8c1b4835085b700fc45542d5853e0b6a026c3031e2e013416a466f88d20562318c0710c6205b2334c25f01e1199e01f8ed289cb057c07e44e389c613942bf465f88d6179a32dc5ab03a90cbe197832d0afd196632d81b08caf0eb41a9465581ca11ac0ab465389fe1b1c22446518a6e0752326c1751e02196c0d746458046037a1ddc36300aa18841c083ba85af0b5c30982668c8700ec76946419d3a3a0231ec15f043a0c3413982f48a9b15342f3463b812e0f1a31bc03b115517d6057803d0be918d617e824d1c0518ce163851f042917d61038ed283a705dc0e985f5033118c6767864c8c5f057c1454329805a027419441ab808606aa316c36f06a1188e1d683508c3f0dac1a84615898e17f2306c3ad078d18262a485e6841705342f34209841608242f346058162053c455460389ea0682300c027069117fe2c385e68bfb0c8c1ac4211807a22aa106c2110bc608322fdcdf7097117e60af810081e704d401780f28bef02c4769432980e218ac0e94321864211fc183432786520c9c2bf45f5899219a22f9c31f08e212322f8c3990bdb10fc18f428b818603f2141c2830ae20a2a2f5c5c31c8d17560308f568ba70e8451545c180ba3d6a2dfc5c31bb516de0208e088b671734707456b8b8639322b1c5c31c6d14be2e68e0c8a1b1714286450b8b8a142a284c5c50a1111362e3844c8893171c22444b78b0612da25cc5830971047602f811c83a701840e9411f80be047a091c05f024501c602e80708243017c09043dd8b0a0f720ebc06103ad14ae2c085b28a53170c2f842a38b920a8a227c5c7089d112e2e3844a8553172415442a78b920a9a152c5c90549149e2c085b687b716141ed45038b8617ca25dc583097512c62c184b08967160c25944ff8e221c0a27ec7110d7d13b638886e0863b1c8418e44cb8e4219ba264c7090cb113163848636896b1c64765447f8d3a1a6a23bc69d0ce111c636d86d8888f1b6c36544418db61ae221fc6db0d550fd636d86a287e71bf437b43f18dfa1bba1f7c6fd0d510fb637e86a087171bf437142b78e5a0ada1c4c72d0de10e0e39686e887031a44357437f8da21bea1bdc6f90ca10d3e38d865686431ca42e9431f8e4e174a18ec71f0ba50c6e39285d285f31c8c2e942d78e0e158a15dc7050ac50ade37f856281e7028c07940bd875a02f215ac5c71ea90ace2e185f48543172c30a427f80d23862131c0691c350806034820080ff019403f426180d60e0a0f2c06903c9077603481dc83bf01a40ef41e180d207820f1c06903c5096e2e585fc8467172c2fc41ed8b9a0ad20eac5cb0bed07462e585fa8367162c1f7407d80ca01f20bec589098905ee2c583f482e3162c1f8416b8b160fb20b0c58b07e5054e2c385be82a3173415d41398b9a0ada098c5cd056504ae033812a8253019c094412f865637d208dc64f02d503ee089816c81e73cbc02940c1814a043c09a8f2f1da102fe161820e8107054c2f2815080f702a41818230809f018414f804f023901de23c847701e60b6a027c1d71dfa1912026c6d10d1d012e23a8962809308a4048401380d2378a008c0b3075a0262007c3cf1bd1001e705800f000e11c402485cb0b9a00447b2822705f60bfc180825904fe004c0258b7f009a019c7398131148e04cc05b854700f6141417c4013801e004402485cb0b9a089c17f827105f6176402783190b9a019c0248131016e008c7398133001e172c11382ff04fe096417d83011eca004c5aa807b01160e740308e75010602fc5cd404f801e004402485cb0b9a089c17f8271000e2f0a008c00f0aee15ac008804d0cf6291c7a68bf7061a0a22026c0a3000e2ee2008c00f0092173402780670262008c7438011009a003c00384710b96173403b82f9025e0e9c76f85270a5218240e388db039e381a03bc011073a13240074011809e003c03b8223002201840318c268023001c238804d001e013c03b82230456) (ReplayFast.packedGroup 6 0xc9273cc4a10a4a142273bc49f0b8a2d4273ac06f073539ce19e8c1c9ce30af412682dd03d925ee28b851b12f50cce28d8c62864b0ccc192819e9cdb05f427b83468643059c1904e67880627b2732c517175d397e17585ab03a138162898e049cbb0cf45f14e5786620e1272ac8c51196231c2928a7c8c6b04ac31a4e538a220c72714c2d11c5139462e2849f0a22393e6fb84b29c9b150c0ea4e4799221dca365c5cd0d9538de23c84489c6711bc5c14e2d8b3238a623c85ea8f7b059c3de46e98dd2123a712c47516191a462c786909c3716042c18a1099a30b34668468785a23342154c687055131462c98c509c331b143774c45804a006c072468f8a221a3a37cc3cf15e9155622086e48aa71be42a985550a1a2ee422746f98e3a1be47138c44999b33343984e0f880610645654e0d82b6032c0954ca18b863282704c58f0ef21bd2703c70d0a4d2bc6239847515e1381625086f89bb70f345cc858f1bb537d620089ec9be3168c3284def879a1a3471483da9bcb2cdc2398b2e8b6b035c2da4de3803606926edce250a55376611f82168e571cac2d84dcf89fe1bd42864d55830205f2699c6d11a6316c4697c59313ed33c6216849299a31ab46e94ccd8e1e3c82665c5810b0a279a650c31d0e1a3c8237cc5c50df1326e2c78de0992b11d44f94c918b06319a637c41307fe272a636c1690f6d31a62048818950729fc2928a8298cf1714288849f0df1318e2e18c618b1e1a7262fcf250a4d31765088511143531662e485c5135d315e1498c4898ab104c20a89d698a7170c2e28a1c98a3102434e4bbf882a105c3f24bbb88d22eea392c423177d18c62cd8724813f027c31846418146190207dc0a301f503de05280f6982b144460a4ba58a222e92466c0b111991b8e22986e281e7043c07945d38156174a627c0a91ce1170601685c08b7f16042df4b7188ce2dc2617c189185d30a60228c288973144425c4bc381962f0a626c2d10ac52ace0588ab28db7115436d452f857a14ba623c05f00c63a7a32ec4d70cb9080611182008c0b00ec3024c458ac2113a620c5c3063530fe2e185c70f511de6387852a8d4b093414246a38d46115c3b746a38a3a1dcc28787790d460e243524c3b85ca18a261bc1950a321c8a619c21b037d30c60118017034930be13681bc985b05fc0de48b191620152615c0b100f9305619e84b8966330545988d2e967f16742c98599167d189e0168626985307ec2618181034512ae25580288ddb163c3764c2785fe0bf415e8e02984b1364323427f830e09fa313c09d0c4e014a320c1090c82252a611c2fb0cb60bd2610c83f10960654430434b88d20d2a32ec56d0ace15cc2bc818b043606ea1a7c34f0cb9307e202840b08222c0260ec51709612ebe2c8849d175e14aa60dc455079a0f6a376c6ed0a51070e0ba81c291b338fc29342ab91b2124213ac27504d615fa100c2ab0401067e0cf817c982f09643d34c15827a04d464d4c13800e179a606c2cf180530262bc8160980f073c6e74c0582ce1242326c1c50c99300e3958f208ceb0d3c33a4c019de606c20e1c1c30cc12d9622a8b64809f05e40274bff893e14442594bfd9a2a04246aa4bf78b121c425f9c58f0a512fc61678e4097db116c2474b8b8a322e2a5f5c2c304820c625f4c4530bd52f9629085e697c70f2c1ed4be1838e07146b84bdf97be04240878cca97bf335c0838cfe97bb04246ad4bd79a3a041c678473588fe1cd25eac109021e33325e9c5e708d60d1a5e8c2cb1c552f3616f82bd06292f2e0e381c51add2f267198306832315e42be8190978f09345e2c2bf03d92f0e0ad80fc8cdb11ac0b54665803600840138dd102e1191e1da83528c5316ac119411d853e07ac314811d0006003433246298c8e3a8433686290baa00140384123888a048a296c3330afd0dfe1bf852c97830d0c020817c977f05a45dec6ad0a4d2eee16381570cde03144ab4bb987e61b225dbc0fd05191c9e15e8726976b1f7c43080d713c12ebe38686df09611b0e361813e975b173415e85e6975714c42d481d49737145c5cd4ba586762e8e24f84b0974311a424b4b9f8b560b940e84b9b867212c2321c5e30bc2055c32181549733114c2398448972f00fc03f46598cb2015a5cac3871b192e3e2d181d0971b0b2c150c5a905412e2e0ca84ba970b095c2bf4b8391b2123a5c0c70d0b610aee15d8b7f88820f6a5bdc75b06392de666b8cd1026e31fa5b9c065002a01a400f81a504292dc6213816a96a70b0c032806904822d4a5b5c2c500ca019c5b5437f86fe3c5a5b7c49f09652d56032806900ce04640378b55192a07a46494b6b88d2055a5b4c37d0a112d9e1be844896cb0f341ee4b638b4238b25b0c3cb080a0f725afc45d05f12d761be850c8cab019400e801500ce19540414b5580ca01a40338c911a6207ac6994b538a3e084a5a8c31b071612c23bdc015003e0692355c6ab0a151d6e3ad85150ef52d362ca8b4c8d031a043984b4f8c26099a5a6c2670b62184e309871696971c546e94b4988e6112a5a3c4ff0e611b6636c82f88e0f1c1c1ed4b458bca0c62598c13b19412cb6110818703752c8e10d8ad491cf23dc19c88e6831f06340c7857e95b315fc0c78e0295ab05fc0dd4ab38bee0b1c4554a7d8b2e140a53ccdb706be36fa53bc3b506ad1cae395870a94ab))) (q (q (ReplayFast.packedGroup 6 0x380c0118fc49f8f0cbc1ac4fc5804e0f5c0c74e518b0639422b0ce2707121582679cfc519e530562e285851bee30527e2cd23020a35827e1ce2b044a077a7d8c01900463ec2382c7050d913f060aa8157007603927dfc7f7102d3ef61e582ba9f673ecc55d840b101137d66fa8ac7080a203a75dc5c51d751a6e2c9869a875713d41d54fbb844a096a7dcc0cf01fd2f462918bd09c131604631443b887638227dbce2708953ed60b48b829f67101c21088188de3104c3788e128ddf104c3774fb181ca0552718c3370772104c7188c1a9f5f0b2c5c74fad879e11bc710456186fa37742b08fab8a123ea62918e829f4b008c01383d69f4707bc1cd4f9d85d63cfa256c2df09593aa62e185c51681381622e8ca09697318c50143ab89ee0eaa388cf4718c51b862508e05056e073475445b388c23e721d5cfa70e2231541d585b308ba2d2c4eb89e71402286c1e6837d0dc12d2e38883ab0b663e9c62a8f7d19963e8c5a5899508ba288a5a5c45d1f4e3df46658b4b1446263a5a5c3cd066e1b8460d837d08822d2c4ce46ef879a0cdc1dc86e118360df43598f890ddd3e8e38883ab0b6611747d38c551efa332c550cf251ba626422d9cc55139e265c50589df0b6627e23fbc3cd06fa1c1e20986e1866e0ee41ed839907de1ada2d9c3370b2a1b8460d43ab9cbe1c4462a83ab1f46332c2308fa71efa09342e6831f063a1104223870d0b661c1c50045b39f4e0b041e68fa51d6e0f7408a833501aa2a842d9817d0bc20552383c461139a0cdc72187070fee27f27d3c5130a3624a27d2cb490d1a0df450e4fa388c2273c4fc8977066e3ada1d5c71113ba27941be84e907553e861e68ddc9f3f006401383468fef0f243fb4f9d88ba115c57c4f9b8ab61c1a3fbc58909461fda7a3c5131e8d2d261e68b4892ef144c28d89769f3311cc4a14f978b8e171457d4ac59606107c5624aa18af6129c7804a8d951a2a827cac22f06093e4e4eb8a0b0826279a546c41f15193e4651e841914653e361e587069bdf11546f74e919eb204c262ace9118aa3d7440f8c1f15ed3a467c88e911f193e465798b01081a2af27c7c067003e3c027c6cae108022c527c5c0fd0505067e013801b094a067a7c4cc9514393e1e500840913d53e162d18f529f070ecc7414f8193e61f8c4ce8f77079e38827bfcf67141627d420587e49efb171c2e289fe9ef716542c989929ef311bc4fa4f7793fe11bc4f94f75886e05aa7b9cf730faa102c4e54f738842101c3ec4f6b9ed2280c23789f69ed311d423989ea9ecf3d943ee841113d93d9621184090fb13d8e16081549ec3160462f4f5d8846102420f880a9e0f0b0479e81271e0d3d6e7ad8411084a2b1a7adc80f081a2092783c2c11e7a3c1c09280fc9eb3094c12a8028895b04e40f680690ae212b27abc5c70b8a2cba7aac46f1bd112b616f84ad027208941194f07849a0bac2d58f0705193d4e16f81d09ea31c747138ddc9de30df477849878a26146c4c34f4d8b8e1c74713837d1b993d2e204841f159d38662378e191b990aae21082aa8f0b1284292878514f93d26289851b13091c4623582c10b1217343884f478a3625ca552c47515493b561be8ed49e8304540f6443b9e4232843858dd7087614a2778c4530b8a1c74713831b07e611cc3718b99022a15842ad850d0bd607347784e37879e38da79fc5a7049a2ede1608bb69e7b093417581ec9e6f093417581309d6f171c75b4bb783da04c4092812704fe2eda79ac4751c893cbe27e86c69e5b145c18f4f2b8a3e1b2a712c4731c493c8e16882b29e3f115c22e8b249e3b11cc6264f15815e1542788c47908e62c52787c45d1e1b115c4fc4f0b8b0217142898f309e131f8402888c49e0f09fc0984f05940e114c4fe4f019c0607b411181de94b316045118a5894a311747804a4d94a2114c5264f0388ce125a780c457164d3bf61dc848c955f117422b8aae9df716442c98b1a9def160434e4ef1859604e2777cddf0b6139e602183489c13382473c4ee9832a2302772c46508ba227a343c2d11ba61a1c38584851bae158a439c45d08ca21ca450c45d08ca2282735c45d08ca217a720c46510c11bde72081150ded35562928e791cd629f2354cd5503bd0eae4ee89e9123a277c4f185151dc90c9628e8ed704c20eac1d986a906493b962398ed49dc3147c3544e3f9c7e14aa70bce170da13b7e126815094ab144452a8ba29dbb0f3c57b4ed59cf239ac2944ed18a320c72767c33b174a2dfe5bf86e49d9b0f2c5884df19be23b5a765cdf7174535562538d549d87145c75fc33d0e0d3af6209833b07b5379e2c28de68d2f13b434b4eb1879a3ac275dc515063d3ae608a81cd1c0514a629285970a513ade1e687068dfb0cf437e4b1388f22c4a75ac1951bc13ac619e8e819d021adc1ed4ead88aa116c5934eab81ae1f9a754c2491c0518d6095863502713a960e6868e9d47093439382dd0b4e0a3c13f82848d431a842844e9f835a231a74cc49d0b22378274bc4a10a4a133274ac19511750aae0b482aa9d2716b41444e918806106456347078b0a1c1a747ca1f0a4a285a746c16702c61f72743cea312593a162928a069d07168c0ea4e8187162e8a73fc5910a5539f629185508a5b0cf42898585063e0be4633843f09da0e6c0f78c1486630cc42964cf1878233c2192c0270036) (ReplayFast.packedGroup 6 0xb5e52c8c53022a160c1608961128224c479f82cb08ae0b5a498c479079e160c4db84570896111c3998c4d1d7624c24b0c3cf14b204541608def12c11bde629897b13ba118437b496192c23ba46ee86c709da2dba52cc1f3058211a47104a439f6e1c724a0c4550a0107e67e881f890272b2c51b89411025207657a8a4314b220724a0c4791281296623c83cf12811b864b286e0949b115c2308afc92cb115c23089dc92670b04177812503d91cb619c8b8a8df30bb429c82328dc325ec37c85a30e5a1a1c2d18f570b5216342c182c1149237bc582837d09561c7408a86e08e5b168c49946f98e5a1be434385c712f62594524cebf160d259639686f9058237bc4f346f992ca29241e686f89493171c4bd8ebf13c925964bd82c11d491cb64bd872d12673d5c57e88279f9a2c42396c2c10b0e3f1409281f31f1e1ae237bcfcf13b91ae623486b903a91a1e1e68edc8a0f11ac0d9450188f237a21d5cbb91bb907ce0f983ab140a0eac0f98a0f08ba0eac34388270a2609342b882491d7207cc7a986f70b0227ec49989ef0b1e38942d883cf0b8a1c3438586c50de618946eb8dcd0a0e1404396482788ba209a37bc4090ded24ce2e2897f0a2a2962343ceb903e60eac7658f071d7207cc1d582c10d0e209c2e8845316562c342c784090b621c3438586f31bae1e141598b29059616b45db48279e0e3ae40f983ab0582209c28a897f12ca25bc025858f08123182413cf071d7216042e281f307560b046288b0d1de22c6237bc423104d1a1e7838eb903e60eac37b8a4d08a62ac4595868716191bde7838eb90b8a07cc1d582c114921454499897f12ca25bc23a8409079e1bdc6e94a498b020c74628872f161a2c645548f1d14913b2e1268eca9e0f397c7834c518b023142783ceb903e60eac765c9251eca11747654eb9875607cc75c46b585820b7c2568233024a1ad275acb9b13b1397659388be8d0f102434344ab8b8a115c7a844a9895212aa6f4c3cf063e38b422382cb1e82112a0f9c1f31ece37a20f9c1f3141237a40f9892313da164c72e4de983e637a2360c59901de313436083fa98c30f3c2d886f78e1a1c2c3628dd70dee112a593c511032a2c9a5a5c49f0a223ad20f9cb4b03e63dfa5a5cb4b08a6171c786858305823c1c4948519063e111c22985c7144626744f982b518c2045479e8a1c8e57163c3954f0796963c347aa8f070a22160c7b1851108a6160c7a689f69ec7114c6314f5596963c342c18f631eaa264a7b1c51108a6171c2c18a228e632e6c4e6469185661a443984b4b9ec617a4786858303e624847c3845d0a322d2a7b1cf631cbe280a7b1cf0d03e624847c3845d1d593c3678681f30b06286c7aa89f49e3303bc67f4f0d83e6280234dc4090d35113625c837d0dba389c22645f1879e17c2774c19511f9132e2658694930b146428889848ac7116c2398b491e32158a35ac5370d693b2e2c085c50a2a288c4cc4eb983e62842756c5190b063df4511899496072c0c2934e5d8a223ba45934de983e6282a6efc5a10575319e511899c95b33df420a845b15b12e664958a010a5a286a4aec5190a222572593c5b11607377c5b74ad98b061a722f8c5a101de17c24a0c5a1128117c623785f0928303bc2f846b5847a0c522f8cecb08950aae2d08fbc83e707cc15583ab140907ce15581f31411158616582d68a5b171429641f3855607cc7c28a0d13f227b42c183cf08f237a229ecead16050b5e2cc83cf08f2250471741f385560b040f9853d049a3cfc1658f0d05ae14442c189f91c5a27b216bc5110b8a160c5938b1714a20f3c38e837d1c4e0b5a29ec2ab0b0614440f989bd141a27e44cb89ed1e1a0b4471642d7889e3ae463341f383e604541558f0d0a2217142c1871d0ac227e20f9cf9d093e17142c182ab058207cc29e82491f8604e416589f9132e27b43ee83cf0b4203bc16b453d8b0e3e7416085a315b211ac7b183e3126907ce2c38f9d0b46127c28885c50b060aac1608fc5049214f422889f9132e27b44ef83cd03e514f62e685870582179c29e8e8285570aac75185f107561ad45098e25173227ea57fc45b08a62bfa710cfb11e011ad62c182ab1d4617c42c383ab058238842e18f6b0d6a11ac5d6850f08ba0c7435e8fd90b06170c22e831d0e5e3f6c29484ef13f91ad62e185831d460b0422e897b063a0be435e86b51cba3e047edc5831de13f667c089fe9c43160c2f889f7143a280c7b5800e87eb0fd43724b9993de283c4cc87df079e388435e86c506fa2e6272ec9eb13ba0ffc72e472d8e5a142a296c37d0a5934460838d10809711cc0254fd78b32166c4c9482388e611d44114aa588e62a927eac525128d3f4e24f850a95b3173456c8f009fa311dc3734fc384a60ab47e144cf835a133a719c4531c653b2e79783fa9c332ee428445f19f0a0aae1d582ab141e0aac27c83ab08ba27444fd83b906fa27bc2038e188557117427c83ab12f617c44ea89ff0b06171c4e183b905561f8a2f8c3ab12f617c419c85c50b063b2a2f8c3ab09f227342e2858312f63f441dc833906fa17c27e8c5c50b0625ec38e8e2706fa37344e54ea58b060df42e3871d18ce3ae42b04def86fa0cf460d8def0d6e04541f98ea51c053f3e4fd89eb1f9b0cf47c64f55879e3d527e5ca0f1f930cf475b497b8a2625ea7e2c5cd1e02)) (q (ReplayFast.packedGroup 6 0x2bee20d803f1da62be6044808b0a751ad635a8f9295eb25e4239897495570724555441b8986106a578c2510051235e16882d311ad2bbe11481ba95af2a94549441b883611ac1638acb8a3a29962c48c12892311741dc8490883700fc20d82c70a3a16245328c12958b001c4144ac195e22b02532c03f068e009c03982c708d2053c532823b03760a6c21c8c551586370c6ac8cef021e20ba561c29b11962a8e6c981c51af1299610785510c760792527cf210dda300c38a82cf08e2299422e8a4f09192a0e1e3855094cb2a0c5404a4f8b86163c60182cf1dee0ee42898a648fef144c3fb441b858e1474527851d0b1208940f28027000e2f4a15bc2b708352a6e2358dd10052036c0d94a8d95962b0c5624a6794ce29b2524ca0b140211cc5244a67866e299a530c6271979297e530847914bd104e5468a9b1546104c55b4a8d951a106420a8a9295972bbc585841316752b0e20c841515c51fe616687f895832bcc23c8af8905f208c417847910492ac66378fb2905b20cc237882c95572f2c6c34aa184ae0c9a072c04301c92a7e23485fe818f031c064857e94b3255c0414a4f8a8a083a524ca49149e209c4eb89e71c622802527c9d9140638c44f44a4994161bb4506494195fa2b5c1dc8940944726f44da89bb136e11cc7184961813201cc5dd495d85363e2a4acc5911635253e2958f211df5253616785be92830cdc2098dc892630b442b1482988d2179a413cccd17e52066039821290270b442b547fd858e01cc11f82128837204c55142b7856e100c15b841d0ffd0ade54f84110ff90aae15b82ab08361014566481395561014402473193b210344fb46c18832109440c46b58d6a1064201894e8d6b2564206894c8d3b383c560840d15e90bb61e6845514850ade57b881f081e2b0a155c815080220aa007c00f0556162c0f9846905da173416085e7056e0b742a58314856f0adc0f986b5084e3dec40985b10e1a1c2c36f86bb0d3a127c4ce86c113fd1a767bd87310d3a2e6c4c7469d97361a72409ca1d093e3bbc75a46c18fc60aec4f9469d8faa0aec4e542ed83e60aac00782b70d6a109c21482ed143624ac4fa89d7143e39c419c81151402115c23c88c9032a1132176c00f03e60aac15b8429143627d43f2899f143e28042d083cf06fa115c23c82bb1e5e1122007c2ed0d82003c126897b0d3a07cc37bc4691e251b06176824d001e0aac0f9842712f61a7225cca8f145203bc3fd42ed855625ec00782ed0d6a3df42c181f30582109c25c86c11a661c3436f86c6897327644e6896113950bb62c581f3058211a42e684b905da07cc213869c8d8f127c5cd469d9ef63df42c1869d0a033df428089fe8d3b3dec2d8870d0dbe160c24f869d08ae1cc235fc4571405003e00786bf05551b0662989ff13e6258450e46bf8b1607cc2e6846905820bb63048492801f1b0412682c1055607cc1768429130a160c35f89f51402287c23c89f5001e2802360c2ab03e610a417689c513ea267c3f28a01143e11e41e786c08d7f3aa45978b4112c22c72176c2ed0d6b07cc353c4690929112e6b68d7d0a0a3602176c2ed0ae2074417682ef03e615c415584290efe1ae2176c1f305823e3c49982ed08d21afa176c933058207cc1768ba1077e0f1452742d7893e142215dc47905ad0ade0f98b6b056e159435a42b783e611a416085cd05be0ada155c2bb0896093415589ff0b8e1a9c4f242bb8d8e112c12682490556171424f858308c20cf437b8921122a0f342ca82ba8def14b475646e181de346a363c44b049a0aac4ee84570a2217142c18aa08897112c4f2846112f63f2c4ff444b85821b1c2258def1241112e36382c11bde0aac2258a030b1e3972363c44b05562774288858313d2115c631450188ae1a72225c2ab0972112c28089ff0b8e1a9e22a89290b061464633450189720b046f78921132a16545a588be8897112c25cc5ab05d62eda225c9dd08ae0aac4ae8f970b06288c17c870f1c862eac52042d7879e387a155c2d7055629345cc89e6855707cc16084690b9a09542b482ab1f820abc15bc3150a9a2e82155c1f3058211a42e685ff09f20d141558c530a1e0adc4f9893113c90ade27c83450556314c12682490b06127c15b86f708c20f342258fd7067a0aea225c58313ee268419e8dde856f07cc16084690b9a17fc27c83450556143c12686f708ae12e2155c24d0492160c0f98fc31efa37c415589f313ca267419e84610796168415d849d09de2852155c4f9058211a42e685ff0a1e0934124849f056e118475884610b0627ac4ca833d05550ade24f858313b6264448e89dd139216841be8457079e0ce415b8da10dba1a9c22544b98b06276c4db899113d23f5c714444b9f4612e216bc6e112f60b5c75482c10896293441386871d5237bc524444b9d52160c1608af7161629342808afc85af25ec0f9846905ae3a8c52c811519e225043638455079a2ac419e8a1d1026306c3588e27089611e4414805112012ac61608dee903b0efc24d46c7903a276c4f4847908ae0f3c558844b0d8e13b425c8e9512392ac619c89c8928327744ff89eb067a0f2c2308e8085af25ec2c182c118a60b5c4a08ab108aa3f22558cb0915ea258622b85009283314c5878afb12630cf4498481d9612115c40e493188c23e3216bc2c112f61bdc16b8def13b5) (ReplayFast.packedGroup 6 0x74a0cfc46b05f603dc234845109d214f40cf8c551996199c167883d149e17bc376483d9e9229b45338eb714f5182e049860a85f711a40f941d38116091a07bc51d01ee11a417d40f783a60b1428e858901ee304a3fbc18103c51bb637687f68e23282c5608908885f364c6d381c7119503de38882c500561474487842f0482067407b8212885f31542174833997a36fc1cb8db69043022404b8a8289cb05744ab442f8e2219ec46d87110cf6243c228802b0106255c0ad8439009e1f94217898709ca20f44108fbf106519ee011867a921f0b140f9824117d60c5416e82968e230b1428e85890e22304a3fbc97719411bb637684731e8e3282377c6ef14c6106453546ef882a2972333cccb0cce25dc6318a0a8ccf332c33386ee8e23315401587110a3a0b1413a8ccb08a2314c4c38c5f0fed1c4628e802b058a09d42288711141625dc6658c628e23332c53286ef9e92279c50086ef13ad199e60184730e21112e00c80271cd910be6658a64809f013c66d8109199d09d61208216809f041c0878d02805700ac027827517d6292213ac02b009e162428e8bad029639c414b40f3852e2faa027c02b0b12147416280f3009d074e2c4851d058a03ce2358c12809f00ac162851d026609d4274890f08d2053c0a5804f007e0d1c013880d0a3a2c240e98666809f114428e84e919960c040be84a5094e203402783190cba10bc2258cef1a92364c6ac80f31af1203612086b5841e03de18a80c184460792027c26108a2078c0278c55061a078c130857b19960c0435a855101620f1c04b80950376309c12c8273085e030407b880d1ed61392406c82f168233cc2828de5192a297a35ac30d05960c04577894504560254613842f04b21ad44aa84e48d6b148c2b58940809f332c18083150a8a1974027844b951a1ad45a78f92809f10e4027844b18a6332c406898718be1ca2406cccb14ca282c57d897512be2bd4406490991f624244884a659f4e318a413cb07127211cc4134a5f92ee318a225cd431b0a354467280f3838a03ca192cafb1255013e6b68d690896337c69b804f1af50bee1628a6484eb00ac162851d0b122b14261802b058a14742c48275029e304a13ac4e900560b142c48325121e175c17d824117d60c5425f8275052d0bee28e82fa921f0b14565432589d200ac162851d0b1215d42f3814b05f601cc5f58f6f0a3a13a417d8241062a0b2c1808297087209647538273064a2a3448784e492ab2a3421c890f9ed603da272c90f15c6014441c4325887209042748301064a13947c989410c1a3b824a0c54301ee3c444a08b2489cb10e412083010b7e300c62a80c1105e33cc2828a5f14110bee01e82fa88370a24272828480572554015846b083614742c48b1102c22bf42bc817c962305345624afd807a16244aa802b08d6106c0b08575041217dc24b4a7988d63dd24aac589083600ac28e8955086e11ac0b58a2d8aea179a4aac02b08d6106c0a6843702f523c67888b1108ea2c9240bcf91083e28b2406ce3112a900ae01585cd0a3a1624160882918aa00ac52480730b9a14742c482c110521834015841b1492173428e8589058220a42748afd02fa15ec25284a7085e01d4032880d0052049c15c81fd165a0a6c53c8aab11e120362e682c110520a6c6db8dbf14f220340a786ca901b3564677810f102e203c404880d070e376a57ec02b083629242e6851d0b120b0441484e9085e2bf2585c5bf1806297c5854afd95fa0a6c6ac8a7919de043c3ea4afd840e080c0a18afd0572149c1268293185a29e46d38d93038e23c257ec70b1bae081c10182c102860ae409c824d05960a4c6168e551583369c0e38d929493173428e8589058220a40f9402b949200aa4b9c9730a4a25c2524c469086a1252511c2cf173103066cd8d4319ca36140608d50928b08ac29d47298e522622467cf951ca900ae015803d15fa13a428e82fb8bee3b4c0e9c0af161d00ae5e5802b033f16cc51140bb9f322512015c4e915fa067c05d85b3095e147420d84e915fa067c0be84a700562f2a05dc0af048e025c1a9402b84c2078c5248551016217dc1e3802b012e025417d81bb18aa233c0e9842f0175074e2f7829b1b5e36745558b6f1ae614140e94a498a463154467ca49149e15ac2178ac1119e357c1818da897972bf429eca8d0a7a314c4c38f61143d2ede1678306973324ac7ca88c8833f2bf420d851d033d03de6d18dab01ee36625a7c69d0a2a32825a0ccf5020e34a205dcd651b8e0c0c6d5404f8176013a57ecb4109d20d52343c6871d9a2bf25a0c2c70a3a1624562851d083613a4252817d040e2d3a585ce8514111fde4ec8b3316162cec3fb8b40969f01cc5a748cf866e233a5a7ca770c1a1542484c9090fee23c252fcf8908e614944fe441b8a3a162420d85cd0582197c52f4a2d945a28cc20a8a3895af163c5a786d094bf00fc1918346883713a420d4a218b5a2bc42bf48d7859e2882467cad7059e297a303c8d70c0e233a5b7cd9d1ae607a46d24aab95562f2c6b34aff9eba3d6a52ec41f14b914f657f853c96530a2458dc0cf0afd2c3e57c855095f726c40e78a1a8e532d040e78a8a883700fc20d872915f52c361678e3e960b2c143764af1849e2bc257dc41b1612147457d8550961300fc2fb4b05960a3034583c93d0a4a24fa582cfd51291))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2a37dc467084e1bea3c3c5c70b921e1a3d1c45708ba1e8a319c06500d218ca3ccc46108ae1e623d5c37d0a263864224432188be0c823c4cd530212344a3b1c10719d517b612685ec8e931e243d5876316aa1d225f9c06900ce0bac76f474b8eae1d2c0e7875084af009c012825697bb147c2ff4bd38b8a144c232831c9797172c2f34bbf842a2e9605788aa840f16241034ba3867a243a5ccc33d13cd2d3e2c3858b169e276a5b7c0a7014a30e25b3cedb046d2d3e5df89ec968f230450281951245081e10381a09683162c4ef4b3f82322732594c49d16a120e605388ce905f144473b46ad8b2a1ab2416c82f105a20e2267c59f099d2c9603982169623162c163865e961b06545ff467585e603f2300c2850512057c59480fc84cb00643004231832637820f4c1ad04c9065e0528177006207a40e482310cea065a585c5e10bc6055a583c027003e00641608e9094ff11ac53f4b058b1e295209ecba508323bba09dc3cf16cd04d609e813b02692bf62358160827b04f409a4225844a07924aac59f035a255257dc3ad06ad2bd638881d0826f3224669813719b504d664e8135192d04ee09d8d2c95df065450846799332065448a416f82de0dec33c4ae38226042468d444d88ae1132565c0c701bd2b1616281569543119c5504ac388ce12521b3c3671e892b060168054954310a424a4a89802e2a22152c24b05492a36030805f19252a2601283488443009c0128aa0830f061c11081b8950716940df809302012a061d8832b06b1197632e8b2302f902fe28f80be845308a40df470188de1c0240bc45f17051a4620486908d9b119c40b447d968e38ba08fc47d023e3a243664a7f9ba205aa23dc47b1d8d29f62f281b294e716042328ca09293127c1c583f3129212ca536c2c31de929ae2c0846518bd299e28f8bac94cb07640f94a63831606f23a5c06900ca08343a54a6189c217f252fcc2f06b23f1c01382790379297624480fa94b3043c0848cc88d3f1acc34f4a5185ca0a5a527c51f1c01292616581d09447029402b46818b321a0415947358e6a2eda1e8c45d063902e605c83d107f525de5ee8d1c92e7046415a4265849609924afc46b1c391ba622d84150dd125660b18cfa92ab092c16682648e47144436f86f30e4625264a08193039a083a4a3cc0902f90b5e28882d6928314447e9493b8b962fda487c511174502ee2e180ba9213017c73d48cf86be00cc02a483d8dda07ca11fc5831da108e611f8239013120ce22b82f881c3010c70880e0904f168c0ea822b171d205e21384948fd30e1c6b146ad8d5a14aa357c5370d5d1e4629c825a8e230ba417380988e0f059c22f848e8de3085c10a823903c91bbe0398dd88d7f019c03281568d3b116c378411d814204722f5c2cf0bd519be22a8eb688770b3c4d2442f882210943c84413858a19ba194c2cf0fd107b622e8c50811f0f544ab402b811e0b1c015846b159500ae274808f058e14742c4802b182503de0ac8157018a236a015c0f70536023c16381e700561474099846903da10ec0ce86bf03f62c8c217822d087215141948413151a3e4c377858f161910be1308ed7004a236c217443b858e147421d442f812a29620f6c469087203dc228829b011e0b1c015851d1c16209c0f68213165a10bc34e8f930e2110be21c8a8d085d1a7621c829b19961c1c34e851319411c1e6de8cbd072636da0f6c08f03da382c07b846908720a6c0f3802b026607ec591854518aa0ca66cf8dbd1b2632f46e281790a0a0ca20f6c827011e11a421c80f705360b1c0f3802b0a3a085410b817d165a153c2bd881703da3e4c41941ed907a0b2c0f68147024e1c1a41ec4691615209e04780f7005614742618e1101ca11a421c829b058e079c10a8b2d102e209c7c98d931af207144644827965a38443838082902f10e45468ac28e0f11a421c8133024a0ac47c587f517be1c1c41388170825209e6b98cb50c4e07146c5443b8876112e253844a902f0b4440b47079af229840e28d928d7f084c0f28089012e08945414501967e256221dc215042e08ec0f2419f839e07d2047c43b011e0ff40cf84948877023c21d8a1f1e96283221dc1f301ee1c1c57f808f89d2162428e808f0dda10ec4c380bb143e160435f8c5e887703dc04785890a3a1bb421d8f49138a26c41678a01142e286c1be8d54887703dc04785890a3a1bb421d86d10e2e11fc3858dd70a02209c2c0851b18c6115c4d445018b02146c6318457137510ee2c78581107a14042c0893f127210ec49e483d8b02251c4a189490877144c21d4501859e15ac7d38e870a011bb62e682c110511a4e45d833711710cce230891c811f023c50f81f3130e02ec2c08a5118bd02ee2e485c51511023e27481f301ee023c4e289b1059e288c3498dd7142e286c7478a7c811f07cc07b808f0dda16045578332811f023c05d8b048ddb1b4438b847f0e16375c3768827859e233a376c5810dda25dc5408a73087629fa047c581160a023c167856b12e611cc22b8a5e8e0f271450589b1059e2e643498dd7056627d2376c5810a3638122f6c06700d2380a225c51d0895074e0e9855087330ee422d87070732157c2f646678cce366c65981ef1ae1199e33381e903e232ba333cca503d635b229ec2cf0549023e413893a810b0214047824685f708640f041d3812e) (ReplayFast.packedGroup 6 0x329464380a718fa05e40d481d701ea070c1ce83b118ee32140ba80630cc1075e6528c87014e31f40bc81a918f601847608ef31cd208640eb8099073a3c5a0ebcc7b00d61d540eb8c84843331ec03080a7043e32f20ebc4d9191a14143ab41c3994a321c63e81a901ea30a41d88c4e8347097c5bc4003800631d20bcc17918cd062e62f8c7482f3131c0bc871b190a0e1c7258c8282f30dbc1b58c83098e2a046048c8682a30dac5918c8281a7062c0dd40d189ce2d6a065cc3318ea02cc643800398fe096413b827904da000c63840b7838e029400881a91dce3bcc02c81a312c6096408140918022322202ac0b314bd00460658c7100aa02dc63c8c7f04be32040488179098e09640128017003a06a45ac8b5701a2054463e8011061a321c17e82f5014e17a42d48f5909aa13642bf8c8d01a631cc02f861a82a302940488179098e071c3d38c7b019631c402a825f190209640b9815100be0c040e14151814a05cc11b800b180219da068c21d044631f463d80a5038e1e9a05bc4e102f102460bc8091190e0e8c26c8c8c812300941ce862c8103320446a8c7a80ab01540658c71073a0eb464380a7016e0ec46428063195e260a02ac02506a2032c0a88dfd0c3a020463c805518fa0dbc64380d1014a233c5308c8280ab008c0d4805504360242040c1511bfa187431f8e6906b6068c0eb8c7d010201520ebc0cb06e20dbc1b589630cd2321a0d1c1c7144600140d74151819631c405b80f101a30dc44b14055804a015410d821918f231ec03081511d8a029c3168c8680ab032c63880b7004a00740d48b5916ae026404d8c75021203c44c18dfd00be000430e8c7300aa0344069835b1bf502461d38091191905467798663126d032e06780cd16b22d5c26e80cb012e00941ac4123990a131c54040cb8196033c066802516b22d5c6fd836b06de320c5918c868197054464088d318f2032c066808b0346048c0eb81c718fa31fc31e830d0572091a0ebc1a3024631ec0658c7307620ed46458c85191a111428289068347029c6668c868247382c0658c7300be0e747638ea1016e008c6458c85053a048a0a8c0cb18e6033405b8023059605440eb8ea109460ecc0d18c8a8947032c6398025019a075c75082cb016e008c645838503473214091829f0345075e01280cd019e05440658c7300be075c7638c8b16b22d5c1d084e318ae191a0ebc01d0352026c0538099075e321a0a8c01d0352054404d80a701320eb464341a383be31ea0a8c15102f300945408355087a32141b58a2b190d05460d481510b5a04020a8c4c7191a032c63982cb11a631e406780cd002e008c5ac8b570afe128c0ef8c7b02a205e414f8c910baa075c0f38505190a325c3d381a318ee065464582330bde2a1a64bc025073a0e12648c05f1d9232447b641df83ca2f140ef48d391a6325a14ec29d03c9325e01181b89647382c6044a4781fa31c2273c02715020d54642836b148d10f61b78622874f0e8c1d38c87087a3212001c0a70212000c03c86191dce3a740788009192e01246464079814e2d645ab88cf19060c9c03c4003814e0004001803101e231dc7598b2309ce32f66468c9787463b12644c1a901f9288e0e38a2294bf087c77c46738146044c02a41a9835219cc643809506c60d7c458ccbd191119a64678c82835319cc64381a918ea19cc64380a714be31e464b805f00020024639815b02ba31c46408109116219a264bc673190e029c04a8c970c3f3b1477388cf19060c8c30f4c4f948e3212339ca5f18f219cc640815d199231d46398c8b0146017c1b78c4f0a9e3d1463e8c83038e00cc7574c4f87520e946468c4f190919ce3398ca4989f0cac612467399a631c463a80a302b631cc02f8c8b14be31e40e38543189e32345a0867299a7325c52f8c7919a6071c6524cd394be31e412e8ccd814a3292664c15f198f31d40848c70997b19c46414cb5831e0792659c36d15f532be0848c74994b153c63e4c97992e32240898c74992f025463f85bd06e219c41a88437086a0cb4649c46702c132461d48c8a98df0e8c1d38c87190a0db40974c678a9e321a52fc09516b22d5c63f84e114bd31860c3806118f52c6e0668b1a98bf04245bc478387421e0a62bc36f190d04a614e8133025130e60308ec483530e7c1d18c8503523232617c54519192de60818c7080af029c02b48d384ee31fa403c27118fd1e9e03088d28f1f0964131cc7b03871e9c63941738cc2070c72d817302f231dc0f38c7b04021e3c13182ad1e011966000800b0cb105be638896304b901ee03d830302dd1fe63288098826b04d45bc47f186521fe4403432986521fc2613cd59021a33fa088c10d0222044c6634c1b81463b8a606c7c91096035c48e4c09872e2dde1c38c8480930ed402484e716ed1f1e2c3824105361f1c601c5dd169f153c24b47c78f8e31242c3858b08652d061d484b491c704245ec48458b0e315a420c3fd0bba124c3e343bb814e0eea3e3cb4f0b0e162c3e383ff0812279a3e3c5870f8e2d023f5c3b506b11f1e2018a0a86530ca43f547c59d5621a23dac7b50f8a05a40b288408f8b238c0b188448f6b1f1c3e281670f69235e16888d687f30f3c1fc4bf788ba273a255c51309550f761e5840307b92cc61be8c90826f2cc409b474788ca115c3a3474588ca11843a24b5588d2)) (q (ReplayFast.packedGroup 6 0x3282221c49d099d0ede2c48be48767104437043b184b6151c18a43ab9d06150c24c430d861a1f8a1bfc51f1bfd0c361bf830d13a90e9e2c1849d0a2e37dc5cd43a388ae27fa1cfc49d17350e46003835886ff0e4450e84f914360e7c1c587130da20ff41bf439f89e2285427b8a0f093a0dfc2138e7313c90e4627c8a1b06fe27cc2c9842713ca0ff45d58a1509ee283c24e85b10e1a1b7c739437f89f2286c1e0849308ce11a41c889e510ca27fc50e8bab142a16441bf439189f20f0424989ff08d2219423389e51436163c1bfc5b50fc50de661b88c686b3162c38f43299e762eda186c051118d0bf64f982ed853a286c20887e285b33e9c77b429d89f20a744ea42b389ea283a14ec8c700a21f8a03cc2c300f10a1e6ae81091a3d0a162d582850cea0a2213cc5830b0a2afa136c433078210d2134c269081a1b02134c2690822107455d42699012100c4054263956237d455e881b081e2bca12fc257065d09760d680ef04d1091e1438289044e034a11ecd4d0212342a11bc37d0756142210fc5850db108762ca82198b023cc20fcc5c9049618920e1c2cf1c121b443958717090a070a0ebc4230da1070e23f8bb683730b3c15941b5847a000a0d8c1a1034a147c7b841af88ba3bf20d4c32f06a1068e19e89c88317239c0c5833711dd062e19e88e68313218c4f180d70fc105fe16682d3153905e61b7860c82e70e1c1c885f282df0d8452e8eeb0ce5054617c855d096104a61978354824723c459d40f5882a3bda078c51f0c85032e0fc84b2816b27ec45f8921186e27f2059c55d1bc1029e2c989ea814b009400d80de8123307c048841d08462bca048cc1f162a307c20b8af6811b023441b881f07fe20aa046c08d1cce206a046c41518d102062b7857d050d01e6120831080d72b8c61340598a4205f202bce03026204542b0405385a6092c077841115ad0136201801080433b4c041401187960cf423083da801b0b042e6858b0cbd002e2e3858505d900262bd856d0509001619487f105a20b4c3f94003858a0c52000c0010006008405a800508863212002c3a51915000e0008021011602240d480b3074e321c646839f190a0cac08b40018006000463c88070042022478d4001812231c465780090042026c0058c7d001a0c045b380090042026c0298001000900360048003001a001600480210136022c25a8ec51d5e1864779800500b206c41ad8638801b024463880210136018402f8c7b18e6305c16c400b8012000c0488c710042026c16c8c7f04b20c34005806100be098a005c02118ea02cc643809b011612d475786190066015c45840098006024463880210136022c0e381c518fa31dc63f80b3061a321c63a81090c3e02446388c750212018402f878f0011000e0488c710042026c0458c81001631f40598c8718ea04240018c7904be19340068c768007002c63e80031e4e31dc0188021019602446388c75021202cc643809b1e66061c0c48c7b09be30e477380788017000c00581c9038e020463b817f18f1002e010809b012231c4640800b096a1864001808b009a320c0088c7904be18541bc4011800600440188c7702fe008404481b88023000c010809b001600440d4818b1d5d0136019806a8017000c640809118e2008404480610002002c63d804d18ee0604040806b0c323a2c046861118f1023612f81ae8103008404481c7037231e2035c021013600440d4818b00a50136001809118e232040e4804d18f2097c3a7404d98c2000e640806b18f2000c0318c8500c231ec010808b16b22d5c5968c7f09ae16b41368e570afd000e12c8021013612d4762864b1d66000c0488c710042026c00881a9190e02cc63a8c7d12960c0c0268c730252306a001c021076e000c05a406b84b202446388c810042026c045806b04ba19340e38c7718fa02cc643800d801212d476289830c323bcc00688cf036a18546414009804202cc643809118e2026c030800918f603c46148dfd19061874467406b8122331a02bc36302260162010c081190e03d4035802118f2071c0528057190600cc1af808d0cb2018c091405781ea01ac0108c79038e029419180571d8a018c64280a7098e196405bc35b025d029e0318c85076217f202bc05706a2015c07a806b004231e40e380a5076232140318355098e029c0b98c8080af01ac0108c79038e02046438ee700ae320c1ad8369016d015e019835f00ad02062218c8500c60eb407a806b004231e40e380a5035205443d380a7010105461b784c715f5029e07a806b004231e40e380a5002206a4053837881eb322c035802118f202940e3809101ea05bc64081a907420ea41d28c87191a32141158e6e81eb06a46378c8d19160e841d28c87190a0db473785350e35034626c8a76814f097c5234021814e02f46438021012e29842708c830e362dda053c0bd02a2321a010c0a7190e06a41d68099004213841b7865680d731f46528c8700d631e410d80a789c20342035cca5190e31f40d481d7014e0e8c1cf8c8d190a087c0358098814f31f46178c7d02f203d463d8ca5190e029c0308ec51de624dc12c81d7002206a40e18c8500d6026410e81a31901070e63e817901ea31ec6528c87014e070a0ebc0f518f6329464380a718fa05e41ce83b1076a321464681c38a0a01841bf40f581ea07140e18c7681eb) (ReplayFast.packedGroup 6 0x2a6425c81ad06fa3432405cf7d06422b744768ac71466203c0d680ef12b11a66435887a89ab2a544088adb1592102c34c43a38f7a202c1d189d109de13544da47b59efa23b447588e90f6a210c237881689ab269445c87d51102246c0b48195045e13540cf8ae89103254456e85d515bd0e8e13c83a30f79167e7be8add15a228cc5638adf06fa0f3c2cf480b8b9609e43de82ed13a22a8442b89b5139e160c7be851710150e8e7418543074521ae440886b110621e43dc884306fa03bc0d68d0c9253073c6e749078b16257a154c37d079e0464154844e91df0bb40f948e78a2e144c57246c38d86113a46ac1cf1281234e21b8d58919f28e42088a2e8be304642f848c78dba0e244a048b188be314243fc80f158e28cc0b18f1890fb073c34747e9832a2742086c7d510fa04340848d5f0fd2358243ec875022633f40e48cf890eb349469083871a4521c64388875071a0e1c65b48759b660e5c65c4871997636ec1c98db490cb000c5288318906b0cd40bd483393ae1f5420889ca905f0b340b48bc90969206e58180b8902b1fd40aa41a98afa06a2406c2df0005197e11985710cbd202e7d783208d332b6c564887f15a6059c34c870090131bac26748078ada0752401c34b001d1fce0b183088fe3064c72847e398563c5403e41ed8a3607b23e2c5ab03a20bcc35c46e988c20cf437485590ab62dfc60e464b89462e02315c41d0c55088e0f28225044608ca0cfc19f17fd167e250859e8bab30dc0ca822f033f067c373427984f227222cfc24b0b3e13fc37a8faa84f31ef413c89d1139a0cf428b84610c9617542778ae88f7b2eac27d467586fa19d2325c33d0c870df47d486748c57128c70345d59efa2ca22aac2c3063100467398555002107be325864280e300d40f7817700e218ac2ea47a7963603f23c7c4670869087e1e5821e8eaf145c3774755858a0c623a7c51316d107e61e581f88e3f35fc0e28d988e37119c5e5471986963b4a37ec40517c51bc66888ce88ddf171c41946e98a2e2b62370c51716511b6628b82188d830fa407246a58b4a054a34fc5131ec115de11185768d2f2cb435246898bf22e3a25bc49d096d05ee235817a8d03118c06b83dc818f162c06383e707e919d6487866f8e320b5a331cf6b0cc627e20cfc477033d0bfe0ea82fe89a301740318c9881230afc098408d8122023216ac2d5053e1a247448120896f0e2c1f884b7038a1342335c3c50aa119a62e185c91515198e506847913d919865898b348cbf0b7c15e81308cb3232c326c1951259192e57f8ae108162052065c519045e0654065464395fe20ac5668421162918fe4c2897d0a2a2cf21b2c4011c261a7c1b2463d8b0620ba31cc8d714d10c1e16783068c5b071c0c54307860e3cec790461f8f8a27a2073c0250036039a30dc51314e505d60bb81751b0918563f2886701ae279a308c167176d17ce69e8d2b1a7219ac67b432986521b4214ec29d156a22740b188348b6b1ee4438816910f915de2b885690aee15f465a45a191e22cca251c5170945075e0b481d682df00cc0b7459d88b63af22b3c5a71505067e28a819e8277115c09d4561858a1bba007c4af001d06ce23381b2861b159c186455d813a2b0205fc241017d13162d784c484eb147c13a455380ba2a322a3c15b1cc514d605882da873316141cc452d8a3e2032280c5c70aa5139e16186f089c7115429644df8a2e305215dc5990575134e1738fba898b163c2804275858609d2155c269055512b615e84ac891b11545a444498b0228021fac0411c710a0601280ff04fa0a04197430b8616179a1d1c4670852124a186c56d0af615cc0944227844e06fa17ec3231d350a7614e816502d221d214ec7bd100505ce18f866f088e05cc22441d7976e3cec0eb40b9861a282414e8a1b017227cc20485930b621c54238870113fd02e605c89c3061a0bf4504437987ea372a17ec1690fc50bb628f8b1085670b3425a41e98b42127408dc1ad09a103662cf81e881730c3450480b9141e13dc4ea83b901b2287405c8a0f09ea286c1868a0909ee275420f83a3192a385a06cc0b9141e13a450a80d909ea30ec50d899d118e1644295870b0cfa096c16582df03d226ba06cc0b9141e13a450a89f30b3a0bb429180d91436390c38983f109a62e7c74f899c81b30acc05cc2fd0b060e8c1868a0901b2286c4f980b9143a11d408d89290a32318a05cc0d914362eac50a8e430e1a1b7c24e8b9f133a27cc2c9858301720de449440b9817229b40fc82df135d03664f9830d1412036443287e309de28542468f85143a11d472286d709fa02e471e448d89de285462c83a309f20e9c4ea40d9861a28247bb80d913e50fee2988c3a8237046c147c2cb14d903660998301061a282417680d905960a7450d811b0b960b7c62c828f0a1e3e9c588803913c90a3e1868a090746314208dc72b1439041607784de81b30b141868a0914da0c4c0f989af020a0a3c4ce87e301de0362082c30d05da29b40f98c590746286c2c982d881b3137c5c78a1c81730f3c4ff40398796164c20a845b0b621ba4386870b0e2a1acc35d847107ba2f8c1fd80b9091a00e408280d90156131408d44df85a6092c34044d5986e1a5c79c441782d2105c5f644b584962d8a0d9c429036512c622c81191485126e234849a8947118437e44858b02))) (q (q (ReplayFast.packedGroup 6 0x16c438680f50be203d402985c50612278415d897b144e11544fd42bb8b2a16c438586bb0cfa27bc28f82c70eea1f7c47789fb05763eb45098a0516aa15a42b289330d710c2607a80530b2a16c4385867d0e1e16044f788ef110625ec47640f580a603d418485110b8a204c7b043098b2a16c438686df17fe14442e2858b0d02119c3f98f2b18423d8422c83090feb1f0c0ca87c8861316542d8871708fe058c18481c9117d1fce2ca85b10e1a1c2c33e85810b9f2f4c2e746818b2a16c438b847f0b5e0a644748cd10fe61a046108b4708be3d823f9c7d90fba22c43db468191d21a0442d88bd03921fca340c0ef19fe03fc3fa85f9019a2f146ad89a908de26aa07ac0530b2a16c4385867d0e1a1a14340892901ea21140078872908b16c438985af05320b1c28f884504da001c1a587c71cfa09e207ac5950b621c3449485110b8a16bc21986e90fba03d43eb49298946276a374c5af05320eca340c5950b621c34029870b0cfa1a143408855001e1ba4439c8eb0566245c59388b490ab0b1c40ac51f07211a0602985950b621c3436f8bff0e2e11fc385867d0d0a1a0400786e9168e23ac1598169122e3ce445a46818a2217147b085950b6211ac2d78299058e1aac40a88550d0211743ee48558e16375c4f689f71ed23132340c0ef17520bb2029c9bf0b2a16c4386892913721acc02988550fa61a044db40538b2a16c438686df125e162c43984671e5616542d889b90e1619f438983f1116e1f4c4d181e900a612d44e08b8d138d21ce49488730a2224d62e28f60925316542d8870d0dbe24a44974845908a312c1a5492f937e2ffc48cc8b7032a2462494c595125226fc28f82c70b621c343598391137201344db4929937e16542e28511155e0862484c24b134517c65e98860804304043fa8f29010e00821d9c3b31e5217c2474ce8d11d123be3ef82b3135923b637789fa8dd3003c43f46ab8b960bb22e7c85b10aa1edc15988528aef173447743e7882a1ba2054c557015103261f380c889a3017c26842ad855a15da296c5c50d5505462c1815088fb170c23e40f588b603d21ccc337073108de161852c8167144c11b40a98b9e02ca03dc0a900f51eae22b87aa89bf118426f48159e522052475c7c9180e1f42474cc6d10bd0d6628f835891bb1e8c7b048d781763d82468c4590439225e2328457112d205e2328816919f109c353489d88c2278a445c457117d12c61e78479096121ee230887a91131194230888a910f0ebc17f48838b16147c2e686ed11dd167e712859e8107010404148818b2a164452b487f817226e44d3891f180e264a2a0c2e90006150412d48038b22200a43dc465111121be29280b890d7294c20a8a4090b314742c48e1c908711742308a3c86230a5c188481788ba2272409c46108ca2162408c7df082227ba405c24b1251200e2c9859514951fee120880c8c6318c410747ed8e2225123dac93b00551d5e28d851312a51cae22b89cc8c0f181c46545038b1e140a37cc49b1612104a2afc55f07b51a662e485c5127d1a2616383b68ae7164c2c889f08adb1fac0ea4539815e18da10dcb2d043500f601e804102b10bc617885390c51032606480e4848f15b42bd85730af2162412380c301fa024c0af86888d23022416d421b8376086c1074137978604da344c4a703760022330c513017118e60b384908c63084410945f199de043c6ac45b58b560bcc0e842cd8b9a200a069c5c90599020604080d28b3f1984590453d877a0f0c04c441d821234621efcbd30dde221a1d4c97b06390e8e1d187d70822276a1d1c403083a1f6201cc47500710b4e2e18e48859b17145424137818604da152c2e3013103b64eb80ed131e0b3441986d10e1a1a141d189a505a62cfc15243a390de1ee40298878859b263c076810d15ce22142ca8f7d0a2e119410c42798a222522076c0ed065226943ea8053139503b6076810d147628d43f68a370b1e0b3416588cf04f10b36536892f1696234213cc72b145e11e4518411f839a02fa076c10d02fe263c19489a501da0b340f7813304f2075c4e740ed931e2694086817f065203b43fd8053151d03b609983a31066120c12585811ba618c44098279169a1c3438783a900a603b4342853d0eae047a1d1c81100a62b22194c10d13b10b365498691151d09e61258dd30c62204c1948b4d0e1a1c5c1d4868508fe14f413c8efe852311cc5f44279815224220bfc279145209e40bf8a5a84f318e416688d7147504361488b9f0f7a0a447c2810d0f7a37c44e881a1074504363de82790522172c2da8df10b16293c12085a30b3e09d405f84d303ca32d400c802304ca0f7c45580ff016204322cfc2790f7a0a442da851f0b960b0c1ac84ef13a226942c185170b3e37c42c58a4f08a230b461880ff0d32263c4e589cd0faa3dcc2f8418f831e078a2dac5cb04f20bb43de81a10b6a2742086c10d117116d66f885cb05da0e8e344891b1172263c4e589cd0faa02e40ca80ef06fa341a148c3a31cbe0a4226ace0d051912e62c18b50852312e41d187bd0b4609e42e581a1126a0ff4214868911de274448d8517136a160c14887b5032a352c2da816710fd12e63de83a309720bbc5c744b98f7a168c1d186f904f213bc0df858b1e5637c447384670b960bb40808b8f059613542c1869910162a4454b88dd1452) (ReplayFast.packedGroup 6 0x7b616e8314832f0c042d784350cce30346748cdf032e339208dc46502361094208887881eb0b1407a40ed901a134c13480ed0b5e03d416082c7131624544cb89930b9207b2269c26900a616bc225887f048202fc26987e281db09a42d780ed058e03d43fd805301da222622582368ff709a407680530ff6220a076c26900a603b416285af01e903b6406826903e616547d38c5901d9220e2d787e2901b09a42d7885d058a014a269c4d3101a079243fc4e90b5e09a402982c510ba16cc7d380b90b8a1d8a42ec51d0b122d543f1426990fe217427b826890ff217440980b90a2621da1d8c3c5077e0ec243dcf7b043121de2c085270e1a3df418e48739efa086242ec4f709d22172435c9eb0232216a42ec85d061a1ab242ec33f06a921364e9841f140d099e38786ef0e1a17145e982670639211627b8afe8793059c1e4455f8abe0c72348c4651ce9135626a8bc489cf139c34881e48fc713dc015407d80fa2be43f14843930e3d823e0c0510f8120de2c785c3043220ae28b882a9063102c79a482b8a3622ba405c54b0ccd132e1be8a7a83eb07d42658f949013231c5ff48059866000a156c51f055919fe18e867f12a91d8e7b0876304312006232845711311ffe0ca86ca816704641e780b28e47127c39188088f9f17e453646e1867a1b8229ec2e705d214f477047378a2a202a09acbdf026a1cda381c1590e0605522fdc5830bf51f2e00981a7046504b6096815d03a11efe52c8cd5020e33f215dc2bb0b2221ea15dc5811dee16c444484610e1a1c3c15d47bb820e00023dbc5170f6d1ee62ac86ca8ec716442ca886a8e0700fc38146f18de21d8c0b4889e8f6f146c4bf476d8b062ca23b1c8050de221da3a0c4611d851ba637487be8e7b03fc5ef470382b23b4c04389568df72efc10746f182ca058c55b46e9906e059c40246cb8b06393a358c5c70b9229ea2d0cf4f1655048e47881230b4211bc58f46ad8a3a05f2340c7631a2519d64858d248c2711ac1a244218a3a129c0be43b18e220ec20f7c1ef15fe108225ac5b10c2612d2337cbe11b1207246b446338c66071c378463399c6041c68746258cde2ffa210c6250842101c4154625906e103c58a45f194ee3a0a2e7c3830d6112a64158b1502ca223a251c0971db112461f1857e86cb0cdc1b2442f885e1d04206873c8807100c22b846511363a5c44a442388ae1f6a12ec46504b9102623284571099100e22b80a687bf20c42548a208793107c2488e151ba90546295870d0e1e1b7c0a8421d8b9208721d9c4030c9501a6034806504290e462508525099d0aee28983de856f147c5b942ad8c66090c5928098853315c411282ad04650a562f285e3128d099e22e889284bb115c42e40ed8b66086202cc5c50b02394a029c0b900a601643e7405380a60164208899280b301641d1805280b303b402c85950b0214ac38787db1f4e1bba076c053084a16bc41986cd01d9042e19e867480b3016408585950b0214ac1d9870c82ff10343ec411b8f7610343dc410b80a6109420880590b5e042c27b8832821717144f7851110b623444f540ed9ece014a02cc0530b5e0a5402c83a30b2a16bc7b380ed0be21f7a076c52b0e1a1b141fe8a55066a05ec0748f290fb20f4c3ed826102760df41fb8d1680b3014c1d18053084a10442ca811b0a561c2c33e82c707fa162c07685211ece2d54441805902fe1ab408582670496269202cc76d06821bec5b880dd0af229fc0ce805881db014c21285af1ece220c36680ec823716bc029811b05320adc2d7829504ba162c355834b05ee0014621429980a616bc44182b684bb200420487fe8237014c2d782b700a6108c20885af02362a9c23582c70d9a1ed208dc25d1212014c21284110b2a16bc076811b00a6108c2088aa684bb014c2d782b70b9a014c21184110b160d2c553411b955214ac38685c50b02127c52a8625066a046a029c0b900a61f3c12e8053053222cc27b82b380a2263a14cc5270e1a1b7c459867917fe266212ec05304ba149c386858117a6214212ec5130b5e014c12e86e90be2210c49a425d80a609744cc85270e1a128c4c8425d80a6097428f85270e2a11c416383910d56265c4d081690e06265212ec0531319046e1e48b7080a7046c02985950b621c342c0868104ba0ecc2ca85b10e1a0a642c08bd300a2215a14cc5c5115220fc28a821d08b222fa12ec25d0b2a16c438685af0532160415982bb07672f4c3db42bb8b2a16c4386858117a616bc21a83b310b50ace28e85890b2a16c4385867d0e1a160423386cb0b9d09762d7829904ba23a4469425d8b5e0a642d7843713720ecc3e9411b80a60aec2c4851d0dda1ba427b84e90b2a16c4385867d0e260fc4386868504ba211408d8c0711d601444d2411b82361f2c49e82b312cd046e250811a908b0aec02985890a3a1bb437484e904ba16542d8870d0d0a22a460388b48eeb30cc114855084bb16542d8870b0cfa1c3434288b70fa6268c43f89c104960972374c589000e0d2a15dc5950b621c3434280530a3a162415d883d0eea23ac28e8589107a16542d8870d0d0a16bc27b887f086e1ba2367c0dd01b61b3a3f9c4f7086d1dd62e28513155e3d82340c4f700a517c616380f588d603d215dc5af00a60aec22885c50a26289a184c1ad13810aee16380f589ee1ed2029c5950b02)) (q (ReplayFast.packedGroup 6 0x1fe29b81b480fb056406284e4806300c45cf8001006201fc2d781750a3e09045a9856100fa0ba417386af0ff214f42d484fa82eb05d4000807f03e631644bd8f0f10f505d6018807f16d60b141d88ba080ff00c45cf807f02e905de16f8a6c82eb00c45cf8031000205dc0ba81991cd6065c41588b5043a22ca0ccc97b017217140cc88c1107e22c445e419985be02e425681150542200c5a58923123e1a6c4904175832e05d401888b503360a840cc419b9166165416588bd0f86104425a419982ee065c01888c5093a22cc2ca8175116a22a4000882b04b6066405c85230b62073c4b541979ef605dc0cb80b8833300042d783a30d9a13ea0cbc5810a562d2c3868bd3109505d62d78175006105de0188b9f02ed063e1e787aa82ef16bc000803102ea24947208861017226644d681cf049627bc15489fa82eb0af416f8b9f052e0c4a026c3fd106900e63458b0a806300e40268001142605d40188a0d07ce046c4f4403182ea000402685af0586147c120803117d629b414b82e105c60ab427d8533077e15420bac03910d211940008a130a2e04d66298d2f0431038614b87548073013401c80b91e421c3437986df0e260b0c28f8241017e09e40e685250d1e1b1c1be89cd09e227f201cc04d0072038408dc00705d9038600088610c3602e201cc0010602278407081330236281401c89ee8237038400088c30062274402887de81c300044f084611e421c343598bb507ba27ba03fc5af01e50136000811b00fe1edc465864d009a283422e80a981521ee410c404d80fe046c02687e701c20e2c38981350d9a276209ac4251a610386465864d01832ffc05c404d919627a4496833d17161b94220804d13ed01fe070811b00fe04d428c8f210e1a170c2c080f5018104d608d80e11e421c3436f81350d9a03b607688b8826b01fc07acf210e1a1b7c58680b880ff3c8438785c30b02145c03f8b5f124501fe790870d0dbe01fc467891b01db1b1c05c40e18236000407080f51e421c3436f8519032a03b461b85c3047e13c444e411b8002046c509412d98563c0a08dc001124a146c242845713f503d6790870d0dbe03d445d8ba3017103d647b8461106d03b636f80ed097501fe28b807e81db1cb40d140e18a2e0ccc24240c187a22302042c41f035d01fe204848480fb0b14188403187822e8200ec38504ae0cc2004c46108320cdc07a400189d213dc0768085003a01f400085af0012172c1768c550b960bb422582c703ce14742d58259095e086c21c829b154605dc6bc8d930062088c0ba8d9f03320d3c73040098a3a007403e81f301823164725817d00121e8c3ad81970eb601fa060c01d00fa07cc2d78c550b663e9c62c8f60810b030403e401d89ee038407685b50b5601f400e842f0d71007603e80e101da16bc00085270e1a1a1417885890a3a1bb423485cb0d1216d414d87c5003e007404281bb050a2574555824905961d443a582a281c3220c03ec0e100fa2112070c6610002063c03ec0ed0002038408d851d0b5616242d785b50e3601f41a18e5f025a0a6c0cd801d00ca037c07e813483370cfc1a185ab0ca216d423382f10132066c1e283e10925066e2d585cb0b122bc425e857e832f08642c8884c831f160429382670b5e205c14e8f6105362f6a08dc18f09ee1cc427b818f0cc2046c242418f89ee000426285b10e2a11c40cd81971142063c62982190a260e5455c88a7180a2ce20c7c4c50b621c54238818f11421c4c1f68f0b15da372c59c4197833613dc0cb8661017629ac44287c11091065e0cd80e108ce16247958987098a16c438983f118a6065c10c407d853601f20cdc661090a13142d8871307e2119426280b91d2e218a0cbc403112d063e58b8aad159e18e444841778b560afc17586971e6d03d62c080f50e1a16c42ab8f9a81eb1acc2af40e1902619847be85730431028604b8682801315e43678afc800313dc0008aff000200241fe8ac2801316bc155800181da0024050800080130024060c5af0055002627480010482000407680a100021474076858901c2030407a8451000e0c2c00440f59f4e235a004c00101da0384725800881c314742c4830f18a6001c2f3845105b2163c42140c185ba1c9c738827f1c1a0a0a004c3130bc605f432e80088143151461d400189d2000203fc78711b900a62d681e1031e025c0d440018b5e000407a80ed00522e7c02385210586085c11b8019084222ac29a8b0e80fb1ab41238294805303b45cf851d005203b413480a10b5e01f403f40a183c2004c410407f886e1314333807e805303b40008467005230ec2a184968053147400084670b122eb4014407f817610247d3821880533e9c26280bb04ba0862000c00101da16bc5cf802a800303b40148000806b0b740604029808e2222000c0ed04d214742d7802901da10e4180844b03c600d40008c3b00fe006c6124035860201f4000c0e3095e199c606800119be3394674803502ee028411a86770992066a023c2dd14d900a62d781ed0a3a0384076817d094e09a401482c30d6900a607080ed02fa129c13481e301c600a400b807f032d00a607080ed04d22e7c071817d094a129c03e804700521d143ad8e090e9103862d780e103db0b1442e40e18a3a3e7c07680e10586083c0f684e681c32e5c0708f9f01da065c0f18269857a) (ReplayFast.packedGroup 6 0x2ac0098ca9013600ec38c40138026363402180ab174237b427482fc8027027405580370266120c03b83971b2235340b6809f0c9e3b9c2ae835b0a9e004c6c340ab83d604cc05581dd06b601dc0728ca90a9e361c0af85c081cb07ac055803b119a18146078c11041502ae6ca80ab01e2342c061816f01ca3632078c0f11b260fdc0a68d9082df03c46c98d911b2a35340b78133028505362438077104903c66c880f103d5050e04d83970c6e32a2078c1fd1b1a02ac04d8c11072e32a40a68143029e03c421941fd86e607720f5c0ab01c503c607885fe83bb077405582631b25077621880ab80ee07746c880ab1b2607f41b1880f03ba364405581eb1b2507f60ee8d9106d636341c381f19c16363a0f5c4871b2902ae0ee8d9107d2363404d8397195218dc6a68133015601dc41c861d06f605b42458d9483bb026c0bc407780ee3532009c1e703d607c46c180131acd057e0f381eb03e2360c1008d6682431dec125411386fe0682049c3a11b2901de0878113047a33846c980c300ee03fc07e8285012a17f454083571b1a363c1b6807b870e364203bc1131b26043c670823d018601dc65486c11b1a0e4c6c78371025d01de0878ce1047a028c1898f2902b634ec0af8d8b012600ec0328d9501860964126824f15e2037c099807b1b060a7c03b8a6f088a0cac6c74077853e017c03b829f00be048416a8ea108f501ee6c581dd03ce07f41018d87062e2aac181807b11c211bc46f4313847a033407e40c586e6120204dc35d1b2a363c0318d4d0136364418980c486bb022c76b431381363644045835b0626364c1ae8f431b190c4e04583130ce23632189c09b06be364204dc09b0a86365a04dc0b11952026c6c983671b1a0dd409782878726363a04dc3671b1a02c4654802d00ba353404d83610ce618645a08d948427260433d83d683b30764109407f8a8201fa0fac2cf03e909fe3ab8f2484fb0d6c725835515f6009407f867484f70f3c18941db803219120dbc8c915de24aa0cdc1db03e5065e1e78479032d058639a81b882a3064c0184145849a024208ec2eb046503b62c189d081b714ac790859115d502ee21d89b4810f24644df404d870a16b4026407188d6141c0bd83d50e050136026885500e20cd4787851702a101c602682c70a3e01c4235858b145a0582026c4af12f601c404380b90b8a013422b8310809b05440268f60810f12bc4bd80710b5e13c4043833509760e2c389819b0a4d021e0bd83fd103501c61c2825908d6162c25781330b5e036c04385d9058e0b041628145029a25ec0d0829b036e13c401480711ad6328c69a8d4b0176120c3208d05051618bc3058d73023a35ba05dc5af03de206a038c58b070a16bc14d84f1005212bc48c87f501762d1c0b48725193a34b46a7809d00e102ee48c87f5070a12bc0d084f10b5e0a6c4bd80ed054202ec32c827b0afa05ac1fe827d12ba0f443058aaa84fb0e1413e84db0f120a1c2f7897684f7162c14284d709221252076c7f5070a162c165862f00d60ff41f1852711b21c3411686df01da15fc26b828481db12bc0d0838504f62aac0764087810e06de25780dd09e20c8c1a44087870a11ac25785af010e05ac2ba81b700620bb40d041b788d605ac1e9857501ba162c14d82bd036e1afc54d408789e2037425783e30b160e141d885af0772036c13f83bf0112021c2708c2312b90f464458f60877f0ec425783e30772162c23585af0536001c30480dd1c1629e41a58ed310e10ee601881a1048e10f477043b18b5e0ec213fc5cd0bda09fa1d8c3e30b16001c1d884f114f10ec6414853f17410e16070805285c70b8c4bc870112e90446088859f163108060d084f700270e1423486030342162428e802b0f6a1bb4100801304b50e562c78218870b07cc3fb42af855e22b20c1cfa5030504462cf85a0809f0444027432f865e15b21bcc405081623d214ec0ff1f72005c012829c83eb08bc0fa433186620e121b2c0890c750d3e2dd81288453089c1148e2a868733640838d0084a329dc0ea424584a2091215ec56f0579074e57d835714ee074a199c3b906c9067629084a7033a05f218cc0a50cc90c4e23787aa850b16b41424311917e065449040818b4e161c0408282861f207c580816511190c2e19882608303391445240358426085c0c0803485c725e43e68165109d0b662f18318857b15e42be86008553160c23086e085470ce41bc839e853b0d240b8429987961004767429587721a72142ce930186106a13fc24d07bd09a60ed8b0684cf024c04a853a824f049c701424b87ea091e0138de281c316bc123824101c20782123c4af046f068401842358a321ffa111c5af09f5087614b807884371b7c06041e18a2e07820f6ce6b043107860da819304ba02a20dac1e10002390400081e1036a198424289ef0b2608642e48a131cbe26b20c7c479031d078e28880b883c307840da81e305d6086c22b8517014e18a444b81ed0a56148c24f838f0d41086e0f18517036a078417580b90b8a0864150857283c709740f141ed912e029c52a41e38a2e04d6242813483c302e462c825d0a2e160410c855b0b26269c4f5886b095506d6018805282a316040a885590aae2d420d4c5c90d95066e419840d084a1f620c6c18d053106662e58906832f171c329417588b21b0a062c0ab0f05)))) (q (q (q (ReplayFast.packedGroup 6 0x30b40e080be80f301e41138012801302e40fa89cf03fa282c28980d90012277a06cc151140e03640fe8a0b01720544503804d03c107f60a884ef140d07d60a884f1140d05460f88a0b00a6198405584c703e20544505894f0e1a1bcc50689bd01721284292850b129a16fc0e689ab028b0b2c0a2415182a207c627c89cf118207b6028804282a3282c2c0859102a216cc295870d017207ae2e285130639073e2898b5c833f0bcc121415181561aac42f8a0b0b0239fc3868bd3017103662748a048157036450380ab09de282a06cc0ab141613d405c8a05168e036472881511355036649181cf095e12840558a0b11822d1c61b85d510121b744de85230a4a19f41c18a0d01b230ec4cb40f5986e1c841c840ab924602e428a85c5015603d4503859103d902ae491851b01ea281c0cf81eb08a202ac2e580f5140e164449180b903e6128429589ab0e1a1c5c0e786f308fe142c2918859137a014c31482cb1f2a23020f5c0f5140e164443940ab941a170c07a8a070b22248c0f580ab140a14640f640ab89ee02aa0f5c9230b5e146c07a8a070fc6067e0f88a0481eb13a4502838509d2281449188c1168e03d41fd82a1137a0bac11789ab033e02e207ac4e91182248c50280f5141905460f98e6a8157248c506858f0b8616bc2c0802b10be1de4055407f94161dc405c815105ca30ec1fd8523140e07ac19e89df00fe06d40c9862506fa27e203fc07f0331054605c849f0a2e282c0a88a0c83e32d1c74c41eb8a2e2ebc50541e19cd61fc40da41dd8eea004a0ecc2bf0476076206cc4cf17a203620d7c33b096d06ae30a81e1176904ee500813b13e904662158043084e04640d581af0aee1ac450589f508a605a418e89c50d7a3eb45cf899e835f04640d5842b084e15dc35883fd141638cc4fa41ab8856280208cc42b140210ac2138043023206ac1fe8a0b13ea11bc38086d50d8a04ea0d5c6f103032e7c0794119885628042158427008604643788a0b1dca0ff42e38f791705046621584271dca010c1fe8119095a3d5c08a831d0daa060450081dd079e12aa08cc42b084e3b9402183fd0d620c7438e86bd0daa389c1c481af09e2285c08c8181963a2cdc597846f030104662158043084e06ac2918c3b1402077408c8a0a83bb10ac4fa41199f5a0ad44368119144906be17189688303060459b41ab8942142c28481cf099505fe24f85fa82fb088473c4071858a05ec03886f903e5010e02187df007e00ec0d587e4808702dc3ee845d09ea1f9427b87d51baa1c3c2c080b90b8a144c17c403f82fa010c3ee80b70fbe00ec01f87e480871f9c3ea80430fbe05fc27a87e482ff1f540bf803b0fbe02dc3ee86d10e2a11c441181ae82fb13e43f2803b09ee1f7a08fc7dd0087117425785c3023e1f7c01d84ef0fc900fe27c84ef0fc21f7c0be87e70fb216643ea839f0dba0e0c74b80b8807716bc01d87e103ba00fc02187e683bb16bc1c2803b0fc202e424f851107f61f9c0a8c151193505f60be81dd0faa13e40ee87d50fca399419e86cd0fad07761cf838b0e2607740d5c1ab0171077673f87e4835713e43ea83390c861f6a08fc3a70fc1010e2988042807f1f9401d87e10172127c790870d0dbe13c45cd87d4807702e424f85110fca0e1408f87d31cfe1c3438586f31bae00fc3f381ab0a4a00ea01fc0b9093e14442c88de10326024c01f81b5067a1aac3eb411f8fca164405c849f0a220e146f08e7f03261c34379811f0fce30ec291850b039a1c9c3e888d5017e1f2208fc7e51cfe1c3437980b9093e14442c88de1032606ac292811f0a1506ae3f2858f0f9214642e18423043105f627787e0827704ec05c416f8bf20c520b6c4f50fc5057e2e882ba829b397c0298143979a0b7c2a2825a816f050c2a780b68287047427b84e90a3a2bec2a8411d89ee034207dc26f01fd03c628a848481d3093426a40e78172149450f40e5839e07d2067c4a502f902de27a84f709321e3c24b40ab88ca146c17c40a3809a06d204fc679116502763fa87de813716144c8409394aa02e203dc16714922ef203bc1ad0025010e32d8052807f14ac38686f30172127c2888a5500a616ac2e287c9047e00fc29180430a1a073c08e87d0808702e452a852b0e1a1f242e2838f047d00fe24f8511071e142201dc503129a142c16587d1039a051201bc28b01fa033c0b8403386d6392a017c7eb04ae3f1a016ccdd0392339a009cd4d0066364401b8ca900ee363404d82db007e3b4c16380130076363c6088323005a0d2423583b6802700cc6c8803b1b1e2e541ad8033006e32a46ca8d910916004c670809b06d2364c021802e80ef00ec6c7807b006700cc1b683671b1a00ec6c78077072632a203bc09b181e3044311801b119a18344558ab3105100ce01d8d8f06ce36346ca83a500c600cc6c9402f805e19cc77580fa808704cc16d403386c2028c72c803280770ddc0f840379b2201dc01b855d0c420e046ca85d31a9900de6c880b7071a363a016c38d068e00fc6544013802600b46c680370286364201bc3ad00760d440168037002602ac19680e901cd00ee1e080aa806700cc339402d805a0d9c6c8402d807632a401680371b2602ac241807701260eea01bc037008606ac6c64043807632a41438037025d00ee04d80130c6d00de0558013084e038a009cc11181e) (ReplayFast.packedGroup 6 0x1c22005c00b026e311c02f806300c205ec0be8b11040a37c46a0417d8b661da43b7805f00c6171c3468583088e3cb20bdc4f50ee5002e09b8c4705da05bc27a800b0a26145c3d8400b801616cc02f806300ba05ec3d089df0d1a0cf4382417b8b06018c02e817b0f2e0cf41cd83ef188105ee02f806300ba1b8c36483ef07e60e6c37f833d0f39002e02f87ad0f4a1e6c239800a82df30fc2d9805f00c61ea43cf85850d1a389c38e85130f6505962898500826f052c09b40cb88d2032c09bc0070e11032e06b87670eb2017405b877309de1ddc24e80cb0e99035e09b877d01ae0b1400386a3153d035e3be802107fa0594021874301ae1b6c3b74165826e1df401084290ed10406231805f00ba04020a0cde70d1904de3be81f109ea117403180611c8e02e2080c1b3028103d603c845d1ece146443b40ef85c20a9206ecbd5068503367b8821680d317840d28068818f2f7c02140bf8c2a335a038c6f10dd1011613481f28073127411a402f813a2ed46068195047500b65c38b890bcd008627784f5005a161c27c8007004203341a7402181ea00bc27c8263004238ec0218039185a30c411088db0c6500e602181db01ea00bc13180211c7602fc0388d0901de0aca017c4ef008a00bc063866d02f60374162865514fe38ec0c4819101ea066c022802f018e19b40bd80dd058a195453f8e3b031206442ba890707a615bc0d381ff040a0c542b680388193001c48340c789de00ca022c02f08d6011406384c302d5031e022802f0aea13044834045805e0684022866d0aea0bb2022c02d0ef6091c0d0802f058a11ac2c38045034a06142dd8007018e08240ac402f89ea38ec017804309f216dc14e804e805f010c064802f1c7604dc0b88fb9020104de71d8f29005e040607a81db1c7601e4331840b1a4e03bc42881651ac9032601780f50042076c71d80c90202010c03c866308161c7a080cc331e6613ac2798264819300b409b81010b7613bc71d80070b0e298c064824e826f38ec7dc8f2914fa05ba080c0210cde03d40ed81e903e100be71d85870b463a0c7a985cb0ca2136401740f595861a9c01680f51dda125424c85e50a9e0c5207ac0e3049d01c602887e9123500860ed80430042103c27c88b88043040403882c301ea00840be824e80e338ec010807101ea040409b824f809e010a09bcfb901fe04dc5cb8170820338ec0ed80431e520084052827d01de13e407a80431a06059403881f108ce20741a840f5804220fa038c043004208ec07181db1c7601c4459883f01de333c07f80f5020105f671d80ff049e04da07ac137002e2d0a038c04303b6101445d40218086076c010840f117201c437b837880e3076c0218021081607c40ed846b008600842078f131171008627a8285004213e41a2402184ae38ec0108bb305da161c2358071005a38ec2dd84f901ea05f2142c2571c7600845d982c50b0e3484142846b0cda15bc2be830b0c1221d2142c4f90315008607f87cf004109f671d88b28043005c01042579c76076c02180ef1165069e0d382fb0005076e45e84f903b5093e07f816f002e2e92110c2410341076e0ed8042841b0d54725866483b701444e54189844e201201cc2170072083208fcc250cae3b8207ac2c50b0e1c24304849b03e500b60c484f5005a27bc45e8e3b132637cc4fb811f123e03d405c411f8586090428f80b90a4a1c8a016c4f90d4a38ec01688b311720884021402d89f2062408f86a51c76010c12780790d4e00b403b82b2805b06f40ed802c849f1a9471d8257031238ec03b824e844303bc207827c805b30b4619802c835f30c446d41898d4a06243528f08831313e44e9411f823e1a940d781890d4a047c27c89d3035e278c6f98a19050a1a9c11081f0850b047c35289f0835f13d427c815301aa15bc71d81af02e1047e0a980d50ade38ec08f817109f213d40d7ca890e7a010a08fc1af023e1a9471d8257002606b445d4257844e30cc18b41e98816010a0d7c1af023e37cc4fb825703e2232c1e584f909ea276450981e90b9e167212bc1af1be60f64353861e835f047c0a981af04ae0a14021840501de01dc2b38d1a850b1a9c0d9883e84af06bc353885b0367035c02141af87b216cc0d784f909ea272c4f7833b13de170c28b876c835f07c41ff84751b85047e142815301aa16343528e3b09f213d44c9899b1166263c4cc811f1322095c1e584010676118c1ed81af0d6d047e27a84f902a615bc71d81b302e2047c544873c850b37cc71d89a084af1a9471d899310a2266c35381f1049f13e427a898f0546266205fce3b09de090405f866e8497160c46140a9816e0682051cf67049e02e428885c50746092c10c80a90b2616440c980a313e1093e05b88108497115c4f58411008508fe2d9831a81cb1454072423d8a220e5211dc8bb01ae20fa035c06b0085088619b829483eb146c348413d812a07d207dc5930279033606680fa8417057415742038b8a1cda100c5c7096107f616382ac83eb025c44341e1986204aa06cc4c305b609d203cc0ab001207c450588c100fe265c0708297140a13a450381ad00f101fe0f8800900fe13dc06c8a07001207842918c3b10de28320f0c1f10fba282c06c89cf084a281c2c885b10e1a1bcc06c8a0713f202e40a8c4a10e9d036627481f1001201fe03f8a04817f)) (q (ReplayFast.packedGroup 6 0x425f80150002007c2608198803f005400080370cf6007c2c485cb0306084c5c240379ea6007e00a80b7029a163405185b10e1a00540a385b30b5616a462c80370ec5005600a82e914da08da00ac23700ca2e7c055805501b2074409e82e7002a0264039801f0bc2019c2b04055973e0154051858d01c216c438586bb00f226644fd89ef1f5a010a033c2e7027a072c3fe871080cb02ac00a808501161abc770401f858a01f45624015858a019c00f801500ca01a40ab4085847202ac2d7808480ab02ac5d080ab173e08dc0668b6b00aa022406b81d1027a2bd206bc0ab16d608dc0668055177601d423485cb0aca050401840cd88d20ba45a780028157035c5d580d90bd202ac1ad80b5173e038444080a30b6201e438686c510c203344d640d7975617a4055835b016a028c5cf80e1110206d406b80e10b5e06ac2d8870d0d662d944f040d982ee08da066c97313dd02ae5d58222810b0b1443240379006160405c80ab0a2a128448a8917123e07e448e402b89ea00740428e5f005613a461680b1006d021605b8085003a028c05c8c59019a05942d9869e819b39ac34f4085803a02c427484f5005602142d5814a810b285c6168084806f0a4c02980d8803b00dc00e4085852602bc0094037806e022c27484f706ad00de27484f7006e01ae04a8356806f1484015816d0422076415f84f709d202c401b81fb0c6a00941aa4037816e05e4290855109d200ac261816d057e173427a84f7016e16241338e2308da033421b803700d500760b684f5010a02c400e8867138a26c450f816702c227d2042c0b102da007427484f701e6253c38b847f0e2a11c43858dd7023e26d44e38aa50109047e08f89d90c22215a08fc41f0c7221a40dc885a81e7268c42983c91349033e0b188b680bf18a40cf8550805713dc27a84e901e6017c01585ab04a1017e27b84e90a42017c067835480bf02dc27a80010162017a079c4f709d2392c274819d037a13d40588293000203660098a17015f02bc46440cd89ea0a6c058c0b70a421624161816f09ea13a427b816d0162304c23680d9086e0c6408f40b189d205bc290824101622c3a00cc631044a006445580cc816303cc27b804702de05b412082c3016e14840ba819d06ca02c404581e50c6102c627b80f304820b0c05b8521078e29b4058803482eb05bc0b684c30a6a09d20b7cb9f01e713d407940ab8172249c28a85af015602e42e280a31ec102ae05b80ab0b66117c43181490fc50596355814882c70c244c641598b5613a40a5c4f704a1033e19f80ce829313dc06f851d09d2074a0a3c0df0a3a16a427b81d281bf037c1a084e91c95047614b8b4481bf047428e81470d52037c16f865e81bf02dc28e88070d5a13d40a581d50ade066433d80df0291052e4038c3b09ea147405b814717820564174814b05fd056605b851d178213d4119814b8ade05263f98170828f0b9c3c8410d8b02314c17c400b8016396a06dc00b0c1d024e0a384af021a036c4ec858f012606d4026813e81b712bc08680db0e16375c4ec80b913a614a44e584791399051e0c9821b0e1a00320a0c2090bed04fe19c81a2826f17a405a81ed117d04965f585bd0041032e2148020816b280c05a80cb021a044e27c8a00819713dc4e640b5939a02d427b80ca820302dc4fd40d7816e172c2c584670225032e5cf80e113f502d606589cd016a13dc4fd40b59352172428b84af014e14ac10c870d12ca097436f86ab009a02d2065ce5f00a50226044808b12c102fe7e080e2815f06b44cf405585be096c02a8bcc80e302dc62e40638a2e0802030c513067a1c147d0405f8536038c03880be80bb2ee40e7402390ce01bc495400b8172008c00586ff0dea1c3c006402380c60184011870d0de601743bb80b90942144c286405d89d21dca02dc0e30b162b2a011c00b001b028c293400b80161d0c00680d700be018c02e876f0ece01e43b58167079e05d2006c00b001a1dbc22c8742801b1df4550805f00c600343248e2700461dba006c00d0016017c02e8743027e04040b1873e80471a3422783cf0f29007605b8078801b035c3b3400b8efa035c03180cb0016007401187a10eba146c351800d0f2e0e6427c87928047007400581f108a61a8c00685c700be018c3ac87690a36050200ec767003a002c02f80610eca1e0415382cf0d0a1a541828bb7004608bc3b081690e75008e3a98e350e71007600585870b96168c0118f83024a2e3c41387cb003a0bcc02d809904b2017c03085531a7e02bc13982710be504962d1800b0f96008c0928f830b46172c2c3805d00c22e3c413815d05ea32ac13583308047002c2d1805f00c6018401187cb1a81008e0058023024b172c2c3814902961a8c2f340238b46017403180610f9632b2005c06300ba018400581251c1632b42688137171e209c01184e4826f002c02e80631c1604942688547191e330c268805d00c62db41638bdd028e1eec416402380460792092ce0b0016017409b82c700c6018465684d1056232fc5c7812502b2327c228846b02de330c02f806300ba01842f78cc5075e330424587a102ca1eba092c00b00ba018c2688061195a0ac465f81250b9a016c66182ed048605bc6588c9f06061e2c239878c826f1734005817b026e13420bdc5cd00160b1c130813702ae11ac6224137828e) (ReplayFast.packedGroup 6 0xf401d802d0002280c500803d02ca27ea000ca010002014c50085e9005a0034386870b0e1e1bcc6eb80b900121454018802313520434160824d0f0a259401dc04d13f9008e5008009006202e4006870d0dbe243c37980f1071e21f2004c0b9140200ec0258009009226ac22e80228013012c05c8a01001a1c2c6eb800113f626ec05b830717e2002424485130385012e05c8a01001a1c3436f80010086012c4dd86c71746075c01b89dd0d9a0022025c9a9007700ec05c8a010056012c2e880228097002c1268a01001a1c2c6eb870d0de600b416380b90f0a147c37685e900963c1409a404b801600b428f86ed140217a40258b2108ba04d2025c0b91402170c016804d0b6608f201dc00b01722804006870b1bae1c3437986df005a00ec49c82c1049a20f4287851d0f0a25bc5d18971009a256a01dc00112862804006870b1bae2fc40258a0112da02dc034896e806317a403289fa8003019c01d849d14020004501858f0062145c118403b9402019c01689fd009a2774315803a80d3003438686df06220302033c9fb14020004032c7e30059017619c86cd006d00b6021802d02020172016c065005a02d405385c304ba1b62032c02d022600da030c00b1e55017609b803f00ba00b427c803680bb28042248e6b01723df4006870d063a3d1c288802b13f5012605b8a74805b014445f40238a261212008c33d0899002e01680230092002c00885890b160d1462d80bd0c5a3062016c023009200dc01685890b1630f41a2805c80930dbc00540238016161c2c5826c8023161c2c5808d07820aaa005c02d16de004442085dd0b1215942c38023187a31242498c6518d62ec4776829704ee0e840e88c19024604440e3800a804717742c3858b092e10ca008c02d0bb615442c48011048e0ed408b4011908200b42ed855100c2012407585870b160194033802311f6004450b4023805a176c2a8852301d60194033858b004613142d8871307e201a447c849d099901a62c5802301d6019426283b300cf16244614065805a176c2a885230b1214c427884db006e230c2c3858b00ca23ec48882990b66118c5d0884680cb15942b4858b070a0a34165856b11fa03ec4894061805a176c2a885890b0e162c032853109e2136c01b806111fe240c4798901120a0cec58240658b0e21042c4858b00ca23fc48188f3004613143254065805a176c2a8804980920182005c0f50015018603081c9038e2fba030c02d17ea0714605405d805a0d8461a402d80ba01a4016806700862f3c030806480cf01742c3858900ce01a42c3802d00620a6a016c589005a2fe43e3809c80d317742ef858b040e03da016c02d00d10176021858b01c6161c6018433011a2f9c0878b90805b2f642ee85df0b16176c02e810f02b600b406180be80d32f642ee85df0bb60174087828b005901865e78587052e17742ef858b021e01845be815b01f202fa033c7c7036d0196030810f05162df2030c5890b16043c0848b75035e2e7202ec8e3174d015602e848c807316142398064806f00dc27789d3006e13d405c80610a26015429280390b2e1cac076828f05a5018605c806111721bac03380550722263a030c03709ea27442c1872b1efa0182033c0550b2e00e4395803709ea2744076849d00d202e4288852d00ce0b4c0e6814480d321bc02a406781760b4a032c3cd08f900e601b84f50e563df44e888b90072246a02cc5bd1ae9015601b84f5065100de4eb8037016e2fdc4eb80550b023df413f800c80ab015401589d080ab275c006870d095e16047be88e717ee0c7201bc09313a1008e05c8023006e003438685b300b100de02a8159006d0156006870d007a008c2d9858100ca00f4011800f00ce01e420a805480cf0004011800f13be26dc051807a80cb07ac4514055800200dc03f886100f626fa01ec03700aa00ac01e40558b6a0152030c1e30639015601e82c7056e0bc4007805503fa022c3fc4055807a0b1c15b8e5f05e2003c0e580550ca2090a02ac51f058e20643fc403d8b02008c2d9800d0e1a07cc0ac83a90d3203d40694023804600dc006870d00aa0bc42da800f0ca202dc23485cb058e07f41a582b70f8e026401e8073036101562c080550f322fcc3c38b7a80ab16d400786b9004706d40548037001a1c342c080550e8e2fcc3c3802280ab147c01b82f1001e1944006870d0b6a160412180990cd60f1429881b515aa0154074881318b2008a02ac531001a1c342c082eb18b212641fe815f0047198418e400f80ce168c2d580370b52285c032801f002a1a1c02a8ccb0b1a15c44cf89f51422280405c84550532275c1e08b991742003c01182c31dc2090429187231191008e1be84551256008c101806113620454297400f81720df450889f508aa267c00f851f001d019e2d185ab006e16a450b8065003e0054343805519961634526899f13ea28445008b9901720a641be89d700ce003e49582031362010c37e84050d6e003c1f781f510cd019e1e08a170a3e0a4c05781dc80cb02dc00a40558b4601544f34015802a01562d580378002014a00fc49d09422cf200ac0150b66168c4f385a313ea01e42d48a17003e2844008c49d0021007e27b833313ad00562d1808c800300540588015016e00540008037003e13a45cf8c591cd63e9c3b1401f81be0052000cb9f002a))) (q (q (ReplayFast.packedGroup 6 0xda01cc599032d00ae0928018803b003c008c01101d200ac0008661019a006400e8e1b01d60b3c71680f08057115c000401f8032146c060401783ce02f40a080e4802302e42e2802b001a386c288849f002e04a418d83f3002207340e780008023003c00c8e1b0b8a0034288812905f2127c07580cd00220afc0988249049a03842cd82d109fe000400780cd057e173414883cd00f20d6406f4017803203ac00780cd0a3e004415f85cd009201e409d80df0002005c09c8131022a093449880e0802f0044000800f003203ac15f85cd0a3e012409d80df008a01e405c802b001a127c06681cd14ca005c070859b05a200e42b18249022a077a00bc0110002003c15f85cd0a3e012409d80df00f202e4015800d093e03345e3811500a9003e030800f002e007c0ac81130242003c00b801f02b22eac0a28015001a12740a08f0f0d95007e00f86ab01be003c090802b001a2eac1548144801f007c00a82c10aee003c026851f005600440068109046602e405a85230a8a09e4665823e809b007c00a81f2803f017c028801f175613ec0a4804c80bf014402f40638c7a02e2028c051003e018c5d5801509ee13e408981a1028a03e40068141052612745fd86ca80e30ce401b406380a2050c00b4051973e01442e5865b0116007c72f82c880a3007c0ac845100a213e405c8063001901462d58bab04a1007e5d5801f0ae216ac2d180170022051400c80910382014200fc061003d017e5d585f0803f007c00b801103a1007e00a802b00ea003405c8bab028a017c19a8e4d003d017e07c85110b8a1db200fce5f00ea2eac0a2802b001a02e400a85cb0a3e13ec07c8e51017e03dc0c98001003e15b4042837100360cb41a6818d00be1bec29185e500e202cc085816b01e901d65d584f904a101c64d5827b01e5018e0a08e5080c32eac03040179756005c030c4f90be1005e00b802b09ee05245d5804d801e094200bcbab028a003470d8517009a050400c8017017a038407480eb0b9219fa026c00d0a2e2eac0a2849d002a01e4074845d0351010614b843703de35e200bc0150b9616cc17680f8802b005400781d50132000405c80150a460df405b800d05ae1bd42768135121d005604c80b70d9a1ef2008c0190a3e0afc0568011017200ac00a82ef05d61aac020820f042a1bec29c801705263d7c063404180c211442e686ab001a14442c18193008215f42b8825500c60cd419c8037023201ec0b84041857e02c200ac011009a04ea008c0b90056171405a8019057e147c0568011041e08b402680ae802302b402682cb0032064c00882ef05d6005405c802b016a171403882bf0b9a006406d8103011206941498041018d004603a820b002101d600c82cb009a064c05c802b021a02d403880ad057202ec03a808281b709540934071801a332c26f8070817700ac12981a4802302e4015800d093e02d40268193015a0afc70181150246051c0008123002203d2057cccb0b6602ba058c1e11c0501c603889de815f0b2c6f580ea815b0004015800d009a02e40e680fb166101c64db83210175018e24f85110b8a17ea028c293015e004a026c51f057e00042e3804b025202dc00685cd06b202e4038849f026a12e200cc019008f010c01ac03700a202f2016c11b006a011c5cf8001016200b400640358586205400c82410162147c01a855109b213ea01ac241003208740c08035023a013201ac4a30c2e0f1a016c583019a02fc074806301e100665f580191dc20ef41e1829716a603bc536401989e20b0c12083010a3e079c0ab8a6d045615540218a5115f214ec1ce829704e600d416e8019000e00b40a780dd0f7e02b406d415796a60ef41e187ed14d9053624f81cd039d04ee05c802b1c360034288811b0172171407c831f088e048c09d414b81e2033403c80e90b32117423a85ea828f000405c813b019a1b24223859906fa0fcc3998e2f0ebe1432006c00d1421007e006801e815f00340574071801a01c209dc00d02750466006811881cf00340734145801a285a0a0c00d036d04f60068324826f00341874135801a2e62094c00d1001048e006812282430034358411f801a12a208bc00d0cd1044e006863e8223003430a410f801a1ca2086c00d1d5104260068f568203003478840fb801a3c7a07cc00d1dc903de006877e81eb003457b40f3801a29c2078c00d13e903b6006884e81d700344e240e9801a26c2070c00d133d037e00689e681b300344bc40d7801a2622069c00d163d03460068b3a819b003450f40c3801a25a2060c00d125502fe0068866817b003446440bb801a223205ac00d18b9008e2e6824d004502ae0c381bd044e2c1a006c6610002003438785810ddd01fe2ba807e815310b401040a7880200da051c3cd08b605ca04ecdb91b6611146a2409987563a0c21680d0812713d41a2400b8016097a045c00b1c4502260058182810b002c197407f80160af203ec00b048901ee00581208053002c0144073801604a2034c00b09b9019e00587a680cb002c166405380160a02026c00b14cd012e00586ec8093002c414403d8016153201dc00b0c1100c60058326805b002c2f34023801615fa000c001026e22fc27c803f0013014401b4001805a28040008a03007a05944fd8001016a280400485910a561c3436f839e801300b40008a031402) (ReplayFast.packedGroup 6 0x25c0348060800b00740058005004e0d52005c09706ad0016003800300aa06ec002828900c209340348356800b000c0dd807f000e0014257805500fa01ac07e40058022007402180050012013a002c0050016002447f400b80da0002002cd5b02d200244864003803a000c00d835506ae009404a81028007006c00a800b00f20014018804100860114023800300ee04140558038800b002c00c800d00f200b402885b3000a22cc01683fd008605a424786d31bae31340174005801600640068079005a01442d98013003e00144f1401f805a01441fe809b006e1fbc2e180351f69004e00989f113260016005807900520012009c00b0032003403c802d00a216cc02184170daa1acc5b080d517ad00360058079005600bc002c0050007000c010800d0025001600a8033000a003c50c89f700ee20bc05589b2800b003c41d8077044e30cc61680ab000a007a01bc00f148900ce00789a0805711d401889f1117a264c014c1ad05a200cc0094019802a002c00780110032092c46585c3005200dc415803b005616cc0c5831d1aea1cbc5a3809f00ba3c8c45e402b801e15dc0268063005500ee008800f002a002c01683450aee0fa4021804d00c61a0201bc011000e04cc0f382ed00be0d140c58037029e2ff43138cb6806f34546768107008500a600c80150022001c099802d0342091c61881e70a3e0bb4062818b1a2a00a42fa8cb70c4e041c46d8cec8033004400c824706a900a632b86470aa1006600a80110052001c555854b0032184c02f8064803300a4009802d038a0062014c1bf037a025c0138352802b006c016801500a200a40634015803a002c00a4033844e30cc616801e802b10c4016400b802a00b401d800b01c62f7c01f400b9742002c2a4804a80172e84003802d00b6188c02c800a805b006c00e803315f600b2019c033009200dc6db406d88de01e2001c003019d01a600180a080cb000c0e940638006181a006c22900190186040800c80bf1c2400640058006001202ec003010d016e216800c80b316e400640558b4e0032028c42b0019013e00188e4809b000c17b404780062702022c003116d0106001898c807b16f4006403b8852003201cc003134500d600684f50a2e28fa018c003137100be00788ca805b010c6ab801d083a04bc5e1802f0001008600189c6803335d401b8cb31aed000e00684f9001a00842de800d005a006407180210862000c021803119da00240168692806300340168092803300340168021003210c2016c00d09de00cc006800109de00842de802d085600c4097835706aa0254012812b00c500c6006802109de32ca016c00d08d60b1401680070bfd00b600680210b7a152c16c402b9c962bec6d680371b61007e6b981c91b49005e00684f9001a13d400b401b89de003200bc017001a007c1f284ef0419005e00d846b00860fac00b804e803f003400e81710cda007c2d28029814a0d5200fc01d02d6175c00f806900e5007e0b8816b003619b42eb857b00b5007627c800c8037003427c800d003613bc1aa4017801a175c1a48a8901fe169c018826f02a5004627a800d803a007c075800100220034007816d09ee02dc02f80170a36030c07680d90b32015402286d709fa0fe200bc00f0a36035a008c011009a003c00680b700be051476a80b8802313a4006c0b5007a005c00886cd007200a4007800d0b06052a008c011009a00342c185c302520c7436a804d017e01e407888310085005e00e81130002115c2e3800d00e20162008c029001e00ac0668011002e0302015c0e9003a00e40948113001a01440608061017900a600f80ea802f005c05c401f803e00f402186cd0069007e01584f100ca00f4016805d007601040d081410172003400f804700562ffc3738477027a07dc036806f000e00a2037c03d086e07bc40580c880bb0194006807100b90106032803d005a05040d0804080cb13a40154047807a00b4060402b805613dc02340578012010a015c02b007a00b4089402b805600f40168141001e0514006849d09661b741c180bd01ce110c070402b807a00b40898141001a02e401e802d001e051424e84b30dba0e2400081cf02a200ac02b403d801e00f4032803b022e332c33080cd01be01e4046800108e6028a032c0e3007a04442d986610866023466d8b93026e087c08f403d81be003c01e4061832a003c0304063805e00dc04e4061817204340bf405d8252018c0064059828237e202bc525021d00c60188318807b004406080b7001a02e427180008077003c3f18039809a000407880b906fa115c006849f0b060b0401c8e3704921b241f981cf039a015a015c02b0e4d00be0308dba8057053405c40038032000c01d802b0032000c05b8111004200bc0d08bb502220d1409f8058807702a4088401988d2125c16280070075000e06a8467019602dc00c800d00ba104c1628ac302aa0ff403284971612324c2ba808f007a0574001405d816e032c00c81a10282003402e80c1022601ec25d86e50dce10fc23b80cb016e003402e8019022604b405c807500de07d40fb8505194d01ee29180cb001e033407880b7001a02e424f818f000101d606580be80c337042228d4680bf0404068846f01a5015623a80450e0d014605b800d00ba04d2026c00f019900de1af803680930d8c01b4045880e)) (q (ReplayFast.packedGroup 2 0x3c00e8003002e125403c80031ee6000402180050012232a002c4731aca00240b48044800700f40078005005a016c00d800706ae0d54186800300a60032001c003000a00b402d801b000e01541ab800b00e500360018055001a008c04a80690025001600d80048027019c141400d80fe000a005c24d0006) (ReplayFast.packedGroup 1 0x2003c008801d000622ec46188cb0b8622f405383cb0e81000e00e80568003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28578 : (runProg 6 (evenMask 217) (s28578,get4 s28578 0) p28578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h4 h15 h23 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h99 h102 h107 h109 h111 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s28578 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4831 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1107,Z1107⟩,⟨Z2244,Z6380,Z2244,Z2244⟩,Z3318⟩,⟨⟨(R u7 Z306 7),Z4997,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1387,(R Z5568 u117 117),Z1387,Z1387⟩,⟨(R Z2427 u15 15),Z6892,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3575⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨Z2731,(R Z7197 u80 80),Z2731,Z2731⟩,Z3835⟩,⟨⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6120,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7563,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4867 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),Z5419,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,(R Z6456 u28 28),Z2260,Z2260⟩,Z3359⟩,⟨⟨(R u7 Z337 7),Z5041,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1464,Z5610,Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z6942 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3656⟩,⟨⟨(R Z623 u15 15),(R (R (R Z5200 u26 26) u90 90) u109 109),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1678 1),(R Z5817 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2816 126),Z7268,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3875⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5326 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6184,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z7661,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4908 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1223 120),Z5468,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2306,Z6532,Z2306,Z2306⟩,Z3443⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1536 126),(R Z5668 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 Z2599 116),Z7022,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3722⟩,⟨⟨(R Z677 u30 30),Z5234,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1752,(R Z5871 u117 117),Z1752,Z1752⟩,⟨(R u120 Z2908 120),Z7337,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R Z969 u67 67),(R (R Z5347 u26 26) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u120 Z2073 120),Z6252,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3124,(R (R Z7760 u28 28) u111 111),Z3124,Z3124⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4946 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1359,(R Z5524 u109 109),Z1359,Z1359⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6664 u111 111),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3503⟩,⟨⟨(R Z488 u76 76),(R (R Z5119 u84 84) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1584,Z5691,Z1584,Z1584⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z7097 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3778⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5276,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u4 Z1833 4),Z6048,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2945 57),(R Z7475 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4227⟩,⟨⟨(R Z1073 u117 117),(R (R Z5376 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2164,(R Z6320 u80 80),Z2164,Z2164⟩,(R u126 Z3207 126),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4839 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1119,Z1119⟩,⟨Z2248,Z6404,Z2248,Z2248⟩,Z3322⟩,⟨⟨(R u71 Z321 71),Z5016,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R Z5583 u117 117),Z1391,Z1391⟩,⟨Z2461,Z6897,Z2461,Z2461⟩,Z3608⟩,⟨⟨(R u4 Z551 4),(R (R Z5170 u84 84) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5785 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z7211,Z2740,Z2740⟩,Z3854⟩,⟨⟨(R u65 Z851 65),Z5312,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1926 38),(R Z6132 u28 28),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7584,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4420⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1174 71),Z5431,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z6476,Z2280,Z2280⟩,Z3376⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),(R Z5619 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩,⟨⟨Z646,(R (R (R Z5204 u26 26) u90 90) u117 117),Z646,Z646⟩,⟨(R u65 Z1695 65),(R Z5823 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2839,Z7289,Z2839,Z2839⟩,Z3879⟩,⟨⟨Z917,(R (R (R Z5332 u26 26) u90 90) u109 109),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z6196 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),Z7708,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4920 u84 84),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1235,(R Z5475 u107 107),Z1235,Z1235⟩,⟨Z2316,(R Z6554 u28 28),Z2316,Z2316⟩,Z3451⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1547 u90 90),(R Z5674 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2626,Z7042,Z2626,Z2626⟩,Z3738⟩,⟨⟨Z686,(R Z5243 u117 117),Z686,Z686⟩,⟨(R Z1761 u102 102),Z5898,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7358 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z4120⟩,⟨⟨(R u4 Z982 4),(R (R Z5353 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2083,Z6276,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7808,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4951 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1365 u28 28),Z5531,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),Z6688,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3521⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5129 u84 84) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1589,(R Z5698 u117 117),Z1589,Z1589⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7124,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3784⟩,⟨⟨Z777,(R Z5283 u107 107),Z777,Z777⟩,⟨(R u99 Z1846 99),(R Z6064 u28 28),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2953 121),Z7497,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z1077,(R (R Z5381 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2177,(R Z6336 u80 80),Z2177,Z2177⟩,Z3211,(R Z4799 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4843 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1125,(R (R Z5406 u26 26) u90 90),Z1125,Z1125⟩,⟨Z2252,(R Z6412 u28 28),Z2252,Z2252⟩,Z3333⟩,⟨⟨(R u71 Z326 71),(R Z5028 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5590 u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2480 u64 64),Z6918,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3613⟩,⟨⟨(R u4 Z561 4),(R (R Z5188 u84 84) u117 117),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1654 u128 128),(R (R Z5794 u107 107) u109 109),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 Z2777 62),Z7244,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3861⟩,⟨⟨Z859,(R (R Z5317 u26 26) u90 90),Z859,Z859⟩,⟨(R u38 Z1930 38),Z6154,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z3020 57),(R Z7592 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1203 u23 23),(R Z5446 u109 109),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6496 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3385⟩,⟨⟨(R u71 Z364 71),(R Z5072 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,(R Z5626 u109 109),Z1487,Z1487⟩,⟨(R Z2581 u52 52),Z6986,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3707⟩,⟨⟨(R Z651 u109 109),Z5212,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5834 u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2856 120),Z7308,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3883⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5338 u26 26) u90 90),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6218,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7736 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z4937 u26 26) u90 90),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2348,Z6572,Z2348,Z2348⟩,Z3472⟩,⟨⟨(R u65 Z430 65),(R Z5090 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,(R Z5680 u109 109),Z1560,Z1560⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z7058 u28 28),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3756⟩,⟨⟨(R Z699 u80 80),Z5251,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z5930,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7430 u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4136 u84 84)⟩,⟨⟨(R Z1044 u23 23),(R (R Z5357 u26 26) u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2099 57),(R Z6296 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 Z3191 62),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z268,Z4979,Z268,Z268⟩,⟨Z1372,(R Z5557 u107 107),Z1372,Z1372⟩,⟨Z2403,Z6884,Z2403,Z2403⟩,Z3534⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5136 u84 84),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1597,(R (R Z5753 u107 107) u109 109),Z1597,Z1597⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7134 u28 28) u111 111),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3801⟩,⟨⟨(R Z783 u15 15),(R Z5287 u109 109),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z6092 u111 111),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u121 Z2957 121),Z7518,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨Z1088,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1088,Z1088⟩,⟨Z2186,Z6352,Z2186,Z2186⟩,(R Z3232 u64 64),(R Z4812 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4859 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1158 71),(R (R Z5411 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,Z6434,Z2256,Z2256⟩,Z3351⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5034 u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5594 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z6926,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,Z3618⟩,⟨⟨Z609,(R (R Z5195 u26 26) u90 90),Z609,Z609⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5806 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u62 Z2790 62),(R Z7252 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3866⟩,⟨⟨Z887,(R (R Z5321 u26 26) u90 90),Z887,Z887⟩,⟨(R u38 Z1945 38),Z6172,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z3030 57),(R Z7627 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4560 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4888 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1210,Z5452,Z1210,Z1210⟩,⟨(R Z2294 u76 76),Z6514,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3422⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1498,(R Z5649 u117 117),Z1498,Z1498⟩,⟨Z2585,(R Z6995 u28 28),Z2585,Z2585⟩,Z3713⟩,⟨⟨Z656,(R Z5227 u109 109),Z656,Z656⟩,⟨(R u38 Z1724 38),(R Z5849 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 Z2860 120),Z7320,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5343 u26 26) u90 90) u107 107),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u38 Z2041 38),(R Z6236 u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u116 Z3105 116),(R (R Z7745 u28 28) u111 111),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z4942 u26 26) u90 90),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z6600,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3491⟩,⟨⟨(R Z461 u26 26),(R (R Z5107 u84 84) u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z5686 u109 109),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z7077 u80 80),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3762⟩,⟨⟨(R Z704 u80 80),(R Z5268 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z6032,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u57 Z2939 57),(R (R Z7449 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z1051,(R (R Z5362 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2136,(R (R Z6310 u28 28) u80 80),Z2136,Z2136⟩,(R u126 Z3199 126),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4993 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1376,(R (R Z5562 u109 109) u117 117),Z1376,Z1376⟩,⟨Z2413,Z6888,Z2413,Z2413⟩,Z3548⟩,⟨⟨Z531,(R Z5152 u84 84),Z531,Z531⟩,⟨Z1602,(R Z5761 u109 109),Z1602,Z1602⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7188 u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3823⟩,⟨⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1876 38),Z6108,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2961 121),(R Z7527 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z1102 u30 30),(R (R (R Z5390 u26 26) u90 90) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2210 u35 35),(R Z6362 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R Z3259 u128 128),(R Z4825 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4834 u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1108,Z1108⟩,⟨Z2245,Z6384,Z2245,Z2245⟩,Z3319⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23),(R Z4998 u117 117),(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23)⟩,⟨Z1388,Z5571,Z1388,Z1388⟩,⟨Z2454,Z6893,Z2454,Z2454⟩,Z3579⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5163 u84 84) u107 107),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1614,Z5773,Z1614,Z1614⟩,⟨Z2732,(R Z7198 u80 80),Z2732,Z2732⟩,Z3837⟩,⟨⟨(R u65 Z845 65),Z5306,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6124,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z5423 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z6460,Z2261,Z2261⟩,Z3372⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z5043 u117 117),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1469 u30 30),Z5615,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2535 121),(R Z6949 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3658⟩,⟨⟨(R Z625 u15 15),(R (R Z5201 u26 26) u90 90),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5819 u109 109) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2825,Z7279,Z2825,Z2825⟩,Z3876⟩,⟨⟨(R Z913 u84 84),(R (R Z5327 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),Z6188,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),(R Z7682 u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4909 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1224 120),(R Z5469 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2308,(R Z6536 u28 28),Z2308,Z2308⟩,Z3445⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),Z5670,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2602 116),(R Z7024 u111 111),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3733⟩,⟨⟨Z683,(R Z5239 u109 109),Z683,Z683⟩,⟨Z1758,Z5878,Z1758,Z1758⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7339,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨Z971,(R (R (R Z5348 u26 26) u90 90) u117 117),Z971,Z971⟩,⟨(R u120 Z2075 120),(R Z6256 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7763 u28 28) u111 111),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4947 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1360,Z5525,Z1360,Z1360⟩,⟨(R u62 Z2367 62),Z6672,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3505⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5120 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1585,Z5692,Z1585,Z1585⟩,⟨(R u99 Z2651 99),Z7103,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3780⟩,⟨⟨Z770,(R (R Z5277 u107 107) u109 109),Z770,Z770⟩,⟨(R u4 Z1836 4),Z6052,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2948 57),(R Z7479 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4252⟩,⟨⟨(R Z1074 u117 117),(R (R Z5377 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2166,(R Z6328 u80 80),Z2166,Z2166⟩,(R u126 Z3208 126),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4840 u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1121,(R (R Z5401 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2249,Z6406,Z2249,Z2249⟩,Z3324⟩,⟨⟨(R u71 Z322 71),(R Z5017 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,Z5586,Z1392,Z1392⟩,⟨Z2463,(R Z6898 u111 111),Z2463,Z2463⟩,Z3609⟩,⟨⟨Z553,(R (R Z5171 u84 84) u109 109),Z553,Z553⟩,⟨Z1634,Z5788,Z1634,Z1634⟩,⟨Z2741,(R Z7217 u28 28),Z2741,Z2741⟩,Z3858⟩,⟨⟨(R u65 Z853 65),(R (R Z5313 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1927 38),Z6136,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7588 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4439 u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z4874 u76 76) u107 107),Z35,Z35⟩,⟨(R u71 Z1175 71),Z5442,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2282,Z6480,Z2282,Z2282⟩,Z3378⟩,⟨⟨(R u7 Z343 7),(R (R Z5064 u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1475,(R Z5623 u107 107),Z1475,Z1475⟩,⟨(R u121 Z2548 121),(R Z6972 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩,⟨⟨(R Z647 u109 109),(R (R Z5206 u26 26) u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5827 u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2842,(R Z7295 u80 80),Z2842,Z2842⟩,Z3880⟩,⟨⟨Z919,(R (R Z5333 u26 26) u90 90),Z919,Z919⟩,⟨(R u71 Z2007 71),Z6200,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3057 121),(R Z7727 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4921 u26 26) u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u57 Z1248 57),(R Z5476 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,(R Z6556 u28 28),Z2318,Z2318⟩,Z3469⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R (R Z5676 u107 107) u117 117),Z1553,Z1553⟩,⟨Z2631,(R Z7043 u28 28),Z2631,Z2631⟩,Z3739⟩,⟨⟨Z687,Z5246,Z687,Z687⟩,⟨(R Z1764 u102 102),Z5910,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z7401 u28 28) u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),(R Z6284 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4954,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1368,Z5544,Z1368,Z1368⟩,⟨(R u126 Z2393 126),(R Z6690 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3522⟩,⟨⟨Z493,(R (R Z5130 u84 84) u109 109),Z493,Z493⟩,⟨Z1592,Z5701,Z1592,Z1592⟩,⟨(R u116 Z2694 116),(R Z7128 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3786⟩,⟨⟨(R Z779 u15 15),(R Z5284 u107 107),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6068,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u121 Z2954 121),(R Z7502 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨Z1079,(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),Z1079,Z1079⟩,⟨Z2180,(R (R Z6340 u80 80) u111 111),Z2180,Z2180⟩,Z3228,(R Z4800 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4845 u76 76) u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1126,(R (R Z5407 u26 26) u90 90),Z1126,Z1126⟩,⟨Z2253,Z6416,Z2253,Z2253⟩,Z3337⟩,⟨⟨(R u71 Z330 71),(R Z5029 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5591,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6920,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3614⟩,⟨⟨(R u4 Z564 4),(R (R Z5189 u84 84) u117 117),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5796 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7248 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3862⟩,⟨⟨Z864,(R (R (R Z5318 u26 26) u90 90) u107 107),Z864,Z864⟩,⟨(R u38 Z1931 38),Z6155,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3021 57),(R Z7593 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4483 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4882 u76 76) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1205 u23 23) u56 56),Z5447,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6500,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3386⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1495,(R Z5631 u109 109),Z1495,Z1495⟩,⟨(R Z2582 u52 52),Z6988,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3708⟩,⟨⟨Z652,Z5216,Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z5837 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2857 120),Z7309,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3885⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R Z5339 u26 26) u90 90),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u71 Z2019 71),Z6220,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7742 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4719 u117 117)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4938 u26 26) u90 90),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u121 Z1279 121),Z5489,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2351 62),Z6580,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3473⟩,⟨⟨(R u65 Z431 65),(R (R Z5094 u84 84) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,(R Z5681 u109 109),Z1566,Z1566⟩,⟨(R (R Z2638 u35 35) u52 52),Z7064,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,Z3758⟩,⟨⟨(R Z700 u80 80),(R Z5254 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5942 u111 111),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u57 Z2935 57),(R (R Z7444 u28 28) u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4163 u84 84)⟩,⟨⟨(R Z1046 u23 23),(R (R Z5358 u26 26) u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2117 121),(R Z6300 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z287,Z4984,Z287,Z287⟩,⟨Z1373,(R Z5559 u109 109),Z1373,Z1373⟩,⟨Z2404,Z6885,Z2404,Z2404⟩,Z3545⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5148 u84 84) u107 107),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1598,(R Z5754 u107 107),Z1598,Z1598⟩,⟨(R u116 Z2700 116),Z7159,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3803⟩,⟨⟨Z811,(R (R Z5288 u109 109) u117 117),Z811,Z811⟩,⟨(R u116 Z1858 116),Z6100,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2958 121),(R Z7522 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z1089,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1089,Z1089⟩,⟨Z2187,Z6356,Z2187,Z2187⟩,(R Z3233 u64 64),(R Z4813 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4861 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,(R Z6440 u111 111),Z2257,Z2257⟩,Z3353⟩,⟨⟨Z334,(R Z5035 u109 109),Z334,Z334⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5596,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6928,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3619⟩,⟨⟨Z618,(R (R Z5196 u26 26) u90 90),Z618,Z618⟩,⟨Z1659,(R Z5810 u107 107),Z1659,Z1659⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7253 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3868⟩,⟨⟨(R Z889 u26 26),(R (R Z5322 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1949 38),(R Z6176 u80 80),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z3031 57),Z7639,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4897 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1212 120),Z5453,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2297,Z6516,Z2297,Z2297⟩,Z3425⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,(R Z5663 u107 107),Z1499,Z1499⟩,⟨(R Z2586 u52 52),(R Z6996 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3716⟩,⟨⟨Z657,Z5228,Z657,Z657⟩,⟨Z1726,Z5852,Z1726,Z1726⟩,⟨(R Z2877 u117 117),(R Z7322 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z3983 u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5344 u26 26) u90 90) u109 109),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2055 u56 56),Z6240,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3106 116),(R Z7754 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4943 u26 26) u90 90) u107 107),Z194,Z194⟩,⟨Z1352,Z5509,Z1352,Z1352⟩,⟨(R u62 Z2360 62),Z6614,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3498⟩,⟨⟨Z473,(R Z5114 u84 84),Z473,Z473⟩,⟨(R (R Z1579 u15 15) u23 23),Z5687,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u116 Z2646 116),(R Z7078 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3763⟩,⟨⟨(R u71 Z742 71),(R Z5269 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z6036,Z1818,Z1818⟩,⟨(R u57 Z2940 57),(R (R (R Z7450 u28 28) u80 80) u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨Z1054,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1054,Z1054⟩,⟨Z2157,(R (R Z6311 u28 28) u80 80),Z2157,Z2157⟩,(R u126 Z3204 126),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4994 u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1378,(R Z5564 u109 109),Z1378,Z1378⟩,⟨Z2418,Z6889,Z2418,Z2418⟩,Z3550⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5155 u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1603,(R (R Z5764 u109 109) u117 117),Z1603,Z1603⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7189 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3824⟩,⟨⟨(R u1 Z828 1),(R Z5299 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1877 38),(R Z6112 u80 80),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z2962 121),Z7535,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z1103,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1103,Z1103⟩,⟨Z2212,(R Z6363 u28 28),Z2212,Z2212⟩,(R (R Z3260 u111 111) u128 128),(R Z4826 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4836 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1112,(R (R Z5397 u26 26) u90 90),Z1112,Z1112⟩,⟨Z2246,(R Z6392 u111 111),Z2246,Z2246⟩,Z3320⟩,⟨⟨(R u71 Z318 71),Z5001,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R Z5573 u117 117),Z1389,Z1389⟩,⟨Z2458,Z6895,Z2458,Z2458⟩,Z3591⟩,⟨⟨Z547,(R (R Z5164 u84 84) u107 107),Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5781,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z7205 u28 28),Z2735,Z2735⟩,Z3840⟩,⟨⟨(R u65 Z847 65),(R Z5308 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6128,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7574,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4869 u76 76) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z5429,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,Z6464,Z2262,Z2262⟩,Z3373⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z5052 u117 117),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1470 u30 30),(R (R Z5617 u107 107) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2541 121),Z6955,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨Z628,(R (R Z5202 u26 26) u90 90),Z628,Z628⟩,⟨(R u65 Z1692 65),(R Z5821 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,Z7283,Z2836,Z2836⟩,Z3877⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6192,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z7688 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4914 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1228 120),Z5472,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2310,(R Z6548 u28 28),Z2310,Z2310⟩,Z3446⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),Z5671,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2611,Z7026,Z2611,Z2611⟩,Z3735⟩,⟨⟨Z684,Z5240,Z684,Z684⟩,⟨(R Z1759 u102 102),Z5886,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7354 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4084⟩,⟨⟨(R u4 Z973 4),(R (R Z5350 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u120 Z2076 120),Z6260,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7765 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5528 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6674,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3512⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5121 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1586,(R Z5694 u117 117),Z1586,Z1586⟩,⟨(R u99 Z2656 99),Z7114,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3782⟩,⟨⟨Z771,(R Z5279 u107 107),Z771,Z771⟩,⟨(R (R Z1839 u35 35) u52 52),Z6056,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u121 Z2949 121),(R (R Z7483 u80 80) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R Z1075 u117 117),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2169,(R Z6332 u80 80),Z2169,Z2169⟩,(R u126 Z3209 126),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4841 u76 76) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1123,(R (R Z5402 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2250,Z6408,Z2250,Z2250⟩,Z3325⟩,⟨⟨(R u71 Z324 71),Z5019,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,Z5588,Z1393,Z1393⟩,⟨(R Z2475 u64 64),Z6900,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3610⟩,⟨⟨(R u4 Z555 4),(R Z5172 u84 84),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1637,(R (R Z5790 u107 107) u109 109),Z1637,Z1637⟩,⟨Z2744,Z7221,Z2744,Z2744⟩,Z3859⟩,⟨⟨(R u65 Z854 65),(R (R Z5314 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1928 38),Z6148,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3018,(R Z7589 u28 28),Z3018,Z3018⟩,Z4443⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4875 u76 76) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1182,Z5444,Z1182,Z1182⟩,⟨Z2285,(R Z6484 u111 111),Z2285,Z2285⟩,Z3382⟩,⟨⟨(R u7 Z344 7),(R (R Z5065 u84 84) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,(R Z5624 u107 107),Z1484,Z1484⟩,⟨(R Z2556 u117 117),Z6976,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3689⟩,⟨⟨(R Z649 u109 109),(R (R Z5207 u26 26) u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5831 u109 109),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2848 u23 23) u56 56),(R (R Z7297 u28 28) u80 80),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3881⟩,⟨⟨Z926,(R (R Z5334 u26 26) u90 90),Z926,Z926⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6212,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z3059 121),(R Z7733 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4651⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4929 u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1274 121),(R Z5482 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2319,(R (R Z6560 u28 28) u111 111),Z2319,Z2319⟩,Z3470⟩,⟨⟨(R u65 Z427 65),(R Z5088 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R Z5678 u107 107),Z1554,Z1554⟩,⟨(R (R Z2634 u35 35) u52 52),Z7048,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3752⟩,⟨⟨Z695,Z5248,Z695,Z695⟩,⟨(R u99 Z1792 99),Z5918,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u120 Z2920 120),(R (R Z7413 u28 28) u80 80),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨Z1023,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6292,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4782 u76 76)⟩⟩,⟨⟨⟨Z247,Z4964,Z247,Z247⟩,⟨Z1369,Z5549,Z1369,Z1369⟩,⟨(R (R Z2396 u102 102) u109 109),Z6700,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3524⟩,⟨⟨Z496,(R Z5131 u84 84),Z496,Z496⟩,⟨Z1594,(R Z5704 u117 117),Z1594,Z1594⟩,⟨(R u116 Z2695 116),(R Z7129 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3787⟩,⟨⟨(R Z780 u15 15),(R Z5285 u109 109),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u99 Z1849 99),Z6080,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u121 Z2955 121),Z7508,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨Z1080,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1080,Z1080⟩,⟨Z2183,(R Z6348 u80 80),Z2183,Z2183⟩,Z3229,(R Z4801 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4847 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1127,Z1127⟩,⟨Z2254,Z6428,Z2254,Z2254⟩,Z3339⟩,⟨⟨(R u71 Z331 71),(R Z5031 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5592,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6921,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,Z3615⟩,⟨⟨Z599,(R (R Z5193 u26 26) u90 90),Z599,Z599⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5800 u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u62 Z2781 62),(R Z7249 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3863⟩,⟨⟨Z877,(R (R (R Z5319 u26 26) u90 90) u109 109),Z877,Z877⟩,⟨(R u38 Z1936 38),(R Z6160 u111 111),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z3022 57),(R (R Z7594 u28 28) u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4885 u76 76) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1206 u23 23) u56 56),Z5448,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6502,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3388⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1496,(R Z5634 u117 117),Z1496,Z1496⟩,⟨(R Z2583 u52 52),(R Z6992 u28 28),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3710⟩,⟨⟨Z653,Z5221,Z653,Z653⟩,⟨Z1712,Z5842,Z1712,Z1712⟩,⟨(R u120 Z2858 120),(R Z7310 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3886⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5340 u26 26) u90 90),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6224 u111 111),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7743 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4939 u26 26) u90 90),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u121 Z1280 121),Z5493,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2354 62),Z6584,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3488⟩,⟨⟨Z440,(R Z5101 u84 84),Z440,Z440⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z5683 u109 109) u117 117),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z7071 u80 80),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3759⟩,⟨⟨(R Z701 u80 80),Z5256,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),Z5950,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u57 Z2936 57),(R (R Z7445 u28 28) u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z1047 u23 23),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2119 121),(R Z6304 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3197 126),(R (R (R Z4787 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z290,(R Z4987 u117 117),Z290,Z290⟩,⟨Z1374,(R Z5560 u109 109),Z1374,Z1374⟩,⟨Z2407,(R Z6886 u80 80),Z2407,Z2407⟩,Z3546⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z5150 u84 84),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1600,(R (R Z5757 u107 107) u117 117),Z1600,Z1600⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7169,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R Z5290 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1861 116),Z6102,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2959 121),(R Z7523 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2188,Z6358,Z2188,Z2188⟩,(R Z3234 u64 64),(R (R Z4818 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4864 u76 76) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,Z6448,Z2258,Z2258⟩,Z3355⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z5038 u117 117),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1447,Z5597,Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩,⟨⟨(R Z620 u15 15),(R (R Z5198 u26 26) u90 90),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1666 1),(R (R Z5812 u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7254 u28 28) u111 111),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3873⟩,⟨⟨Z897,(R (R (R Z5323 u26 26) u90 90) u117 117),Z897,Z897⟩,⟨Z1977,Z6178,Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z7643 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4900 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1217 120),Z5466,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2299,Z6518,Z2299,Z2299⟩,Z3427⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),Z5665,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u116 Z2589 116),(R Z6997 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3718⟩,⟨⟨Z663,Z5230,Z663,Z663⟩,⟨(R u38 Z1729 38),(R Z5858 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7332,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4004 u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5345 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u120 Z2062 120),Z6244,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u116 Z3117 116),(R Z7755 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1353,Z5522,Z1353,Z1353⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6628,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3500⟩,⟨⟨Z484,(R Z5115 u84 84),Z484,Z484⟩,⟨Z1580,Z5688,Z1580,Z1580⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z7085 u28 28),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3775⟩,⟨⟨(R u71 Z745 71),(R Z5273 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z6040,Z1829,Z1829⟩,⟨(R u57 Z2942 57),(R (R Z7452 u28 28) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4223 u109 109)⟩,⟨⟨Z1070,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1070,Z1070⟩,⟨Z2159,(R (R Z6312 u28 28) u80 80),Z2159,Z2159⟩,(R u126 Z3205 126),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z297 u102 102),Z4995,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1381,(R Z5565 u109 109),Z1381,Z1381⟩,⟨(R Z2423 u15 15),Z6890,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3572⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5156 u84 84),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1604,(R Z5766 u109 109),Z1604,Z1604⟩,⟨Z2723,(R Z7191 u80 80),Z2723,Z2723⟩,Z3830⟩,⟨⟨(R u1 Z830 1),Z5301,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u38 Z1879 38),Z6114,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2963 121),Z7553,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z1105,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1105,Z1105⟩,⟨Z2242,(R Z6364 u28 28),Z2242,Z2242⟩,(R (R Z3261 u111 111) u128 128),(R Z4828 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4837 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R (R Z5398 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2247,Z6400,Z2247,Z2247⟩,Z3321⟩,⟨⟨(R u71 Z320 71),(R Z5013 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,Z5576,Z1390,Z1390⟩,⟨Z2459,Z6896,Z2459,Z2459⟩,Z3595⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5784 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2738,Z7209,Z2738,Z2738⟩,Z3841⟩,⟨⟨(R u65 Z849 65),(R Z5309 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1925 38),(R Z6130 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4870 u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),Z5430,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2279,Z6472,Z2279,Z2279⟩,Z3375⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z5053 u117 117),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1471 u30 30),(R Z5618 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2542 121),Z6958,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩,⟨⟨Z631,(R (R Z5203 u26 26) u90 90),Z631,Z631⟩,⟨(R u65 Z1694 65),(R Z5822 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2837,(R Z7287 u111 111),Z2837,Z2837⟩,Z3878⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5331 u26 26) u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6194 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z7693 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4919 u84 84),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1229 u84 84),(R Z5474 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,(R Z6552 u28 28),Z2313,Z2313⟩,Z3447⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),(R Z5673 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,(R Z7038 u80 80),Z2613,Z2613⟩,Z3737⟩,⟨⟨Z685,Z5242,Z685,Z685⟩,⟨(R Z1760 u102 102),Z5890,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2914 120),(R Z7357 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u4 Z976 4),(R (R Z5351 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2078 u102 102),Z6272,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7791 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4950 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),Z5530,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6680 u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨(R Z491 u90 90),(R Z5128 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1588,Z5697,Z1588,Z1588⟩,⟨(R u99 Z2658 99),(R Z7118 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3783⟩,⟨⟨Z774,(R Z5280 u107 107),Z774,Z774⟩,⟨(R u99 Z1845 99),Z6060,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u121 Z2951 121),(R Z7491 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z1076,(R (R Z5380 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2171,(R Z6334 u80 80),Z2171,Z2171⟩,(R (R u126 Z3210 126) u128 128),(R (R (R Z4798 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4842 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1124,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1124,Z1124⟩,⟨Z2251,(R Z6410 u28 28),Z2251,Z2251⟩,Z3326⟩,⟨⟨(R u71 Z325 71),(R Z5027 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1427,(R Z5589 u107 107),Z1427,Z1427⟩,⟨(R Z2477 u64 64),Z6911,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3611⟩,⟨⟨(R u4 Z557 4),(R Z5177 u84 84),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1643,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1643,Z1643⟩,⟨Z2772,Z7223,Z2772,Z2772⟩,Z3860⟩,⟨⟨(R u65 Z856 65),(R (R Z5315 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1929 38),Z6152,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z3019 57),(R Z7591 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4467⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4876 u76 76) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1193,(R Z5445 u107 107),Z1193,Z1193⟩,⟨(R Z2289 u107 107),Z6492,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3384⟩,⟨⟨(R u71 Z363 71),(R Z5067 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1485,(R Z5625 u109 109),Z1485,Z1485⟩,⟨Z2560,Z6978,Z2560,Z2560⟩,Z3696⟩,⟨⟨(R Z650 u109 109),Z5210,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5833 u109 109) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z7303 u80 80),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3882⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R (R Z5336 u26 26) u90 90) u117 117),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u71 Z2013 71),Z6216,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7735 u28 28),Z3071,Z3071⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4935,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u121 Z1276 121),(R Z5487 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,(R Z6568 u28 28),Z2320,Z2320⟩,Z3471⟩,⟨⟨(R u65 Z428 65),(R Z5089 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,(R Z5679 u107 107),Z1557,Z1557⟩,⟨(R Z2635 u52 52),Z7049,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3754⟩,⟨⟨Z696,(R Z5249 u107 107),Z696,Z696⟩,⟨(R u99 Z1797 99),Z5922,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z7424 u28 28) u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4131 u84 84)⟩,⟨⟨Z1032,(R (R Z5356 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R Z6294 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3181 62),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4967,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1370,(R (R Z5551 u107 107) u109 109),Z1370,Z1370⟩,⟨Z2402,(R Z6708 u111 111),Z2402,Z2402⟩,Z3528⟩,⟨⟨Z503,(R Z5132 u84 84),Z503,Z503⟩,⟨Z1595,Z5707,Z1595,Z1595⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7133 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3789⟩,⟨⟨(R Z782 u15 15),(R Z5286 u109 109),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6084,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u121 Z2956 121),(R Z7512 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨Z1082,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨Z2185,Z6350,Z2185,Z2185⟩,Z3231,(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4848 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R (R Z5410 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2255,Z6432,Z2255,Z2255⟩,Z3341⟩,⟨⟨(R u71 Z332 71),(R (R Z5032 u109 109) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5593,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z6922 u28 28),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,Z3616⟩,⟨⟨Z606,(R (R Z5194 u26 26) u90 90),Z606,Z606⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5801 u107 107),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7251 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3864⟩,⟨⟨(R Z885 u26 26),(R (R Z5320 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1937 38),Z6168,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3029 57),(R Z7596 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4887 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5450 u117 117),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6512,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3415⟩,⟨⟨Z387,(R (R (R Z5075 u26 26) u84 84) u90 90),Z387,Z387⟩,⟨Z1497,Z5636,Z1497,Z1497⟩,⟨(R Z2584 u52 52),(R Z6993 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3712⟩,⟨⟨Z654,Z5222,Z654,Z654⟩,⟨(R u38 Z1723 38),(R Z5848 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 Z2859 120),Z7316,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z3976 u76 76)⟩,⟨⟨Z958,(R (R Z5342 u26 26) u90 90),Z958,Z958⟩,⟨Z2030,Z6232,Z2030,Z2030⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7744 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4940 u26 26) u90 90),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1282 u90 90),Z5494,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6592 u111 111),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3489⟩,⟨⟨Z453,(R Z5102 u84 84),Z453,Z453⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5685 u109 109),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R u116 Z2643 116),(R (R Z7072 u28 28) u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3760⟩,⟨⟨(R Z702 u80 80),Z5257,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z6030,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u57 Z2938 57),(R (R Z7448 u28 28) u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R Z1049 u23 23),(R (R Z5361 u26 26) u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6308 u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R u126 Z3198 126),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z294,Z4989,Z294,Z294⟩,⟨Z1375,(R Z5561 u109 109),Z1375,Z1375⟩,⟨Z2412,Z6887,Z2412,Z2412⟩,Z3547⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5151 u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1601,(R Z5759 u107 107),Z1601,Z1601⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7176,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R Z5294 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6104,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z7526 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R Z1101 u30 30),(R (R (R Z5389 u26 26) u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2196,Z6360,Z2196,Z2196⟩,(R (R Z3258 u111 111) u128 128),(R (R Z4822 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4866 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),(R (R Z5417 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z6452,Z2259,Z2259⟩,Z3357⟩,⟨⟨(R u7 Z336 7),Z5040,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,(R Z5608 u107 107),Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z6940 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3653⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1677 1),(R Z5816 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7256 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3874⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z6180,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z7648 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4587⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1222,Z5467,Z1222,Z1222⟩,⟨Z2304,(R Z6524 u111 111),Z2304,Z2304⟩,Z3428⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1535 126),Z5666,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2590 116),Z7003,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3719⟩,⟨⟨(R Z676 u30 30),(R Z5231 u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1746,Z5868,Z1746,Z1746⟩,⟨(R u120 Z2907 120),(R Z7333 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4011 u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5346 u26 26) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u120 Z2064 120),Z6248,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3120 u128 128),(R Z7759 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4945 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,(R Z5523 u107 107),Z1358,Z1358⟩,⟨(R u62 Z2364 62),Z6656,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3501⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5118 u84 84) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1583,(R Z5689 u117 117),Z1583,Z1583⟩,⟨(R u116 Z2648 116),Z7091,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3776⟩,⟨⟨(R u71 Z748 71),Z5275,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u4 Z1831 4),(R Z6044 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2943 57),(R Z7464 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4224 u109 109)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5375 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2163,(R Z6316 u80 80),Z2163,Z2163⟩,(R u126 Z3206 126),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4996,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1384,Z5567,Z1384,Z1384⟩,⟨(R Z2425 u15 15),(R Z6891 u28 28),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3574⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5159 u84 84) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1605,(R Z5767 u109 109),Z1605,Z1605⟩,⟨Z2729,(R (R Z7192 u28 28) u80 80),Z2729,Z2729⟩,Z3833⟩,⟨⟨(R u65 Z840 65),Z5302,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6116,Z1897,Z1897⟩,⟨(R u121 Z2964 121),(R Z7561 u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z1106,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1106,Z1106⟩,⟨Z2243,Z6368,Z2243,Z2243⟩,Z3317,(R (R Z4829 u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28578 ok28578)
