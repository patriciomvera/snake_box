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
private def s31766 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035913683047514136) (lf 936859785516154954) (lf 155653)) (node (lf 35737416605737) (lf 1026915279752085548) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 9371981940512506298464) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 7674584206371291693076) (lf 3293463) (lf 3293463))) (node (node (lf 1695883) (lf 136347495645208) (lf 1695883) (lf 1695883)) (node (lf 9224227823600260169882) (lf 868438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789635) (lf 137999044821018) (lf 15369789635) (lf 15369789635)) (node (lf 3375457) (lf 7305676347593705472022) (lf 3375457) (lf 3375457))) (node (node (lf 102815008776339) (lf 9371900838335818137628) (lf 102815008776339) (lf 102815008776339)) (node (lf 6778691653) (lf 900822186095870010) (lf 6778691653) (lf 6778691653)) (node (lf 17114718415) (lf 134701986332720) (lf 17114718415) (lf 17114718415)) (node (lf 9328836632) (lf 101166478606368) (lf 9328836632) (lf 9328836632))) (node (node (lf 56628540153895) (lf 1144030862041055272) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040730831) (lf 1026930672914841672) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 747674506507845644) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 15436144742) (lf 882806693175001126) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1597579) (lf 12885426200) (lf 7969930296323065118788) (lf 1597579)) (node (lf 34638307581975) (lf 12214517814) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204616) (lf 1130500272888872972) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244337) (lf 7969786154746709934100) (lf 3244337) (lf 3244337))) (node (node (lf 12013707411) (lf 900805692213231644) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 136354743648356) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 1103473179177041956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391851) (lf 7305793441184017317910) (lf 3391851) (lf 3391851))) (node (node (lf 121506572230797) (lf 9371954881531346681884) (lf 121506572230797) (lf 121506572230797)) (node (lf 113812943986883) (lf 1035930175722438714) (lf 113812943986883) (lf 113812943986883)) (node (lf 974899) (lf 138001460740158) (lf 974899) (lf 974899)) (node (lf 900805696709787676) (lf 972885277557686304) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 58827831877675) (lf 1117019159478976552) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 9150620998433449492552) (lf 6107603027) (lf 6107603027)) (node (lf 1711434936395595868) (lf 828759097855049740) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 1008908580441292858) (lf 828759099868315690) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 13221601413) (lf 864793387331960856) (lf 1071971067906211920) (lf 13221601413)) (node (lf 100617327796375) (lf 136351925076026) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 138001058529300) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 7969885233938512265236) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747794) (lf 123155772080156) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581121) (lf 900819986804178998) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1103478676869480486) (lf 1892581) (lf 1892581)) (node (lf 3473785) (lf 855768595756744730) (lf 3473785) (lf 3473785))) (node (node (lf 53330676293657) (lf 12885426216) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973352521) (lf 8486403099391829803072) (lf 5973352521) (lf 5973352521)) (node (lf 2056371) (lf 138004682096734) (lf 2056371) (lf 2056371)) (node (lf 123154362794024) (lf 828755800930730020) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 9150621005030519259220) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204511772910) (lf 7010438369321756573716) (lf 140204511772910) (lf 140204511772910)) (node (lf 116557561380948) (lf 891813893100847152) (lf 116557561380948) (lf 116557561380948)))) (node (node (node (lf 1663115) (lf 1117002666804314136) (lf 1663115) (lf 1663115)) (node (lf 136352328261814) (lf 126457259802696) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 1130514567211335702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 972859988789952534) (lf 3424597) (lf 3424597))) (node (node (lf 18143619768341) (lf 9371810766343270563868) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033746499) (lf 1116992771199778870) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176132714901618730) (lf 1130511270018580522) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473791) (lf 972878684917268506) (lf 3473791) (lf 3473791))) (node (node (lf 15235113123) (lf 864793387331960872) (lf 15235113123) (lf 15235113123)) (node (lf 13826089098) (lf 105560230543424) (lf 13826089098) (lf 13826089098)) (node (lf 8523800679) (lf 8781316788803793485836) (lf 8523800679) (lf 8523800679)) (node (lf 12214919222) (lf 7969849213937586257956) (lf 12214919222) (lf 12214919222))) (node (node (lf 8707709976289488486540) (lf 7822320301741961707564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 1026943867054456922) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 693635712783958036) (lf 3227913) (lf 3227913)) (node (lf 9329000538) (lf 909831590682116158) (lf 9329000538) (lf 9329000538))))) (node (node (node (node (lf 1161964990027153412) (lf 327704) (lf 114361558089808) (lf 1161964990027153412)) (node (lf 11879686289) (lf 1008900881645305900) (lf 11879686289) (lf 11879686289)) (node (lf 53332287234073) (lf 9371981942711529554020) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244315) (lf 7231871355800711905300) (lf 3244315) (lf 3244315))) (node (node (lf 927828394321723526) (lf 1117015860944044056) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12953559213) (lf 15301640282) (lf 12953559213) (lf 12953559213)) (node (lf 1035953273856082082) (lf 138000118136864) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3514795) (lf 7305703369191469744150) (lf 3514795) (lf 3514795))) (node (node (lf 837755303000948874) (lf 1116978477548617756) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1026937276696404162) (lf 9371846811632964010042) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040960177) (lf 134703463465030) (lf 16040960177) (lf 16040960177)) (node (lf 126452897726488) (lf 101166881308704) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 100066766635142) (lf 7114244136) (lf 100066766635142) (lf 100066766635142)) (node (lf 1071971074416656582) (lf 1008916274136957000) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 136905775325369) (lf 891789696731185164) (lf 136905775325369) (lf 136905775325369)) (node (lf 16644104312) (lf 972878685722574886) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 7158066364012550996100) (lf 737304) (lf 1071964470836445252) (lf 7158066364012550996100)) (node (lf 11437512780695877238806) (lf 126456051843126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1130514566540247052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522871) (lf 891813891221798932) (lf 3522871) (lf 3522871))) (node (node (lf 14161207443) (lf 1144000075715117084) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372703) (lf 139653412798566) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012121219110) (lf 1103478676735262756) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 8781532967083465801750) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 9371981903129110954012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035941177416278150) (lf 8486511182484352008250) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 811059) (lf 1130514570432561222) (lf 811059) (lf 811059)) (node (lf 1008892087498440732) (lf 972886377069330464) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 94569476931722) (lf 1144050653250650152) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 9372062992111659581512) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 882806691430170636) (lf 2007277) (lf 2007277)) (node (lf 105562176667712) (lf 855785095679164458) (lf 105562176667712) (lf 105562176667712)))) (node (node (node (lf 882795696851353733) (lf 954868679756480536) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 135801968320663) (lf 12885639232) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 1130488178931875862) (lf 15101305045) (lf 15101305045)) (node (lf 3342663) (lf 7969930269934786052116) (lf 3342663) (lf 3342663))) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 900819988146356278) (lf 175926222913568) (lf 175926222913568)) (node (lf 16711999689) (lf 1130507971215212582) (lf 16711999689) (lf 16711999689)) (node (lf 3219847) (lf 972862187813208090) (lf 3219847) (lf 3219847))) (node (node (lf 1297089473536073752) (lf 737320) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 13490512069) (lf 954868679890862144) (lf 13490512069) (lf 13490512069)) (node (lf 9224480056518695862450) (lf 6051198665889813790732) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136348770959400) (lf 828759099465662500) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 103915460059301) (lf 8412535047308448284716) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406084) (lf 123151745499222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 7969669061156398088212) (lf 3162371) (lf 3162371)) (node (lf 116557561544788) (lf 1071957878195994672) (lf 116557561544788) (lf 116557561544788)))) (node (node (node (lf 95118293082253) (lf 1035944469373550616) (lf 95118293082253) (lf 95118293082253)) (node (lf 11585104751532957909034) (lf 14227783764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944728738600517664) (lf 137998776385558) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408215) (lf 7453223278585886048278) (lf 3408215) (lf 3408215))) (node (node (lf 5972893719) (lf 8265042150715703230492) (lf 5972893719) (lf 5972893719)) (node (lf 15235326147) (lf 8412724203990356328502) (lf 15235326147) (lf 15235326147)) (node (lf 7315742765) (lf 1130514568553513002) (lf 7315742765) (lf 7315742765)) (node (lf 85771235328024) (lf 792723697592205344) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 10773096719422698307588) (lf 1116998268757737512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436432397) (lf 1035933474525855808) (lf 5436432397) (lf 5436432397)) (node (lf 7986798647) (lf 7674521151578461880332) (lf 7986798647) (lf 7986798647)) (node (lf 12886007872) (lf 7969930278730879074340) (lf 12886007872) (lf 12886007872))) (node (node (lf 401447) (lf 9150485875051465343020) (lf 401447) (lf 401447)) (node (lf 48934106603593) (lf 1144037459110920282) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 101165002129428) (lf 3178765) (lf 3178765)) (node (lf 1117015861950873696) (lf 1071961177267748926) (lf 1117015861950873696) (lf 1117015861950873696))))) (node (node (node (node (lf 1335429) (lf 136347495235608) (lf 7305793463174249873470) (lf 1335429)) (node (lf 3959873587) (lf 9371972904725949218860) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297584074776) (lf 1144040757645885542) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244321) (lf 8781397857995132813332) (lf 3244321) (lf 3244321))) (node (node (lf 114361021636748) (lf 1144040757645852696) (lf 114361021636748) (lf 114361021636748)) (node (lf 1564735) (lf 17046683738) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 138001460477984) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457381) (lf 882806692101259286) (lf 3457381) (lf 3457381))) (node (node (lf 18143888236557) (lf 1035913683048022044) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276495052932) (lf 9150539925943575281722) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941713) (lf 134704671424600) (lf 1941713) (lf 1941713)) (node (lf 139647305891864) (lf 108863999754272) (lf 139647305891864) (lf 139647305891864))) (node (node (lf 1035927981061849222) (lf 126450683035688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448521) (lf 1144024264971337800) (lf 14027448521) (lf 14027448521)) (node (lf 1040507) (lf 7305649320498383061004) (lf 1040507) (lf 1040507)) (node (lf 900819990092513334) (lf 7305793449980110340134) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 303109) (lf 868376) (lf 7969930297422576746566) (lf 303109)) (node (lf 101717107957911) (lf 105565599039546) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584816600607743361050) (lf 675621316220600340) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3506491) (lf 7453340371076686266388) (lf 3506491) (lf 3506491))) (node (node (lf 46731190542357) (lf 9150359765465805717532) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200551866551) (lf 7379535399074901999670) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007335) (lf 138001058660388) (lf 15504007335) (lf 15504007335)) (node (lf 3473779) (lf 8781541974282720559126) (lf 3473779) (lf 3473779))) (node (node (lf 990895282651824268) (lf 11543085096) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 48933166964805) (lf 9371981919621785370682) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007267) (lf 138001997611078) (lf 2007267) (lf 2007267)) (node (lf 1144000076588236828) (lf 111056983244832) (lf 1144000076588236828) (lf 1144000076588236828))) (node (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 1117009263874195540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941693) (lf 972878683977744396) (lf 1941693) (lf 1941693)) (node (lf 109960491614280) (lf 7969849217236121141290) (lf 109960491614280) (lf 109960491614280)))) (node (node (node (lf 4899282969) (lf 1116998268757737496) (lf 4899282969) (lf 4899282969)) (node (lf 9076626847213796245654) (lf 12885770304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 1130494776001740822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375437) (lf 828747003898052630) (lf 3375437) (lf 3375437))) (node (node (lf 1252047979033067543) (lf 9150404801462079504412) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 106115557171377) (lf 8412670160794827784246) (lf 106115557171377) (lf 106115557171377)) (node (lf 2040009) (lf 1130517866820010022) (lf 2040009) (lf 2040009)) (node (lf 3441021) (lf 7969732114849716273178) (lf 3441021) (lf 3441021))) (node (node (lf 11208532131) (lf 868392) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013061) (lf 105559156768832) (lf 119311039013061) (lf 119311039013061)) (node (lf 2040053) (lf 828743704692031500) (lf 2040053) (lf 2040053)) (node (lf 954857688331354156) (lf 882806693040783396) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 97318390243469) (lf 8264979109117012951084) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 139646433181782) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227907) (lf 6272586620770541846548) (lf 3227907) (lf 3227907)) (node (lf 123154631229526) (lf 7969876242132420296752) (lf 123154631229526) (lf 123154631229526)))) (node (node (node (lf 774698310208405636) (lf 6040502296) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105016045559963) (lf 126458065109076) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101296856) (lf 1130494776270176282) (lf 15101296856) (lf 15101296856)) (node (lf 3277145) (lf 828753600967917590) (lf 3277145) (lf 3277145))) (node (node (lf 1269787) (lf 9150485866255372320796) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 9371972910223507357750) (lf 14161633475) (lf 14161633475)) (node (lf 1941733) (lf 138001058758704) (lf 1941733) (lf 1941733)) (node (lf 1105944) (lf 972867685371379744) (lf 1105944) (lf 1105944))) (node (node (lf 125355869642914) (lf 1008916274136809512) (lf 125355869642914) (lf 125355869642914)) (node (lf 6241738765) (lf 9372062987713613070400) (lf 6241738765) (lf 6241738765)) (node (lf 16712130743) (lf 6493947545257412608012) (lf 16712130743) (lf 16712130743)) (node (lf 1106006) (lf 7231889380094826070054) (lf 1106006) (lf 1106006))) (node (node (lf 516139) (lf 954857686116761644) (lf 516139) (lf 516139)) (node (lf 66526963769431) (lf 126450951569498) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 936830091722489876) (lf 3178773) (lf 3178773)) (node (lf 85764591550488) (lf 972885284000301124) (lf 85764591550488) (lf 85764591550488))))) (node (node (node (node (lf 1335431) (lf 1035922479140667416) (lf 7453376426261984362564) (lf 1335431)) (node (lf 12550824099) (lf 102266795671606) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 1130484879725854732) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309863) (lf 7969759133148945661972) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 774704900767809564) (lf 1812127763) (lf 1812127763)) (node (lf 4362592311) (lf 136354475212896) (lf 4362592311) (lf 4362592311)) (node (lf 15369789605) (lf 138002668584992) (lf 15369789605) (lf 15369789605)) (node (lf 3408231) (lf 972878684648833046) (lf 3408231) (lf 3408231))) (node (node (lf 86322065875085) (lf 8412724189696705167388) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 1116994970223034426) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857723101360) (lf 1130512370872401982) (lf 130857723101360) (lf 130857723101360)) (node (lf 10470088732) (lf 12348801056) (lf 10470088732) (lf 10470088732))) (node (node (lf 1333091880732508196) (lf 1026943867054456872) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15101206673) (lf 9150593976835685220424) (lf 15101206673) (lf 15101206673)) (node (lf 2089211) (lf 7305658327697637818380) (lf 2089211) (lf 2089211)) (node (lf 100064886997046) (lf 7969885243834116915238) (lf 100064886997046) (lf 100064886997046)))) (node (node (node (lf 4630618117) (lf 864791188308672536) (lf 1071965570348073030) (lf 4630618117)) (node (lf 101717107859607) (lf 123157785346106) (lf 101717107859607) (lf 101717107859607)) (node (lf 761947) (lf 137998641659924) (lf 761947) (lf 761947)) (node (lf 3408193) (lf 7969876226739257507860) (lf 3408193) (lf 3408193))) (node (node (lf 117108525670547) (lf 109961632350236) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287689398) (lf 7379562420672666271798) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16577781927) (lf 134701181026340) (lf 16577781927) (lf 16577781927)) (node (lf 3375481) (lf 8781623039076013375510) (lf 3375481) (lf 3375481))) (node (node (lf 104464276209814) (lf 1116987273641295912) (lf 104464276209814) (lf 104464276209814)) (node (lf 5973286983) (lf 900825484362317888) (lf 5973286983) (lf 5973286983)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635)) (node (lf 102263909990440) (lf 6272640672762163413028) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 59926403964941) (lf 123156845821996) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530389) (lf 1117009263874228308) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438225983) (lf 5682272796012252938260) (lf 69826438225983) (lf 69826438225983)) (node (lf 1117002667811340360) (lf 7969903260431649685546) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 145140367032344) (lf 109957203165208) (lf 145140367032344) (lf 145140367032344)) (node (lf 12886417590) (lf 13422477384) (lf 12886417590) (lf 12886417590)) (node (lf 1576329145255452762) (lf 138001058545686) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3260753) (lf 792716001010778134) (lf 3260753) (lf 3260753))) (node (node (lf 86871553228934) (lf 8265006121918684200988) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115624272048) (lf 9371900852629469298742) (lf 106115624272048) (lf 106115624272048)) (node (lf 58830516477995) (lf 1130534359494672422) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359103) (lf 7969759136447480545306) (lf 3359103) (lf 3359103))) (node (node (lf 11476983971) (lf 864791188308672552) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211819716) (lf 1116998268757917760) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079)) (node (lf 1035922481624170540) (lf 972878685588357156) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 130303739076749) (lf 8265006130714777223212) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 1117019159478976598) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 7231817312605183361044) (lf 3547567) (lf 3547567)) (node (lf 139647037456470) (lf 7969930285327948841008) (lf 139647037456470) (lf 139647037456470)))) (node (node (node (lf 1187975) (lf 136347495612440) (lf 1187975) (lf 1187975)) (node (lf 9224227824150620029098) (lf 737366) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913040483) (lf 1130507970409906202) (lf 6913040483) (lf 6913040483)) (node (lf 3473755) (lf 7674593214670058078230) (lf 3473755) (lf 3473755))) (node (node (lf 1270064574820999186) (lf 8265096193911231774748) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 4899512387) (lf 7379562422871689527354) (lf 4899512387) (lf 4899512387)) (node (lf 69826438324327) (lf 1130512369932877872) (lf 69826438324327) (lf 69826438324327)) (node (lf 109960223064088) (lf 891803990382395424) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 125355869642884) (lf 1008922871206674472) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285399777292) (lf 954873079279550536) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1144050661371723958) (lf 7305604284502109274124) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 15033491552) (lf 7305703377987562766374) (lf 15033491552) (lf 15033491552))) (node (node (lf 909375) (lf 1026915279752052780) (lf 909375) (lf 909375)) (node (lf 66526426882073) (lf 1144050653250650202) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 6493992585651732906004) (lf 3162391) (lf 3162391)) (node (lf 85767678558232) (lf 936857586492899398) (lf 85767678558232) (lf 85767678558232)))))) (node (node (node (node (node (lf 286725) (lf 85769020735512) (lf 972888582535184458) (lf 286725)) (node (lf 1369129474381414440) (lf 1035922479141044268) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 48933972287513) (lf 1117015860944126048) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326231) (lf 6494001592850987663380) (lf 3326231) (lf 3326231))) (node (node (lf 1302663) (lf 139646433181720) (lf 1302663) (lf 1302663)) (node (lf 12953559227) (lf 16643981398) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 1130534358689366042) (lf 15369789603) (lf 15369789603)) (node (lf 3408225) (lf 7453250300183650320406) (lf 3408225) (lf 3408225))) (node (node (lf 6862900449933387776138) (lf 85767947468828) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377182403) (lf 8265042167208377647162) (lf 125908377182403) (lf 125908377182403)) (node (lf 139654017630414) (lf 138000521216048) (lf 139654017630414) (lf 139654017630414)) (node (lf 9328869400) (lf 891806189405683744) (lf 9328869400) (lf 9328869400))) (node (node (lf 3691307043) (lf 123151745466408) (lf 3691307043) (lf 3691307043)) (node (lf 13893198023) (lf 109958277021768) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 101164465258508) (lf 206716307144792) (lf 206716307144792)) (node (lf 15436177510) (lf 891813892429758502) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1335443) (lf 13422362648) (lf 936856480941473860) (lf 1335443)) (node (lf 11437260579116744491030) (lf 12214550582) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007624) (lf 138001058463756) (lf 136354476007624) (lf 136354476007624)) (node (lf 3359031) (lf 792714904586289172) (lf 3359031) (lf 3359031))) (node (node (lf 14161191059) (lf 85767678656540) (lf 14161191059) (lf 14161191059)) (node (lf 8523341883) (lf 139653278580836) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 7674728322658879438870) (lf 3441003) (lf 3441003))) (node (node (lf 103914386137229) (lf 8486529180390187106332) (lf 103914386137229) (lf 103914386137229)) (node (lf 927851487757353094) (lf 102261695660090) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007715) (lf 1130534361105285182) (lf 1007715) (lf 1007715)) (node (lf 954848892238331932) (lf 107758448312352) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 7181131819) (lf 1144040757645852712) (lf 7181131819) (lf 7181131819)) (node (lf 6107619411) (lf 9371981927318366765128) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 7305703363693911605260) (lf 2056429) (lf 2056429)) (node (lf 102263910383674) (lf 7305703380186586021930) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 11074183301) (lf 102261695397912) (lf 11074183301) (lf 11074183301)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (node (lf 761941) (lf 1130507970007253012) (lf 761941) (lf 761941)) (node (lf 3162439) (lf 891794096388620308) (lf 3162439) (lf 3162439))) (node (node (lf 116558232961156) (lf 125354795368476) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356162593) (lf 900819987072614454) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711999717) (lf 1130500274633703462) (lf 16711999717) (lf 16711999717)) (node (lf 3506553) (lf 882790193923620890) (lf 3506553) (lf 3506553))) (node (node (lf 1297071879269613592) (lf 13422362664) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12101460473106039095364) (lf 900825485704495168) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795)) (node (lf 126452897726504) (lf 7305676355290286866468) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 103915728511147) (lf 139649520484396) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510599237781) (lf 1117009263874359380) (lf 121510599237781) (lf 121510599237781)) (node (lf 1148555360443678910) (lf 7305586274501646270484) (lf 1148555360443678910) (lf 1148555360443678910)) (node (lf 116557292978260) (lf 909828291610361904) (lf 116557292978260) (lf 116557292978260)))) (node (node (node (lf 1155085) (lf 1144024264971190296) (lf 1155085) (lf 1155085)) (node (lf 16644571321) (lf 13422641224) (lf 16644571321) (lf 16644571321)) (node (lf 53332689952801) (lf 1130517865746268182) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 6125057705276382412822) (lf 3473749) (lf 3473749))) (node (node (lf 1677910037) (lf 7822320292945868685340) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 1026920777310224438) (lf 13356277955) (lf 13356277955)) (node (lf 1941613) (lf 1130512369530224682) (lf 1941613) (lf 1941613)) (node (lf 3506559) (lf 101165405290522) (lf 3506559) (lf 3506559))) (node (node (lf 8338730055520019054755) (lf 900825483422728232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624688778) (lf 1008911876761583680) (lf 13624688778) (lf 13624688778)) (node (lf 8523800663) (lf 828744804203675660) (lf 8523800663) (lf 8523800663)) (node (lf 12214951990) (lf 7453376408669798318116) (lf 12214951990) (lf 12214951990))) (node (node (lf 8707709974640019669132) (lf 900814489246040108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511405016791359471638) (lf 1035951066443415642) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 738671705165398036) (lf 3260681) (lf 3260681)) (node (lf 136348502523994) (lf 936853188446388286) (lf 136348502523994) (lf 136348502523994))))) (node (node (node (node (lf 1106053) (lf 105557411561496) (lf 118759604600920) (lf 1106053)) (node (lf 12953460881) (lf 9150593961442522431532) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769369) (lf 1117018059967381604) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326235) (lf 7305658332095684329492) (lf 3326235) (lf 3326235))) (node (node (lf 11879456909) (lf 1144037459110920216) (lf 11879456909) (lf 11879456909)) (node (lf 12953559197) (lf 15435874394) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 138000520839200) (lf 1876069) (lf 1876069)) (node (lf 3375461) (lf 7674638250666331865110) (lf 3375461) (lf 3375461))) (node (node (lf 837756402512576650) (lf 1144000075715493916) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 954873085387358340) (lf 8265096210403906191418) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958097) (lf 138001998348358) (lf 1958097) (lf 1958097)) (node (lf 9060565016) (lf 891809487940616224) (lf 9060565016) (lf 9060565016))) (node (node (lf 126455045701766) (lf 136347495612456) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 1026930672914874440) (lf 1712209) (lf 1712209)) (node (lf 16711884985) (lf 936825693675978764) (lf 16711884985) (lf 16711884985)) (node (lf 16644137080) (lf 101166210596902) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 1089541) (lf 15033171992) (lf 7969903275824812474438) (lf 1089541)) (node (lf 11437512784544503480342) (lf 12214681654) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357961290) (lf 137998105296908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3359035) (lf 936849887495585812) (lf 3359035) (lf 3359035))) (node (node (lf 12013756563) (lf 94568469331996) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117047) (lf 16643981418) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400238163494748198) (lf 1130500274499485732) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359091) (lf 7674737329858134196246) (lf 3359091) (lf 3359091))) (node (node (lf 990895282651873428) (lf 1116978477548781596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035941177349128326) (lf 1008908578226700346) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 1103496271203270726) (lf 679987) (lf 679987)) (node (lf 1008892087766876188) (lf 108857959956512) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 102266125508746) (lf 100067101294636) (lf 102266125508746) (lf 102266125508746)) (node (lf 116562394103954) (lf 116554273046612) (lf 116562394103954) (lf 116562394103954)) (node (lf 2007261) (lf 891813890684928012) (lf 2007261) (lf 2007261)) (node (lf 1116998269764829248) (lf 909828291207708714) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 1237127) (lf 105558888153112) (lf 1237127) (lf 1237127)) (node (lf 7010591510958326464662) (lf 123158187999296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 137998775877654) (lf 15101304989) (lf 15101304989)) (node (lf 3408201) (lf 972858889681436692) (lf 3408201) (lf 3408201))) (node (node (lf 47832447000599) (lf 139648446742556) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691421881) (lf 9150485880549023481910) (lf 106115691421881) (lf 106115691421881)) (node (lf 2040037) (lf 1103490771497566246) (lf 2040037) (lf 2040037)) (node (lf 3375485) (lf 6272631660065350516762) (lf 3375485) (lf 3375485))) (node (node (lf 10625756967207516209176) (lf 15033172008) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 119311039013063) (lf 8265096213702441074752) (lf 119311039013063) (lf 119311039013063)) (node (lf 991349) (lf 6124985642184786214924) (lf 991349) (lf 991349)) (node (lf 11543830572) (lf 7305703376888051138596) (lf 11543830572) (lf 11543830572))) (node (node (lf 95119232770189) (lf 7379535393577343860780) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 125351037190230) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 675621314274443284) (lf 3187075) (lf 3187075)) (node (lf 9060434006) (lf 7305766433879904206896) (lf 9060434006) (lf 9060434006)))) (node (node (node (lf 95118293049477) (lf 116555346771992) (lf 95118293049477) (lf 95118293049477)) (node (lf 11585104751532957909018) (lf 14227816532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944727638820388896) (lf 1130534358420930582) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424599) (lf 7674584207470803320854) (lf 3424599) (lf 3424599))) (node (node (lf 2214797333) (lf 8412616103305648078876) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 8486511180285328752694) (lf 13624729795) (lf 13624729795)) (node (lf 893029) (lf 1130517867088445482) (lf 893029) (lf 893029)) (node (lf 9060024344) (lf 101166075904032) (lf 9060024344) (lf 9060024344))) (node (node (lf 125905692565667) (lf 954873077803057192) (lf 125905692565667) (lf 125905692565667)) (node (lf 6241738821) (lf 9371981922920320254016) (lf 6241738821) (lf 6241738821)) (node (lf 7986667575) (lf 6051225687487578062860) (lf 7986667575) (lf 7986667575)) (node (lf 13422878792) (lf 936838888755429412) (lf 13422878792) (lf 13422878792))) (node (node (lf 516145) (lf 9371846803936382615596) (lf 516145) (lf 516145)) (node (lf 66526426882133) (lf 1035953265466703962) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 855765297221861396) (lf 3195149) (lf 3195149)) (node (lf 1144037459983581280) (lf 891820490707484740) (lf 1144037459983581280) (lf 1144037459983581280))))) (node (node (node (node (lf 1597573) (lf 11543085080) (lf 7674728344649111994430) (lf 1597573)) (node (lf 12550856883) (lf 1116987273641803820) (lf 12550856883) (lf 12550856883)) (node (lf 123709622493385) (lf 9372063008604333998182) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277089) (lf 6494019607249497178132) (lf 3277089) (lf 3277089))) (node (node (lf 1204243) (lf 136347495776280) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 125359358771296) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076771388835266596) (lf 108859503460384) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506533) (lf 891813891356016662) (lf 3506533) (lf 3506533))) (node (node (lf 15944730714125) (lf 85769021243420) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404100) (lf 102260621885498) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941681) (lf 138003206307928) (lf 1941681) (lf 1941681)) (node (lf 85770966990876) (lf 111063023042592) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 2751782949) (lf 7114276904) (lf 2751782949) (lf 2751782949)) (node (lf 15101206735) (lf 8412724213885960978504) (lf 15101206735) (lf 15101206735)) (node (lf 1007723) (lf 7969732107153134878732) (lf 1007723) (lf 1007723)) (node (lf 954863185889493046) (lf 7453367402570055188518) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 565253) (lf 16643981336) (lf 8781587036667273412678) (lf 565253)) (node (lf 105015777091751) (lf 109963645616186) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 1130485979774369812) (lf 1810525) (lf 1810525)) (node (lf 3522875) (lf 855765299369590804) (lf 3522875) (lf 3522875))) (node (node (lf 10182728842672787832836) (lf 100066027552796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 140200551866527) (lf 837769592289312822) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911047) (lf 1130507971080994852) (lf 16040911047) (lf 16040911047)) (node (lf 3506547) (lf 7969903249436533407766) (lf 3506547) (lf 3506547))) (node (node (lf 10671579287) (lf 94563771711528) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 1144016568390074426) (lf 4899528773) (lf 4899528773)) (node (lf 2007219) (lf 1130534361642156102) (lf 2007219) (lf 2007219)) (node (lf 94567328481320) (lf 972891874627551264) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 1144030862041071700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1810621) (lf 7305793435686459179020) (lf 1810621) (lf 1810621)) (node (lf 1008916276754251848) (lf 7453367404769078444074) (lf 1008916276754251848) (lf 1008916276754251848)))) (node (node (node (lf 145138219417604) (lf 1144019866924613656) (lf 145138219417604) (lf 145138219417604)) (node (lf 9076653869361651826838) (lf 136352327729216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 1130496975025029142) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457357) (lf 738672804677025814) (lf 3457357) (lf 3457357))) (node (node (lf 1252047979033059346) (lf 7379535384781250838556) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 869299194305118384) (lf 8486457137089800208438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136354878750920) (lf 1103500667102363686) (lf 136354878750920) (lf 136354878750920)) (node (lf 3473789) (lf 828753601236353050) (lf 3473789) (lf 3473789))) (node (node (lf 11476967587) (lf 16643981352) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1008911876090413120) (lf 14027399365) (lf 14027399365)) (node (lf 2007269) (lf 7010429357724455305228) (lf 2007269) (lf 2007269)) (node (lf 94567328825388) (lf 891813892295540772) (lf 94567328825388) (lf 94567328825388))) (node (node (lf 103915728511117) (lf 8486340038001930223660) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775721031) (lf 1117015860944044118) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 6493947549655459119124) (lf 3260675) (lf 3260675)) (node (lf 9329000534) (lf 7453376415266868084784) (lf 9329000534) (lf 9329000534)))) (node (node (node (lf 774704907479523466) (lf 123151745466392) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103916399583387) (lf 14227947604) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101296848) (lf 1130496975293464602) (lf 15101296848) (lf 15101296848)) (node (lf 3359067) (lf 7231871356900223533078) (lf 3359067) (lf 3359067))) (node (node (lf 50031738724379) (lf 9371846795140289593372) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 9150620988537844842550) (lf 15235375299) (lf 15235375299)) (node (lf 1941677) (lf 1130507971886301232) (lf 1941677) (lf 1941677)) (node (lf 1138712) (lf 90166262005792) (lf 1138712) (lf 1138712))) (node (node (lf 1026915284114751620) (lf 1026930672914726952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315529797) (lf 954873077937373256) (lf 7315529797) (lf 7315529797)) (node (lf 17114783975) (lf 828747003226963980) (lf 17114783975) (lf 17114783975)) (node (lf 1138774) (lf 7453250308979743342630) (lf 1138774) (lf 1138774))) (node (node (lf 909355) (lf 9150539918246993887276) (lf 909355) (lf 909355)) (node (lf 53332287348761) (lf 1117019159478976602) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 972858889278324756) (lf 3195157) (lf 3195157)) (node (lf 10469212184) (lf 107764488323140) (lf 10469212184) (lf 10469212184))))) (node (node (node (node (lf 1597575) (lf 1116987273641295896) (lf 7674737355146901635140) (lf 1597575)) (node (lf 12550824083) (lf 105565330604086) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454554312) (lf 137998104789004) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3457321) (lf 7010555462912068419604) (lf 3457321) (lf 3457321))) (node (node (lf 3422740499) (lf 10469310492) (lf 3422740499) (lf 3422740499)) (node (lf 69823350956087) (lf 139653010145376) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676933) (lf 134704670638112) (lf 15906676933) (lf 15906676933)) (node (lf 3424615) (lf 101165136855062) (lf 3424615) (lf 3424615))) (node (node (lf 103914386186389) (lf 8486511165991677591580) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468220762355195970) (lf 1144016568389910586) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1007735) (lf 1130514569895690302) (lf 1007735) (lf 1007735)) (node (lf 10470121500) (lf 130854232637472) (lf 10470121500) (lf 10470121500))) (node (node (lf 1400875) (lf 1035951066443415592) (lf 1400875) (lf 1400875)) (node (lf 1008921229322158224) (lf 9371954905720602493000) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056379) (lf 828755799320117260) (lf 2056379) (lf 2056379)) (node (lf 100064887128118) (lf 8781559997477323096102) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 4630683653) (lf 900819985864507416) (lf 7969930299621600002122) (lf 4630683653)) (node (lf 135802102669479) (lf 125356808634426) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 1103472078591655956) (lf 6241869853) (lf 6241869853)) (node (lf 3440961) (lf 882786897133862932) (lf 3440961) (lf 3440961))) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019871287689374) (lf 8486367065097252634678) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15503777959) (lf 137999715909668) (lf 15503777959) (lf 15503777959)) (node (lf 3408249) (lf 738675003700281370) (lf 3408249) (lf 3408249))) (node (node (lf 35736342732825) (lf 1144008871808172072) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852101) (lf 900825484630753344) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023603) (lf 138002668699728) (lf 2023603) (lf 2023603)) (node (lf 105562176487464) (lf 828753601907441700) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 1144030862041104468) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093884496544902529118) (lf 675621310113693716) (lf 14093884496544902529118) (lf 14093884496544902529118)) (node (lf 1117002668079775816) (lf 909820589526040618) (lf 1117002668079775816) (lf 1117002668079775816)))) (node (node (node (lf 1155211) (lf 1008916274136809496) (lf 1155211) (lf 1155211)) (node (lf 136352328261814) (lf 13422510152) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1130507970141470742) (lf 1843297) (lf 1843297)) (node (lf 3342673) (lf 101165136347158) (lf 3342673) (lf 3342673))) (node (node (lf 100065692762246) (lf 8486367050803601473564) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115490054320) (lf 1008906378532274230) (lf 106115490054320) (lf 106115490054320)) (node (lf 109412288176133265261609034) (lf 1130500274902138922) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3383707) (lf 882806692369694746) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 900819985864507432) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1144019866924793920) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495)) (node (lf 94567328989228) (lf 101166076379172) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 6936768500368374268044) (lf 8412580083304722071596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 1144040757645852758) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 7305604288900155785236) (lf 3383707) (lf 3383707)) (node (lf 139647305891926) (lf 972874282844225584) (lf 139647305891926) (lf 139647305891926)))) (node (node (node (lf 1302673) (lf 139646433148952) (lf 1302673) (lf 1302673)) (node (lf 9224227824150620029082) (lf 15033172054) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181475939) (lf 1130512368456482842) (lf 7181475939) (lf 7181475939)) (node (lf 3490139) (lf 7969741119849947774998) (lf 3490139) (lf 3490139))) (node (node (lf 1270064576834265106) (lf 8486457122796149047324) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 5704851525) (lf 8486367067296275890234) (lf 5704851525) (lf 5704851525)) (node (lf 8523735147) (lf 1130514568956166192) (lf 8523735147) (lf 8523735147)) (node (lf 109960491499544) (lf 909818389160312864) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 1368103) (lf 1026937269984591912) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802430476) (lf 9150539933640156676168) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2039929) (lf 7674539165976971395084) (lf 2039929) (lf 2039929)) (node (lf 15033524320) (lf 7453277330577507614758) (lf 15033524320) (lf 15033524320))) (node (node (lf 1450033) (lf 1035922479141011500) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 8486529217773582450784) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 828752501322055700) (lf 3211543) (lf 3211543)) (node (lf 85767946993688) (lf 972886383511928902) (lf 85767946993688) (lf 85767946993688)))))) (node (node (node (node (node (lf 548869) (lf 1116978477548142616) (lf 1071967774337515594) (lf 548869)) (node (lf 106114751766673) (lf 94565114265644) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865689) (lf 1144037459111002208) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 828753600833699860) (lf 3162395) (lf 3162395))) (node (node (lf 1695879) (lf 1035951066443415576) (lf 1695879) (lf 1695879)) (node (lf 12685107373) (lf 17046683734) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 134701180551200) (lf 15504007363) (lf 15504007363)) (node (lf 3440993) (lf 765694406333644822) (lf 3440993) (lf 3440993))) (node (node (lf 711654513434574986) (lf 1008892084881113116) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377215173) (lf 900822187169611834) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958125) (lf 1130534360165761072) (lf 1958125) (lf 1958125)) (node (lf 123154362794008) (lf 909820588183601184) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 10847144912192706764834) (lf 125351037157416) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 16040714443) (lf 1117002666804428872) (lf 16040714443) (lf 16040714443)) (node (lf 16712130777) (lf 855760899175350284) (lf 16712130777) (lf 16712130777)) (node (lf 1106026) (lf 909828290939273254) (lf 1106026) (lf 1106026)))) (node (node (node (lf 1597587) (lf 14227767320) (lf 8781587035567761784900) (lf 1597587)) (node (lf 11437512784544503578662) (lf 123157516910646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554312) (lf 1130507969470382092) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3408183) (lf 855785094202769428) (lf 3408183) (lf 3408183))) (node (node (lf 10403111059) (lf 1008892084880736284) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405495) (lf 15435907174) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 1103475378200330276) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 7969876227838769135638) (lf 3457387) (lf 3457387))) (node (node (lf 121506572181645) (lf 1026906484061798428) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486430125394151096454) (lf 1116994970223067194) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007699) (lf 1103490773510832196) (lf 1007699) (lf 1007699)) (node (lf 85771235803164) (lf 909835981346619424) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 102815948431523) (lf 136347495776296) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151123) (lf 1117002666804592712) (lf 5839151123) (lf 5839151123)) (node (lf 2056413) (lf 7969786150348663422988) (lf 2056413) (lf 2056413)) (node (lf 1116994971498381370) (lf 7453277332776530870314) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 13221666949) (lf 1144016568389681176) (lf 13221666949) (lf 13221666949)) (node (lf 135802505322663) (lf 116561118134336) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820701) (lf 1103500665894404116) (lf 6241820701) (lf 6241820701)) (node (lf 3227975) (lf 8781541973183208931348) (lf 3227975) (lf 3227975))) (node (node (lf 954848892909928580) (lf 126454307012636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 8265042165009354391606) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040039) (lf 134702523793446) (lf 2040039) (lf 2040039)) (node (lf 3539321) (lf 891797393312579610) (lf 3539321) (lf 3539321))) (node (node (lf 1297089471455658008) (lf 14227767336) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 114912455614661) (lf 9150485886046581620800) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763)) (node (lf 9329000488) (lf 7453250307880231714852) (lf 9329000488) (lf 9329000488))) (node (node (lf 97318390292621) (lf 7379517379178834346028) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 1144030862041235540) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204511772862) (lf 7453160227091591118868) (lf 140204511772862) (lf 140204511772862)) (node (lf 116557561413716) (lf 972878686393663536) (lf 116557561413716) (lf 116557561413716)))) (node (node (node (lf 3020136461) (lf 116554004594712) (lf 3020136461) (lf 3020136461)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 1103500666028621846) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 6493992586751244533782) (lf 3490133) (lf 3490133))) (node (node (lf 2214797335) (lf 900805693153017884) (lf 2214797335) (lf 2214797335)) (node (lf 13624713411) (lf 1116992771199811638) (lf 13624713411) (lf 13624713411)) (node (lf 7315742821) (lf 909820591069544490) (lf 7315742821) (lf 7315742821)) (node (lf 3539327) (lf 7674737332057157451802) (lf 3539327) (lf 3539327))) (node (node (lf 1351717) (lf 1008911876090232872) (lf 1351717) (lf 1351717)) (node (lf 113263322349706) (lf 9150593972437638709312) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800631) (lf 7231799293808627335180) (lf 8523800631) (lf 8523800631)) (node (lf 12483354682) (lf 7674737337554715590692) (lf 12483354682) (lf 12483354682))) (node (node (lf 8707709976289488437388) (lf 8265042159511796252716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777753) (lf 123152416637018) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 747678904554356756) (lf 3293449) (lf 3293449)) (node (lf 136348770959450) (lf 972881985465417790) (lf 136348770959450) (lf 136348770959450))))) (node (node (node (node (lf 1138821) (lf 5771690008) (lf 1071975470918910040) (lf 1138821)) (node (lf 105564995944592) (lf 1026915280154820652) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426767385) (lf 1144039658134257764) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 7453232284685629177876) (lf 3178785) (lf 3178785))) (node (node (lf 14026940557) (lf 126450951569432) (lf 14026940557) (lf 14026940557)) (node (lf 12684992669) (lf 868442) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426180) (lf 16443179040) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391845) (lf 7969786155846221561878) (lf 3391845) (lf 3391845))) (node (node (lf 1286173) (lf 1008892084881145884) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 8412670162993851039802) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958065) (lf 138002266783818) (lf 1958065) (lf 1958065)) (node (lf 136348502523928) (lf 104465953177632) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 1035927981061849222) (lf 139646433148968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510223433) (lf 109958277054536) (lf 6510223433) (lf 6510223433)) (node (lf 1121531563521802424) (lf 972854491231813644) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 17046757502) (lf 1071957877524906022) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 106501) (lf 15301640216) (lf 909835982688829510) (lf 106501)) (node (lf 105015777091763) (lf 136351656640566) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357961242) (lf 1130534357749841932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391803) (lf 972878684514615316) (lf 3391803) (lf 3391803))) (node (node (lf 14161240211) (lf 7379472334386467536924) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117023) (lf 17046683754) (lf 140200686117023) (lf 140200686117023)) (node (lf 13208400242012120989734) (lf 134702523777060) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391859) (lf 7969885235038023893014) (lf 3391859) (lf 3391859))) (node (node (lf 990895282651873420) (lf 1144000075715657756) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1646665) (lf 9371954898024021098554) (lf 1646665) (lf 1646665)) (node (lf 111830139851395718072385586) (lf 1130517868967493702) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85771235967004) (lf 1071965570347876384) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 837764100167843978) (lf 102266124582956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1744981) (lf 1008922871206690900) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 909828289194442764) (lf 2007229) (lf 2007229)) (node (lf 1144019867529101376) (lf 972878685991010346) (lf 1144019867529101376) (lf 1144019867529101376)))) (node (node (node (lf 1368199) (lf 1008911876090232856) (lf 1368199) (lf 1368199)) (node (lf 9076653869361651925158) (lf 125357211287616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 1103472078725873686) (lf 14832803997) (lf 14832803997)) (node (lf 3457353) (lf 8781623037976501747732) (lf 3457353) (lf 3457353))) (node (node (lf 1252030384833749010) (lf 7379517370382741323804) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 106115691421873) (lf 9371846809433940754486) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876169) (lf 1130512369261789222) (lf 1876169) (lf 1876169)) (node (lf 3391869) (lf 6493992588950267789338) (lf 3391869) (lf 3391869))) (node (node (lf 2617548835) (lf 15301640232) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 954868681233039424) (lf 14027399367) (lf 14027399367)) (node (lf 958565) (lf 6272559594774731063308) (lf 958565) (lf 958565)) (node (lf 11543863340) (lf 7969786163542802956324) (lf 11543863340) (lf 11543863340))) (node (node (lf 130303739125901) (lf 837764094462738476) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 7114276950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 6051225691885624573972) (lf 3195139) (lf 3195139)) (node (lf 9328869462) (lf 7969849220534656024624) (lf 9328869462) (lf 9328869462)))) (node (node (node (lf 6346382602072256233604) (lf 1117009263874179096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11585104749883086422042) (lf 123159530176596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890961617) (lf 137999044313114) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490135) (lf 7969732112650693017622) (lf 3490135) (lf 3490135))) (node (node (lf 5972893717) (lf 8486403079600620503068) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 9150593966940080570422) (lf 14161600707) (lf 14161600707)) (node (lf 7315693613) (lf 138000118562858) (lf 7315693613) (lf 7315693613)) (node (lf 94567060045848) (lf 891802890870751264) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 125905692565637) (lf 109956934729768) (lf 125905692565637) (lf 125905692565637)) (node (lf 7315480645) (lf 1116998268758081600) (lf 7315480645) (lf 7315480645)) (node (lf 17114800375) (lf 6125012663782550487052) (lf 17114800375) (lf 17114800375)) (node (lf 13422911560) (lf 972867685774458916) (lf 13422911560) (lf 13422911560))) (node (node (lf 909361) (lf 954857684774584364) (lf 909361) (lf 909361)) (node (lf 48934106603545) (lf 125351439925338) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 882786895388737556) (lf 3244301) (lf 3244301)) (node (lf 1117019160754192486) (lf 909834889216999492) (lf 1117019160754192486) (lf 1117019160754192486))))) (node (node (node (node (lf 1138823) (lf 837764092583575576) (lf 7674737351848366751806) (lf 1138823)) (node (lf 12282388643) (lf 1144008871808679980) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 1144050653250650218) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195173) (lf 7010528441314304147476) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 139646433312792) (lf 1543675923) (lf 1543675923)) (node (lf 4362592315) (lf 126458870415456) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382180388) (lf 134703462531104) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3539301) (lf 909828289865531414) (lf 3539301) (lf 3539301))) (node (node (lf 18143888187405) (lf 1116978477548650524) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1008908577555529786) (lf 1630279) (lf 1630279)) (node (lf 15906513073) (lf 16845832286) (lf 15906513073) (lf 15906513073)) (node (lf 774704906874748956) (lf 114361557975072) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 3288670247) (lf 136347495645224) (lf 3288670247) (lf 3288670247)) (node (lf 15101206729) (lf 8486511190180933402696) (lf 15101206729) (lf 15101206729)) (node (lf 1007707) (lf 8781388846397831544844) (lf 1007707) (lf 1007707)) (node (lf 100064618528822) (lf 7969876236634862157862) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 1409392645) (lf 17046683672) (lf 972886377472131142) (lf 1409392645)) (node (lf 105015777091735) (lf 12482953274) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321755) (lf 693635714730115092) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935))) (node (node (lf 83418980732527781374738436) (lf 102265050841116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200551833759) (lf 8486340043499488362550) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911015) (lf 1103490771363348516) (lf 16040911015) (lf 16040911015)) (node (lf 3539315) (lf 7969930271034297679894) (lf 3539315) (lf 3539315))) (node (node (lf 12819095707) (lf 1008900880973791272) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 9372062984415078187066) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056439) (lf 1130517869235929162) (lf 2056439) (lf 2056439)) (node (lf 1105960) (lf 118753564753952) (lf 1105960) (lf 1105960))) (node (node (lf 26941055131661) (lf 11543429164) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237843) (lf 1008922871206723668) (lf 121510599237843) (lf 121510599237843)) (node (lf 1126034063100707004) (lf 7674737324360576057356) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 1035937874518523976) (lf 7674737340853250474026) (lf 1035937874518523976) (lf 1035937874518523976)))) (node (node (node (lf 145140366901252) (lf 954873077803057176) (lf 145140366901252) (lf 145140366901252)) (node (lf 9076653868811560468630) (lf 139650862661696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 1130500273559961622) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490125) (lf 747680004065984534) (lf 3490125) (lf 3490125))) (node (node (lf 100615985488019) (lf 7379562406379015110684) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115624304824) (lf 954863183674900534) (lf 106115624304824) (lf 106115624304824)) (node (lf 61030076801099) (lf 134701315244070) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506557) (lf 828755800259641370) (lf 3506557) (lf 3506557))) (node (node (lf 12013838499) (lf 17046683688) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 1026926274868330560) (lf 14564270277) (lf 14564270277)) (node (lf 2007253) (lf 7231790286609372577804) (lf 2007253) (lf 2007253)) (node (lf 94567328858156) (lf 909828290805055524) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 130304007577741) (lf 837764095804915756) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 1144037459110920278) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 828747003763834900) (lf 3449251) (lf 3449251)) (node (lf 136348502523990) (lf 7674737344151785357360) (lf 136348502523990) (lf 136348502523990)))) (node (node (node (lf 774704907278172292) (lf 125351037157400) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015911276699) (lf 136353669906516) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101264080) (lf 1130500273828397082) (lf 15101264080) (lf 15101264080)) (node (lf 3391835) (lf 7305658333195195957270) (lf 3391835) (lf 3391835))) (node (node (lf 50031738707987) (lf 954848888681562140) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 9371981917422762115126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676909) (lf 1103489672657010736) (lf 15906676909) (lf 15906676909)) (node (lf 100064618266648) (lf 792724797103849504) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 125355399856260) (lf 1117002666804314152) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436383245) (lf 8265096218100487585864) (lf 5436383245) (lf 5436383245)) (node (lf 17114783927) (lf 7010456379322219577356) (lf 17114783927) (lf 17114783927)) (node (lf 1106010) (lf 7969759143044550311974) (lf 1106010) (lf 1106010))) (node (node (lf 516135) (lf 9371900847131911159852) (lf 516135) (lf 516135)) (node (lf 66526426882121) (lf 136347495776346) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227925) (lf 81370168950804) (lf 3227925) (lf 3227925)) (node (lf 819740897712504856) (lf 1071964475802632260) (lf 819740897712504856) (lf 819740897712504856))))) (node (node (node (node (lf 1204363) (lf 12214255640) (lf 7969885260326791331908) (lf 1204363)) (node (lf 837769598262853778) (lf 109963377180726) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123159866671304) (lf 1130494775330652172) (lf 123159866671304) (lf 123159866671304)) (node (lf 3391789) (lf 7231916391796985692180) (lf 3391789) (lf 3391789))) (node (node (lf 10134659219) (lf 837755296490520604) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 126459138850916) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 16845094944) (lf 15906676901) (lf 15906676901)) (node (lf 3457383) (lf 1071957876451164182) (lf 3457383) (lf 3457383))) (node (node (lf 121506572230805) (lf 1008892085552283676) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468229558448218178) (lf 1008908577555562554) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 974947) (lf 1130517868430622782) (lf 974947) (lf 974947)) (node (lf 819740903416971292) (lf 891817184522125344) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 3959791659) (lf 1117015860944044072) (lf 3959791659) (lf 3959791659)) (node (lf 1728595) (lf 1026930673317609544) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 7453250294686092181516) (lf 1007725) (lf 1007725)) (node (lf 1144014369970962486) (lf 7969930279830390702118) (lf 1144014369970962486) (lf 1144014369970962486)))) (node (node (node (lf 10000375941) (lf 954863182198259736) (lf 972888576495386698) (lf 10000375941)) (node (lf 105015642841255) (lf 126456320278586) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321749) (lf 1130494775867523092) (lf 6510321749) (lf 6510321749)) (node (lf 3506497) (lf 7453376399873705295892) (lf 3506497) (lf 3506497))) (node (node (lf 85771907383428) (lf 10469687324) (lf 85771907383428) (lf 85771907383428)) (node (lf 1144019871287656606) (lf 9150449851752004452406) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 131407143297191) (lf 1130534359360454692) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424633) (lf 747682203089240090) (lf 3424633) (lf 3424633))) (node (node (lf 53328528777241) (lf 12214255656) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416069) (lf 8265042170506912530496) (lf 5436416069) (lf 5436416069)) (node (lf 2056419) (lf 1130534362313244752) (lf 2056419) (lf 2056419)) (node (lf 109960223064104) (lf 7305658340891777351716) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 11068532859376786292772) (lf 126455380754476) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510330785941) (lf 9150593983432754987092) (lf 121510330785941) (lf 121510330785941)) (node (lf 14093884496544902529086) (lf 6493929535256949604372) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 1144024265575612488) (lf 855785096081817648) (lf 1144024265575612488) (lf 1144024265575612488)))) (node (node (node (lf 1269899) (lf 1026930672914726936) (lf 1269899) (lf 1269899)) (node (lf 136352328261814) (lf 123158724870216) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690051105) (lf 1103489670912180246) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375445) (lf 891795194289324054) (lf 3375445) (lf 3375445))) (node (node (lf 100066162565254) (lf 864776897476165660) (lf 100066162565254) (lf 100066162565254)) (node (lf 1597507) (lf 1026920777310191670) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609002) (lf 138001058709546) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408255) (lf 891813891624452122) (lf 3408255) (lf 3408255))) (node (node (lf 15235080355) (lf 100061329932328) (lf 15235080355) (lf 15235080355)) (node (lf 7181393995) (lf 1008911876090445888) (lf 7181393995) (lf 7181393995)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479)) (node (lf 1116987274916986924) (lf 1071957877390688292) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 8707709976289488486564) (lf 8486367059599694495788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65427317907479) (lf 136347495776342) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178761) (lf 7674539170375017906196) (lf 3178761) (lf 3178761)) (node (lf 123154631229530) (lf 882809992917844030) (lf 123154631229530) (lf 123154631229530)))) (node (node (node (lf 1695889) (lf 123151745499160) (lf 1695889) (lf 1695889)) (node (lf 9224227824150619963546) (lf 15301640278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 1130514567479771162) (lf 7181492323) (lf 7181492323)) (node (lf 3162463) (lf 747680007824130070) (lf 3162463) (lf 3162463))) (node (node (lf 102815008792731) (lf 954848890023739420) (lf 102815008792731) (lf 102815008792731)) (node (lf 6778593349) (lf 7822320309438543102010) (lf 6778593349) (lf 6778593349)) (node (lf 17114718439) (lf 1130517867491098672) (lf 17114718439) (lf 17114718439)) (node (lf 116557561364504) (lf 972868784883023904) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 3691323431) (lf 1035944469373550632) (lf 3691323431) (lf 3691323431)) (node (lf 14027448523) (lf 9371900862525073948744) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583256) (lf 7969687071156861091852) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 15301927012) (lf 7969786164642314584102) (lf 15301927012) (lf 15301927012))) (node (node (lf 3288703017) (lf 1116987273641639980) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769429) (lf 1026943867457142880) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 7231862348601457147924) (lf 3227927) (lf 3227927)) (node (lf 1008892084880637976) (lf 108863999950918) (lf 1008892084880637976) (lf 1008892084880637976)))))) (node (node (node (node (node (lf 548883) (lf 1144000075715018776) (lf 972891881070067792) (lf 548883)) (node (lf 12953460909) (lf 1116987273641672748) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 9372063005305799114848) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 7010510426915794632724) (lf 3195163) (lf 3195163))) (node (node (lf 1695903) (lf 123152416636952) (lf 1695903) (lf 1695903)) (node (lf 12685107357) (lf 15033172058) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 137999849668640) (lf 15504007331) (lf 15504007331)) (node (lf 3490145) (lf 7231916392896497319958) (lf 3490145) (lf 3490145))) (node (node (lf 837756402579759242) (lf 85769021210652) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125908377182341) (lf 9150485882748046737466) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960209) (lf 138001461477438) (lf 16040960209) (lf 16040960209)) (node (lf 123154631229464) (lf 972870983906312224) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 127005875298467) (lf 126450683002920) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1144024264971305032) (lf 16040714439) (lf 16040714439)) (node (lf 16712130745) (lf 882782497342226444) (lf 16712130745) (lf 16712130745)) (node (lf 1138794) (lf 936849888703545382) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1597603) (lf 704536) (lf 972885277960503364) (lf 1597603)) (node (lf 11437512784544503578646) (lf 125356540198966) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189259) (lf 1103490769752735756) (lf 52233044189259) (lf 52233044189259)) (node (lf 3424567) (lf 882806691967041556) (lf 3424567) (lf 3424567))) (node (node (lf 12013723795) (lf 1116978477548240924) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 136354877866086) (lf 140200686117051) (lf 140200686117051)) (node (lf 13208400242012121219142) (lf 1130496975964553252) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3285391) (lf 882787996645490710) (lf 3285391) (lf 3285391))) (node (node (lf 846763051944411276) (lf 9371972895929856196636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035937878814244998) (lf 1144016568389943354) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811091) (lf 1103500669115629636) (lf 811091) (lf 811091)) (node (lf 85771235835932) (lf 936857579513495584) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 837764100167843978) (lf 139646433312808) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 1144024264971468872) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 855785093665898508) (lf 2056381) (lf 2056381)) (node (lf 1144016569262653498) (lf 7969786166841337839658) (lf 1144016569262653498) (lf 1144016569262653498)))) (node (node (node (lf 13221798021) (lf 900825483422728216) (lf 13221798021) (lf 13221798021)) (node (lf 135802505322647) (lf 12885606464) (lf 135802505322647) (lf 135802505322647)) (node (lf 761885) (lf 972858891627593748) (lf 761885) (lf 761885)) (node (lf 3260743) (lf 7969903248337021779988) (lf 3260743) (lf 3260743))) (node (node (lf 116558702747780) (lf 10469851164) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926223028256) (lf 8412616117599299239990) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892553) (lf 138001058676774) (lf 1892553) (lf 1892553)) (node (lf 3187075) (lf 936833390257373210) (lf 3187075) (lf 3187075))) (node (node (lf 1297089473536073756) (lf 704552) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 119310502125765) (lf 9371846814931498893376) (lf 119310502125765) (lf 119310502125765)) (node (lf 1728691) (lf 666609712812425228) (lf 1728691) (lf 1728691)) (node (lf 136348502523944) (lf 7969759141945038684196) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 130304007577771) (lf 7822239236948668891180) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510330671253) (lf 9372062998708729348180) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204511707326) (lf 7674521155976508391444) (lf 140204511707326) (lf 140204511707326)) (node (lf 1008922874092453972) (lf 101166881685552) (lf 1008922874092453972) (lf 1008922874092453972)))) (node (node (node (lf 1206988891270258692) (lf 1008922871206674456) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 34638576050203) (lf 139651399532616) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517712) (lf 1130522263792844822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359063) (lf 828752501456273430) (lf 3359063) (lf 3359063))) (node (node (lf 48930482233367) (lf 900805693421453340) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161584323) (lf 1144014369366687798) (lf 14161584323) (lf 14161584323)) (node (lf 893035) (lf 909820591472197674) (lf 893035) (lf 893035)) (node (lf 85770966892568) (lf 747687700647411744) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 55528357437477) (lf 1026926274868150312) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436432453) (lf 1026926275271098432) (lf 5436432453) (lf 5436432453)) (node (lf 7986798679) (lf 7305586270103599759372) (lf 7986798679) (lf 7986798679)) (node (lf 12483387450) (lf 7969885242734605287460) (lf 12483387450) (lf 12483387450))) (node (node (lf 401451) (lf 900814490588217388) (lf 401451) (lf 401451)) (node (lf 53332287348821) (lf 1117015860944044122) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 792714901499150356) (lf 3326217) (lf 3326217)) (node (lf 139647305891930) (lf 104465953439806) (lf 139647305891930) (lf 139647305891930))))) (node (node (node (node (lf 1204357) (lf 123151745089560) (lf 130854232637534) (lf 1204357)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 103971162662587912732344344) (lf 9372063007504822370404) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211553) (lf 7969741118750436147220) (lf 3211553) (lf 3211553))) (node (node (lf 14027202705) (lf 1117019159478976536) (lf 14027202705) (lf 14027202705)) (node (lf 864795044787617948) (lf 16643981402) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13134604257418382426148) (lf 12349038624) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424613) (lf 855785094336987158) (lf 3424613) (lf 3424613))) (node (node (lf 18143888236565) (lf 1026906483659063324) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 8486457139288823463994) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040730801) (lf 138002669437008) (lf 16040730801) (lf 16040730801)) (node (lf 139647037456408) (lf 107764488110112) (lf 139647037456408) (lf 139647037456408))) (node (node (lf 126456052375686) (lf 123151745499176) (lf 126456052375686) (lf 126456052375686)) (node (lf 184724396580936) (lf 1117002666804461640) (lf 184724396580936) (lf 184724396580936)) (node (lf 2056315) (lf 828752500785184780) (lf 2056315) (lf 2056315)) (node (lf 837769595577647158) (lf 7453340380972290916390) (lf 837769595577647158) (lf 837769595577647158)))) (node (node (node (lf 172037) (lf 15435874328) (lf 8781560015069509140550) (lf 172037)) (node (lf 101717107957927) (lf 139650191573046) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1103464382010146836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440955) (lf 101165002637332) (lf 3440955) (lf 3440955))) (node (node (lf 1220629) (lf 774704903854850076) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 139654620758136) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007367) (lf 101166076616740) (lf 15504007367) (lf 15504007367)) (node (lf 3424627) (lf 891795195900248086) (lf 3424627) (lf 3424627))) (node (node (lf 8117414155484147122316) (lf 9372062967922403770396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453701) (lf 1026922976736215098) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023669) (lf 1103500669249847366) (lf 2023669) (lf 2023669)) (node (lf 1116978478823964700) (lf 972888576092618784) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 102266058326154) (lf 105564659515436) (lf 102266058326154) (lf 102266058326154)) (node (lf 102762974726248130400632900) (lf 116555346788436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941725) (lf 936849886958714892) (lf 1941725) (lf 1941725)) (node (lf 109960223178824) (lf 7453340383171314171946) (lf 109960223178824) (lf 109960223178824)))) (node (node (node (lf 1630343) (lf 105560230330392) (lf 1630343) (lf 1630343)) (node (lf 9076653869361651925142) (lf 126456722931776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135106716) (lf 1130493676490096662) (lf 123160135106716) (lf 123160135106716)) (node (lf 3490121) (lf 6125012669280108625942) (lf 3490121) (lf 3490121))) (node (node (lf 1252047977019793426) (lf 8486322014807327686684) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 106115691389105) (lf 8265096208204882935862) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711983305) (lf 1130514568285077542) (lf 16711983305) (lf 16711983305)) (node (lf 3416479) (lf 828752501724708890) (lf 3416479) (lf 3416479))) (node (node (lf 2885984291) (lf 15435874344) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 9150539929242110165056) (lf 14564270279) (lf 14564270279)) (node (lf 958549) (lf 6493920523659648335884) (lf 958549) (lf 958549)) (node (lf 837764098019508268) (lf 855785095276511268) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 103915728511141) (lf 837764094731173932) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002017000365523092) (lf 136347495645270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 6125012668180596998164) (lf 3219847) (lf 3219847)) (node (lf 123154362794070) (lf 7305793455477668479024) (lf 123154362794070) (lf 123154362794070)))) (node (node (node (lf 702640716170477700) (lf 1144030862041055256) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105016045559979) (lf 125358553464916) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709823844560) (lf 1130493676758532122) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178841) (lf 6494001593950499291158) (lf 3178841) (lf 3178841))) (node (node (lf 5972959257) (lf 900805694495195164) (lf 5972959257) (lf 5972959257)) (node (lf 15235342531) (lf 8486529194683838267446) (lf 15235342531) (lf 15235342531)) (node (lf 892973) (lf 1130534359763107882) (lf 892973) (lf 892973)) (node (lf 94567328481304) (lf 909817289648668704) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 94569074278532) (lf 109957203165224) (lf 94569074278532) (lf 94569074278532)) (node (lf 5033730061) (lf 1144019866924957760) (lf 5033730061) (lf 5033730061)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791)) (node (lf 14228185172) (lf 828755801064947750) (lf 14228185172) (lf 14228185172))) (node (node (lf 352295) (lf 954857685043019820) (lf 352295) (lf 352295)) (node (lf 53332287348809) (lf 1144039658134208602) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 891794094777696276) (lf 3260685) (lf 3260685)) (node (lf 136348770959466) (lf 936856486981271620) (lf 136348770959466) (lf 136348770959466))))) (node (node (node (node (lf 1204359) (lf 900814488306286616) (lf 972881979425620030) (lf 1204359)) (node (lf 12282388627) (lf 9372062976718496792620) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026697) (lf 1103463281961631756) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260711) (lf 7453250299084138692628) (lf 3260711) (lf 3260711))) (node (node (lf 1812111379) (lf 1144050653250650136) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 15033253984) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789637) (lf 138002265882656) (lf 15369789637) (lf 15369789637)) (node (lf 3359079) (lf 936849887629803542) (lf 3359079) (lf 3359079))) (node (node (lf 51129505521677) (lf 1144000075715526684) (lf 51129505521677) (lf 51129505521677)) (node (lf 47833655337027) (lf 102261695627322) (lf 47833655337027) (lf 47833655337027)) (node (lf 1712305) (lf 138004682702958) (lf 1712305) (lf 1712305)) (node (lf 774704907143184412) (lf 118759604551712) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 3288670245) (lf 139646433181736) (lf 3288670245) (lf 3288670245)) (node (lf 14027399313) (lf 1008916274808094792) (lf 14027399313) (lf 14027399313)) (node (lf 1007675) (lf 828753600296828940) (lf 1007675) (lf 1007675)) (node (lf 100064886964278) (lf 7674737338654227218470) (lf 100064886964278) (lf 100064886964278)))) (node (node (node (lf 2483134469) (lf 837769590141796376) (lf 8781623065464292442182) (lf 2483134469)) (node (lf 135802505339063) (lf 12482986042) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869909) (lf 1130488178797658132) (lf 6241869909) (lf 6241869909)) (node (lf 3375425) (lf 7674728321559367811092) (lf 3375425) (lf 3375425))) (node (node (lf 10182981046451145187332) (lf 105563585773596) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 864796144299327646) (lf 9150422830154240180278) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16577781959) (lf 1130514568150859812) (lf 16577781959) (lf 16577781959)) (node (lf 3252619) (lf 972859989193064470) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 1026915279751708712) (lf 12819095703) (lf 12819095703)) (node (lf 5436416071) (lf 7822320312737077985344) (lf 5436416071) (lf 5436416071)) (node (lf 2023651) (lf 138002266046538) (lf 2023651) (lf 2023651)) (node (lf 1138728) (lf 1071975465952673824) (lf 1138728) (lf 1138728))) (node (node (lf 24741897609229) (lf 11543461932) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 116555346821204) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 7969885229540465754124) (lf 2089087) (lf 2089087)) (node (lf 109960491778120) (lf 7674755355251759988778) (lf 109960491778120) (lf 109960491778120)))) (node (node (node (lf 145140367032324) (lf 109956934729752) (lf 145140367032324) (lf 145140367032324)) (node (lf 136902151184567) (lf 116561655005256) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 134702523662358) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244369) (lf 765694402843901974) (lf 3244369) (lf 3244369))) (node (node (lf 819742003734659206) (lf 864776896133988380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115624304816) (lf 9150539923744552026166) (lf 106115624304816) (lf 106115624304816)) (node (lf 61030076604459) (lf 137999850127398) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539325) (lf 7453250302382673575962) (lf 3539325) (lf 3539325))) (node (node (lf 15235063971) (lf 837769590141796392) (lf 15235063971) (lf 15235063971)) (node (lf 14564335817) (lf 105560230510656) (lf 14564335817) (lf 14564335817)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543)) (node (lf 1008900883591462956) (lf 936849888569327652) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 103915460010125) (lf 864785692495446060) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 1144039658134208598) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 7010456383720266088468) (lf 3514795) (lf 3514795)) (node (lf 136348770959446) (lf 7969885249331675054128) (lf 136348770959446) (lf 136348770959446)))) (node (node (node (lf 1187979) (lf 7114244120) (lf 1187979) (lf 1187979)) (node (lf 105015911211163) (lf 139652204838996) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709823844560) (lf 138001058578458) (lf 123709823844560) (lf 123709823844560)) (node (lf 3440987) (lf 7453232285785140805654) (lf 3440987) (lf 3440987))) (node (node (lf 1270046982634954770) (lf 954848888949997596) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1613893) (lf 1116992771199942710) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1103490772168654896) (lf 1957999) (lf 1957999)) (node (lf 105562176487448) (lf 101166210138144) (lf 105562176487448) (lf 105562176487448))) (node (node (lf 1026915284114751620) (lf 116554004594728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802479684) (lf 8412670170690432434248) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16577781943) (lf 7231817308207136849932) (lf 16577781943) (lf 16577781943)) (node (lf 1138778) (lf 828759099599880230) (lf 1138778) (lf 1138778))) (node (node (lf 909351) (lf 94564040491052) (lf 909351) (lf 909351)) (node (lf 48934106505241) (lf 139646433312858) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277077) (lf 6125057704176870785044) (lf 3277077) (lf 3277077)) (node (lf 900805692213133336) (lf 909835988728627270) (lf 900805692213133336) (lf 900805692213133336))))) (node (node (node (node (lf 1335435) (lf 12482723864) (lf 891820484667686980) (lf 1335435)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 136354476007636) (lf 1130496974353940492) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522861) (lf 7305703368091958116372) (lf 3522861) (lf 3522861))) (node (node (lf 10403094675) (lf 864776894657396764) (lf 10403094675) (lf 10403094675)) (node (lf 4228341815) (lf 15301689444) (lf 4228341815) (lf 4228341815)) (node (lf 15369543845) (lf 138004682096672) (lf 15369543845) (lf 15369543845)) (node (lf 3359083) (lf 7969849206241004863510) (lf 3359083) (lf 3359083))) (node (node (lf 103914386186381) (lf 9150593952646429409308) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468229559387742274) (lf 1026922976333479994) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 974931) (lf 1103500668712976446) (lf 974931) (lf 974931)) (node (lf 900805696441352220) (lf 891820483057057824) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 7181017131) (lf 1144037459110920232) (lf 7181017131) (lf 7181017131)) (node (lf 5839167571) (lf 1035937872572366920) (lf 5839167571) (lf 5839167571)) (node (lf 893021) (lf 7969759128750899150860) (lf 893021) (lf 893021)) (node (lf 102263910252602) (lf 972868785286086694) (lf 102263910252602) (lf 102263910252602)))) (node (node (node (lf 11074117765) (lf 1144014369366392856) (lf 972891875030270032) (lf 11074117765)) (node (lf 105015642841239) (lf 12483117114) (lf 105015642841239) (lf 105015642841239)) (node (lf 794717) (lf 134702523645972) (lf 794717) (lf 794717)) (node (lf 3522881) (lf 7674737328758622568468) (lf 3522881) (lf 3522881))) (node (node (lf 954848892909928580) (lf 10469720092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1144019321196298398) (lf 7822320307239519846454) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9076870067985174806694) (lf 1130496976098770982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 101165404782618) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293661) (lf 12482723880) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973286981) (lf 8412616123096857378880) (lf 5973286981) (lf 5973286981)) (node (lf 2056403) (lf 1103512765085892696) (lf 2056403) (lf 2056403)) (node (lf 9060401192) (lf 7969741127546529169444) (lf 9060401192) (lf 9060401192))) (node (node (lf 11068532857727317475340) (lf 11543593004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 117112149942421) (lf 9371954912317672259668) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902398014) (lf 828744804740546580) (lf 14093884496544902398014) (lf 14093884496544902398014)) (node (lf 116557292945492) (lf 882806693846089776) (lf 116557292945492) (lf 116557292945492)))) (node (node (node (lf 1400971) (lf 109958276907032) (lf 1400971) (lf 1400971)) (node (lf 16644513974) (lf 125357748158536) (lf 16644513974) (lf 16644513974)) (node (lf 53332690018385) (lf 1103490770423824406) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 936831191234117654) (lf 3391829) (lf 3391829))) (node (node (lf 819742003734659206) (lf 9150449837458353291292) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 1035927976699150390) (lf 4765294659) (lf 4765294659)) (node (lf 109412288167125515646877738) (lf 1130507971483648042) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441023) (lf 936849887898239002) (lf 3441023) (lf 3441023))) (node (node (lf 12013887651) (lf 1035927976698888232) (lf 12013887651) (lf 12013887651)) (node (lf 113263322349706) (lf 1026926274868363328) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147447) (lf 666609716973174796) (lf 8121147447) (lf 8121147447)) (node (lf 1144008872681259052) (lf 7305766427282834440228) (lf 1144008872681259052) (lf 1144008872681259052))) (node (node (lf 8707655931444491223180) (lf 864785693569187884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 1144050653250650198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 7969687075554907602964) (lf 3211529) (lf 3211529)) (node (lf 9060565082) (lf 891817192172601406) (lf 9060565082) (lf 9060565082)))) (node (node (node (lf 1302667) (lf 7114276888) (lf 1302667) (lf 1302667)) (node (lf 9224218816401005428890) (lf 15435874390) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 1130517866014703642) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 828755799991205910) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 9150539909450900865052) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 900822185827434554) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911055) (lf 1103500667773452336) (lf 16040911055) (lf 16040911055)) (node (lf 9060401176) (lf 91265773649952) (lf 9060401176) (lf 9060401176))) (node (node (lf 6912548903) (lf 1117009263874179112) (lf 6912548903) (lf 6912548903)) (node (lf 14027448519) (lf 1008916274136924232) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161204) (lf 738667307118886924) (lf 206716307161204) (lf 206716307161204)) (node (lf 15301959780) (lf 855785095410728998) (lf 15301959780) (lf 15301959780))) (node (node (lf 4362477609) (lf 1008900880974168108) (lf 4362477609) (lf 4362477609)) (node (lf 53332287332377) (lf 9150621011627589025888) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 7305649324896429572116) (lf 3277079) (lf 3277079)) (node (lf 1026906483658555416) (lf 1071965575314260038) (lf 1026906483658555416) (lf 1026906483658555416)))))))
set_option maxRecDepth 524288 in
private def p31766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x832886c05b01160744886514d8d7a18ea421c89510860a5c427514b906203ac636407183a201c28a4c57f228b168435d86cf0d99186e354861aa26344c48a2859914560a8455651478096027406d45818a960e8420284370b01175e2eb8664a26344c48a2c59b147d450e2cc859b059e0ae2898d131145545062ac857ea27f1b7433ac6cf0ce944c689f858f228242cc89886dca2832a3422b8a80a2631b3c3169130a27f166455646bd8d7e1af289ecc7902f2316a89dc39508ed19b633686890dc5197e367865ea2730b3c63b45bf8ac611542df513780ba166c0d55135826a0afa0bcc13302f144ce02e859b2265310e02e859b005a00bc6128c432267027c08c8108a2630844150826a987303940718c388db31b6c36c90bca25f31cc26b8c7ca25b0e04044512b83ce43ce0f48cbe81a733b467190f301a544862cc859b2241437e025813721bd44a6674908719c5449e09b823501b9449630891238d6e178206ec04b01b9444e0ca9112a24304dc11a82bea23f10a466b511d83da00da876c093013243b2315c6db0c5543b68768c70a237021c15f511980c20d8288bc42919d9445602d8070a22700bc02951118d9217aa832c52d0b42419435545db8bb616fa887c54b0bb642f2886c03f00d944261be9108a2171adc322510980b60d82882ccfb210e33e20bcc05d02f143ce049809921da31ca678c03703da33c268bc05300020332678c0371a2e43cc67850fd80c20df404450f3a1fa439402685a70b4a166c2cc8233057e062403f8087026a009c0a8812d06ca43cc6458c75184232ac66d8d0319f6044421481b7115d43ce0f985a70b4a04b460f8ca718e632246748ced0376044421488ae9a2f013468b815121e6441401b51078d6e17f2882c1ed19e1440e27c89bca1df1b1c2fc4d179a2e016c2e7803703e643ba069c3db01a5440602690f384660622877c04d031208cc66e4d178b4e168c02d85cf03ba004402d85a30a32023403845cf8b3643ca01bc5a70b46166c877803700b6173c3038d1703ba43ce0ac81ae9a2f181c6168d16a1cf0d141864c2d8b36166416782330571181e66c86071a0a43bc01b81c503de33ba303c1e919b1173e01b90ef039607448798cee8b97016c0374037806e01fc8734037985a327c2d385a5006e33bc88090e7010604dc09a8d4118d6320c096811101ca02642cc81ef19b2062410f80cd0bf217ec2e585cf0c1a181c0a280f901ee114c0d1892ca1cf43bc87e859b0b32439c15d5101a1de00dc67785a70b46078c0a881ef19b143fe3648606806f30b487790fd193e06c42cd8599038206bc65e8023004e00dc8768c830222019c2f485cb0c0a43fc15d8087026e0d946a08c6b1a72026421480f8a1ff43bc87390fd8b4e168c2cd81e103ca43ee02f8153035d43e63638642a1df43bc68b50f78c1a051287ac59b020f017408350dd8a8214d4025804d04a24372879c1e71a0943be2cd859921de341416782bb21e301ec10650efa1ca079c67750ed826a4322875c09d01ad43a62fc86c70bb917ce36485f2a1cf0b3c68b50e58b36438e02f81aaa1c31b74350c6cf0d41437e11a80d682f3166c86f417182e200440bc50df814a042a86ec59b0b32020c15f50db80f60afa86cc04d02a2062286bc3c50185435602681510315434e2ac85bd20af415c2be50d1809e0b8c19350cf8026009c0b750cd8ac2432e2de85db8db2176c365c6cb0b4143262cd90c780ba042a82cc55920b1431604382ba8c5313f42e145d98bb218a20aec15b02ba15222c0c3b10cca16042ebc5d70d85430e2aa85b4a183110409e8468a17f156c2be50bd8ab242ba2eac6bd0baa18ec16250bb8ace0c641ef50b98ae2154412b858ca16f1a1c2eb863d058d42d683a8028a16715942df46238db6188a858c4670cbe1b3c34150af8b2216fa856c0cb044d1abe357852c8cc31afc33050ab8b3215b42e150a9859e14642d7858b08ed18c633d86890c61429e32e86738db619ca852c6730db61ae2313c5d50c4e089a333c6db0ccd428e2cd827b04fa08640d450a189121522105c20b0111427e28285b48913008c0128488a13b15ac1f9909b81960f8284cc28b0b69425e2be909588ce424e35e86bf0d0942462a783e9073e0eba847c00f004a0c2a846c045062505560aa815321010726840805f02a606a20d3c1530392069a845c2a704f5422605080bca10f01841c182eb06c9421604e80bca10702f4011817484ff166c142827ea103166c13f507f8b3241f614485b4a0f7013c19144b78d4e17fa257c4af096e152283cc54d092a41de2d0868f0d7e1b4283ac15502ae1522839c04f07060c8a33ec6c70cf941c62a8856d0b190d7e03082e506bd41be1bf804f068a0b8c192435f86fa0d7a836c5a1058a1b343678638a0d7157c2058580a0d310e42ca835d09ce10ac833c5a10ce6419636d86caa0c705640d350618a9615fc247905f8d761a36367868ca0bb151c29c8133026a093a82dc59508720d7421850598afe16f482bc6b920ab1b6c36c50538a9615741fc8580815b02b408250518a96101c2c1504f8a96157c2c0504d874e0ea4014504b8b2e08441498268832305640c85049886a165422883a30855410e1f7838d2085411e82383f107ea2cf2823cb39080e2d4a822cb5916ca0fbc5a2457d8a9615f2821c3190685) (ReplayFast.packedGroup 6 0x459a30cc003026e185e30b81f703f2332230bccd903ea348a2fcc4d71645000e0018c510bf207dc63545f9800605ec6248c6900fe021c2cd85f918a606bc013836518c210a46288153189e064c2d281e918aa143c6258c6308e6118c4c745f9800607bc62845e589ae337a0c2c6cf0d5a14b2001c1850006179464b81e903de07dc6458c89193e459460d850f06d232622f2c08700fe166c1b28027035e07bc6444299852e255a0c2cc8700070a642f28003030a17e410f9143198d17e60c282990bca000c66b90ed02f631c40729131186617e408886c7183a18348b28149197e118c0f98cd10a1e33620c2c5e50532000c0438599198644740c285028bdf0b8c1e2830a830b335c2d2850b0966131c6688473199a118c1ed833716fd000e001818503d22b9a2e4c0430179061600180e502f6064c2fe85dd0bc21b1c35b85f90c2205240c281e918e9061604c80cf030a0c8e0f48d02830b16642288455132d000e001821f01ca05ec0438083228631dc68a8099030a32c4018814d0bfa17742f086c70d6e17242fc86110012033c0a482dd07b60f542318d0b1a26343c1a58322830b45640f78cdc800705ec0f48003030a31d4637915903de31ca001c1e901ca02648988c330bf2043408886c7000617742fe8ae7059e17ba2fec1930062014a2f7cc23221a32c22f4c20705ad0a662cc859b05820a6410f82b90bcb03240bd813885330b04072817b00f60a640018c71226217e436385e90bba1794651803100a6065c661820d22c606c45598c1c8bcb01ec03f85e500a600ac0168c1d221a01b466181cb225517960bd8c71058201ec0ff8cc3221a083460e81b1005a2aca001c17b010e01fc0f4800318ea01c40c28c6f22b214346418361225d0616072817b010e16640c9814d0bca07dc33f8c830c320612001c1e90bde039489885f90d8e17740018c2115ce00b40c980528007039489885ff0d4e185c2fc86c70bba021c2cc81ef187a014c0fb8003006217f40c2c1850946140a61ec19303ee14342fe4ab38222019a2feccef22b232f22f7c0e5156644c42fc85ff0d8e1a9c2ee8617187a06540c98ae722ca453c0f78ca685330b0414c85a70b4a05ec09680e5156644c42fc86c70bba17fc3538617187a064c0ca85fd0d6e182404c810d0bde03e42148d03229e32ea61ec0e5010e166402981e903de07dc0018031195606148b284a30a0633ba559c17b03d207bc63a916518e517be072817b0bde1a9c2ff913101a231f48438c7b07b632022f7c0e50bc617bc30b85a70b4a05ec096808700fe0d840188003196e30f40ca8ab2987b021c2cc818503ea07dc2518d1b0a06181a2f7c5a70b4a05ec0968053032a064c2f78cb71567453c67d45ef810e01fc1b0429982f60434072808700fe31c404c91310bfa1adc30480f9223e0d84667417b80fe150429a859b02f204d40bd8c430532345c12a8cc919ae321c8b5916f197e44dc0d781b1004604240868c3d05862acc661916d22ca1a9c60e85ef00cd30f6072916b028630cc309915f0d4e30f42f7913300ce30728bbc1f103ce33ca8bac46307b62c528b9cd2122e307c467645eb897a140a14ccc4302f604d403f859b1a2e332464380e522d645bc65f9137035e06c40118109021a0a6436485eb00ce30748b281eb19850a663078299028545be0bd813503e233228b5c02d005e30748998c3c9a2f457409a8d1719be07cc6128d229a2f45740f88c25196707e46774c5b88c60e3a621c17902f631448ae8c5301e201c4043807f184a31ac26b836118c1309604386018b3212d4281417b826a05e462d860102f606540c98ae783de32aa300ccb302f707d40bd45e58bca180468b417b984a05e409a85410a6a05ec12a807f0b32166c6218c911a42039402985dd0bc2178c36386b70d4e17e4308916d019a0344573809308aa45aa559c5990b362b9c14b8ab2a2db184c2ff807f0b36039406680d1012611448b5c109021a0512659c19303ea04d4659915903de337a612c0f100e204d48b68221184a06540c98cf31966456466f808700fe143469184d722d545b609a817918b707d462d4c25826a01fc2cd82211886324407280530bbe1b242f581e903de33cc66f913722ca06bc0d88c250046019c0868108a2d70d8468d4cab8b3632ac87d8cdaa2b3054c8ac40db8096036a8b4c15303c1459e2868cc2a1bf027486f46498c6a19228b1d165197e07cc8b1516580b6166c0e281aaa2c7143466c5161807e072c0a9816ea2bf025c04a8c7102f231428aec05f0b9d456e8a682c8a2b3166c02f81c10359455e8928142a203054488051538af6097a06bc04b026e035a8a5c57b04c545060338055227b448c2f651318132033230dc435074611442164199a192066430d86c0a193152c8a04c7984020b2261bc297058901c6038817900ba44c42a08535186e04d412a85cf106230e4072913d03e2314a61ccc9103e2322261bc071108620c2316c6cf0c5930ce0a180cd220e1842421d0c9013e05e461c8c3301d6312a038d13112a2169c0388c7518da065463b8c71046608e463c82d718920394421407180e2312463680e5106101c68a58c37013a25442d385a522a631c40c98c6f008602f4096805b011601c28aac58b04c5454e898823918ed210e2cc859b10854546027837f05c60c8a8a7c08b03a2)) (q (ReplayFast.packedGroup 6 0x6ac28c43238c2e2c6c30341ab827206ac1918cd6835704e40d5819b040744ac0f78cc28357166c001859909f60aec160838501020cdc09c85f9035e06ac0118153036218640f48ca30062065c02b85e10d6e18841014619810a04e40018cc319f632ac17080310326015c2ee86c70c860c6c1ed80d918a917e68798cda89f704e427d8cc90bcb07a467944fb8272255a151c13902f7186466d41398546313c8ae804d03f6000c2cc859b02f613ec15d82bf0582087c12185e5027200dc0f9800319d63224629808f01ca02640448c3300b6044460f45e597a207cc61144fb82f60a8c627915d009a07ec07a80030bf204e427d864515662b9a27dcd1d1856023c27d85e501112ace2cd8267164e1e7c5594ae78b3233bc66f8ceb0b72023c63445f995ce2f446118c2d164e17e2616cd1d06fe3462593c5990b36099c2dc8b2698472b9c69e837f1a652f46675837f19c52b9e1c083871a5905ee1518c4f22ba03d46378c2d18d600dc5e88ae702f52f466378c4f000616642cd82bf048645740f98c5295cf16645e84ab38112023c69e42a38546313c55982a3187a000c2cc859b057631f41c580f50b4a11cc6438c1b040e1f840d087548bcb179468d4645a2ba03d42fcc59b1a6233b46a0908704ce17e469b42a398fa313c57382a3189e45748b942a3989e45746118c4f22ba03d432282a3192119166278c7d0b32140c251915d066e0e2c07a85a508e630e42318c5b0fba191263ecc4f22ba31bc6168c7d191600dc0f98cdc99170e1c6854c3d989e30b461e417b82f633b263ecc6f189e30b468a8c6f189e000c2cc859b057e090c1c585a508e6457407a8c7d190e068c5fb8be508aa2f32643c5990b362c9c58e84551625320e1ed80ce98fb0e2c2d284731912314c23183db179131be627915d0a1a308a151c38b0b4a118c23985990b362c745f48be503460a8c66f4c6b8a1e343a627c50d189e00dc2cd80030b320aec16781f7198d179602f85e50fc131a63f3808898c7017c0444c6184120222628c0470619313e2868616984b03cc374436580c20d9258dc1ed03ee330a58bc04d0111255e0f581f5198522762cc84b30a0505ee0f98d4081eb05ec44e8d2101ea05ec6a0895703da340a4abc0030b32166c4ab82ba8f4315ac832417b82f603d43d081f3185513ee03084fa8f4307c40bd45ff86fa446227dc37d011e31bc1b2417b81ea000c2cc859b113a30ac2ff915d02f6337c15f82bb043e090c1608c53191202641ed899701e62c5c27d8b1a8bff30942ff80610b361e82615c0371a45309607a8cef03ee32fa44ec0f5184203d414886168f4306bc01383628bff10a407a8d390f42017c2ff47a183e633a22ffc5cf03ee333a07ac3610a1603d469d87a1113a33b42cc8503094603d469b80030b3607c469082bf0bfe3094614c2e1162930962598d30962b0cdc18e489d81ea000c2cd805f0b9e06ac0d78cd70032022410483228f4303d469b80810f42348444e8ced0b36000c2cc82bb01ea079c6818957859e34522ffc21f0c8e1a9c2ff81ef19ae090c64e898f184922762e78c2b19ad1e8607a808118c645c207ac50b162a44642cc8b1501ea255c44e8429000616942cd8d1b1a6a0aec6148c1b08e6325c23187a09853079c67d4c1b84160b3c86e4b1581ea255c21485a50b360e1c1c28d2918a2309460d83db08a611cc58a489d8852227488c80030b32166c68d8ce90576017c2e781ab199e081c0f48cfa913b03c42d385a50b3602041c28ce90b9e06bc6678153196e064c0f48cfb22ca30a464b812d02222272621c59b00be06bc00c8c4292af07c44ab4c438b4e168c2cd805f035606bc0448153189d03d607980f518c2310c63480030b32166c6358d21057e0aec10f82c1132e3272637c01b0111310e1b08c430852318407a80f3000616642cd8c251a360afc15d821f0582265c64b4c6198c231ac69091211a2930ae61581ef19d930ae69d81e91a0645941b48c2a98d7099c676805f18c7173c0fa8cd698c310a4621836118a3346c8908d0c989f02340f24c4b80be06bc013838506c9310e133895788520d84674805f0b9e255a1b0c061070a0d824abc1f5199d1ab625d8328827317ac67c850f1a59000e001915d0d5a021c09c8ae7006e07cc4ab8c2d19b930f68ae8cdc984b31a42148c6095cf2b9c0f881f31a3217ac6914ae7a2ba337c67185eb15cd308e5738c2482f7445c894413982f6000c8ae86ad0272320c0f98c72827330f461186ad02f6000c8ae8139006e07cc621809918a5310e001915d02f6021c03f8139006e07cc6448c5319da0f6c2148c1d19d217fc1b286a705ba0b94323831b06663382611cc230d5a000c8ae8137184930f63568c3d006e04dc001915d0b3207cc6298ced17a30f6c5e684fb17a130f661186ad00064574612ccdf03e6348a611c6ad000630868ae8ae6983b03940674c1b8b32166c5938b1b08520f6c6304b2380e244bc641406f80f601fc0374ae783e232ca322c6570d6e191418e82dd05c207c41b28ce8956730b468a49578006255c5598cf3184a33c22f5c5990bd52ace001915d12ae07c466d467fa2ba19fa4cbc0e51865263e072913092af000c8ae86ad19e219fa356cc25000519fe8bb861983d6337a001c619000604dc33f81f503d21434679467f8c32000c09b8cc903d6) (ReplayFast.packedGroup 6 0xaf41438bd0972322745c88f72984714542da4c218016172a60fc03d0b952c9e045803f164d306e15e8bd1842642025c8c1f30a1a3e6a5c6c28d09e6078a593c1d122292c8e888860e964304dc1294b1ba24a0512589c5e30c26050c21c906c8d63448c2fa91070d6201522f7c0450bdd227644e8f7b03de3e92573c37f20f52ace232814493ef12cc101499186fe0e6a4abc5110b6922760f381e91ee5076609185b483af07640eb85b490ff023409285ca9087132c0b8481585c641ea36dc02706191b5e2a885b4801302d401b80088dab00640b746d3807e172a0efc21f04b1076e0ef85b103b51b4683b849282ef008c0bb46cf893e0c3a366c32d07351b2609b80dc8d8f00fc35fc08d0b951ade087802f09f51ad604691148d6700f403a46b1816a0fa406746af8b420ba631f82c685cf0ba417385488d5b014c87491308d5716d401f81d922291aa630c867b08cd1a9e1bb86550c31094e04e80d883470cb40d1424b849614ec12945db8b22176a352c591221d1a7e2c890588d3b010c841469ba08e411234bc04302dd1a462c890d28d1f164485946898b36422a270c59309c1137e2c984de89bb164c26e44db8b26136a217c595085d10ae2ca842a8923153424844938a9a124a1d9c54f07650ec62a783b08aff152c2bf45bb8b2216ea134c59704d110c62ca8430885b1654216426d8b2e09b2135c59704d5160e2a58582875f153c1d745bd8b2216f224ac54d092912362a6848c891f153424746878d7e1aba33fc6bf0d3519ae35f866a8c831afc34746178d9e185a30ec6cf0c39174635b85d08beb1adc2fa463f8c8218fa319c6410c65187e320861e8cf71a2434346718d1219ea332c6890cc9195634486548c9f1a24327465b8d521a92329c6a90d39193635486528c8b1aa432646438d521a422e9c6db0ba518d636d869e8c531b6c34b46218c6a196a30dc6a70ce1184e35386128b9b1b242e646158d9218522d0c6d70b41186636a85a08c2f1b342d046078da61682302c6d10b4114b635a852c8c031acc29645f98d6214b22e9c6ab0a5900262e980088ba3174400445cd8b9a00220d5c37f035517de2ca861a8b7f16442df45eb8b3218a22f2c0432111069e02f81a680eb016c03a4189809a06221b1c06106c50636026818c831701340c5418f809a063a0d7c05f035d06a602f81a88bc3017c83141ad80be06b22e3c5990b8d170e2cc85c284f7166c13d45c18b3217022e2c5990b890f2e2aa83ca864b013c19240df8096037a036c05b00d901ce02d807281b3012c06c44a18aa612821e8c55507a10f362aa83cc879315541e443cf8aaa0f3a2c6c5510b190a062cd828084fb166c13e42798b3609e2056c05d0159041602e810482070174081410980ba0422193c04f064d0ca602783288b9f0bac8394191809a06422d1c6110285163e07781448a6b120417a44fba2ae014a195c04b21d50c8e04b810f01ed0a8e075810f22ae444a094c28903b9049e09485b3024d080e027832a8347162c211419f88aa27da0bdc6c70c0905e604a80e1019904e60a8810b809a163a069c3a320d101c6044801d01b100de35385f6800705ec038817900060d84678400382f601c40bc80030b32166c15f8243043e0aec160915d00c2034c87a810b027204340498385054607cc01b40d3800605ec101817880e305ec0bc80030b32166c15f824304660aec8ae85a705b6166c191805d0006042c04990f5021a05ec2cc82bf043e0aec16080d300e2210c15181a3033e081c40a43238b3605ec00185990576034c038832318e6079c0d1819f18ea143c27d8c1b040e1d3a27dcc7f18da31242d2859b070e3204239917518f5080e2cc859b057e08cc0698c7682f305ec00185410a6a16642cd82bb057e0b0410f84fb00ba05e487a810b04a204340118093059e06bc10182a289f7166c0bd80030b320aec0698c7103d244e463a417b89f631bc2d1817b1991168e63784fb0bc905ee8ae817a89f713ec61085a289f713ec30085a398de255a27dcc6f0006166c04084fb0216008c0d7817a8b1f12d40c5417ba2ee05ea27dc0d303d631d209cc5a70b4a166c09c432381a62c8a151cc53132e322209cc05d21ea042c00b809f0112022c09840f5a1f21772069c1390546034c678832281a703d40f380f501a6142c675805f0b9e07a466842a381ea04e433f84fa835701341a686ac81eb034c09c80f5000633f415181ab1a0a163c67c910506fe310c66d84d713260d345c6805110fd163e6788cc31a0a169c29e85350b46166c18a84a5097e2fc45908991032632ac0cd84d7034233ec501910903c10a8e09c8cf3035607e468241ab8272034c2858cfc81a70e2c09c85a30a32034c00185990b3606ac15f82a30c0208cc64542a382720a8c2c781e9113a33322c7c38703d23332151ccf9070e22720d5c0d302720a8c33f80d3054606ac06981eb054704e46798cf9070e17ac4ab40d3871604e42d1851901a60cdc07a858f0b3213dc15182910a06131c26084c517222e2c5c7854d20b10a8e069860109f506ae0f48cc881a70e2c09c85a30a320e140d5915d066e04e407a80030b32166c15182bf043e090c06981e70bc22f340d18b128bc3340c1ed8c5481a70c546768ce918a60b8406983db0c06192418d42a3827245dc0d5915d054506ae1c581390b46))) (q (q (ReplayFast.packedGroup 6 0x1c7610e85488de734c423445a18b1a06e6268841c82c31c6c3a681610de606e42d0871c8c671aec2be45a18f3209ae079805b00ba01946b941b9a0ca1c6c3a681610de61e6c3bb854b00b6017c00f805d087603cc10885971daa35cc72881b90b4218cc135822103123b4a3cdc7270f36157c2a5859708724522300c6010dfb19941d746f38f061dea0b0c74d000605843b186fd0a96165c37987270dd210d483586bb0c2e1e6e274872c8de7152c2cb8777086a1e6c30b86bb20d61bca3cdc44d0516138c86146fd8ec61bf421e84350f891bf622d85970dfa0ff43cd46fd8dfa13a43e4479b8a96165c82786bb0f0e185a3cbc301075d05863a6854b0b2e11040b0879b0d9619cc3cc80f30bee1e5a0b0c74d0abe11042a585970f0e185c35d857d07e21f4c1088441053e0582866cd850c2d37566f48dd502223542831c05b001a017c00f817503c53b2e20983c89c9f0a2402d805f040e418a3c1c28b00b601743c14d719bc604446a447c788f6123a38dc71b04bd1e4e02d805f00ba03cc0328ecb1ae206cc6b74783889604b237ec54b0dfa1e4c3e3914520d51c6e38d828b11391db61ae84da8ecf0d74215473787420ec238dc01f0312419438d87630de61d9c39b877701e61db406587728edb0174727818100a21e0c264876ca16736e46a181111b7542b62b590aca1170ffc3805089873e0fb41d85083887e1812766c35d09bd227602d801d001a017444e81269d97016c02f805d1ad63b2c0da8ecca0e7003400f816ea0cb01fc00e80dea0c713cc0f050598c0e190c2464fb78fce0a843cc4ec1801a007c0ba4ca3994613726c2c74d0f0f13a43c341618b2e05826bacd851ae937ae22990689b0b3edc6f581131b09189e31386de9aeb35d47605047844e17662ec86c4a08b1b0c827479b89d21e6a81ec453085935ee08a810f1af53eee34386de997b32f43024ce999d20eba7dcc5b305b535d66eb81151ae93ede08781111aa536360898d8c9f5f05640c5496b92f60bf44b5462b8b2213a427c90cc82c313a40d086cb0c5609a20afc15f02c215227d5c54902c242027d2d04907e2114433a868308d13e6e35a828d0b953e3e01e8f8e9e633cc481e84631e5d3cc622f84651e613e3e04581c522293dee09a827702053dce2b085bc9e8b3fc419e90069e0b0e1c19446d98db21ae277dd05f0afd124e23d84929daf318c044805d21013a0e1b483671aa9385e2a58e11a28a413a706cc9909b931be637831a9a8344fc216422b84b21632111c2230a4208aa69ec1e903da384269dc341067a3a9269cc043018534de04c80f69a6b06d48898d33a27a019a698c67b0c3134b604a80991a8934a62799114815702ac8634d23808e127c0ba4d21808e00a268ec4851a3715dc2a44d198266029406f4cf1870633c268bc13504ee0ada68ac4dd1a1f0a440cd82789a1b14742dd4d0b81164452682c2a5042609e2681c1811efd33f623c848e99f718a43454cf98cf61b8a679c4490b69031e22483c88183031c00780c099e30bac1924cef8c821a8a676c4f10b6933ae2a88313851a13cc2da43098612004c1894ce98cca1862673c64d06f133962298ce3886a11a2670c65f0d1a123429383ae99bf0c141e84cdd85f619841d74cdb8c0e196c26f4cd987ca11ba66bc29104f5334631a8650999f197c22a8ccd8d06119a664d0930af9330e229842e997f1994361857c997b19841d84cbb8ab215f265bc483090200a2659c2850b69321e21b8c8699631404044839908e532ae8a682c6994f0f942be4ca38cb6181a64fc64d0cf13276103851899331af43514c97a28a15f2648c5f7191719dc35e857c991311ec26f4c87874210c2640c277226931fe007816e98fb0b8c1a3907a8bf312a432985f898f701042e54c77808605d263ac11500cd31ce2a9817498e3112c098431d80660ccc18e8c6f81ea0152636c33306723f42591c067164605125c8c221019905a60b48b911ee63c1407580e51f56385c74190df03ea3eba635c04122292e460f78b9098d304dc06c4c5583a616d2629c44d0b6930ae2ba85c0972305a477d80eb01ca3e147068e7721be07c47c742ef85de0bb42a44b1386fe0c9244ec0c30c2b113409645fb8d0e19dc2154169972222746298c6902d23eaa191c5010b8105ee1d0842a82d33b5c167816903263d148a785171b3a3edc016817b1c2e010c62a83751f66127c0b881750362009c8a0832d06820c3c1e28fb882f70b3c0b481931e8a453c6ce802d0a2e3edc76b811302f63a0c191860921fe3c14891860f00aa0e340a2417b82d2064c7a282cf229e367476b8113012e17ec0be913082d30a4476b8ce519ce07ec6158e1721be3a0c04c81691b3a00b402985dd0bbe05ec8888c5500ce03e42778b131e0905a670b90df1d060264167808b229e00f47a2814d006217f42ee85df0bc643bc0bd86150c26033c0b480f91f763c14228814482d3043403681b102d130ae01780530bbe17cc76b809718d602ca191cc2b1e0a09941914c6b821e3c12634cc531f5e07d45c845fb805a17ec25b91110be6178c03380b500aa06c417d8171093e3eca62ac1111e09314e0f78b90989f008c05e4c4985a216d2621c34100aa30f62f38621071d30e628985b48a5b14b42ec8226986700f488a4c2da1de43da615c137059e08d415b4bd18576) (ReplayFast.packedGroup 6 0x1bc2636cdf518da1bc2753c3c5223d31b600b800b21ae012c75380e51e451f3e8af87ce8fd3064c7ab47cf8f9e40fc6fa833706721fa41998337009a40847ca8517232631b23e7d15f23320cb40428079009e1f3c80e833d22f9466681f91991be91fa60268019230245fc3a047cfa07e06e43f483f50f9d4666196808500f20e6c00d800b06160f148cb804f003238ee8c08e3b2211465e027804d1f3245be1a08f96a2133d9c1a08f649bff37bc072804f22120134705832d0036002c186849f22de37fa6fac04f1bea390a8cacf9b12ad463e0278ddb1bde049c8c78d56a32706543a04e3b83261d026fac32d0666012c6e58e3b1bea464600d800b061a1304875518f82221b9a81fc45b207d463600b800b0b6a0a2c05e5183a30616d28c5c47b09ca123a8c4c64f0d85461e28985b505a2098a8c2c0170016255c8c1c0bd22db0a2c131503fa2be0e34196916d0672021403c839b207d460624f8c76a2ff45fc0c981971f3a145c7be517f9e7e3da40ca85171e9945b60dc916d071a013c02690311f32142c0fb9036a2fb0e6c818517b9d22039478751799ff245de1998fee8d9f006c00586cea1d3437c87450c3824601b2845c04f009a3e0c28b90c29d8b127c8454c2180f230826bccd791d8a044c6c44d79822a043c6bc51758aa633b28b9c04f009639740718deea2e315642dd516f83261baa0e9c1d3041945b620383ef0fa945ae14b90bca2cf021400d8364a2cb006c005916389360c328afc32d0372108a8aec43d08d1099e2768266a21f0a2410382daa213013c19b833d1c6941960259120837306e4832858b221e105c884876aa2b310d42ed5109866e44220dcc1b920c9450e19b833d1fd544de0ba912b89ea16d2832d1592256450c83284d10df1419600580192266064c8329136a2b344ac887804f066e40d28abc39f075d450e268873c863b0f5c73142df85be0c7289ec04f009a44e679e81971ef11ece89c87b307d21f3a89cc3e707f61eba897c713027e3ca2887c6f10996443c005801902ea44bc895913703261cd289bc04b226b39b40728ef0a2571344895512fa26644bc3b85133809a012c898ce7b01ca3bf2897c3f30ef144ae895912f0f9e10243d7512f87e60fdc3d9512b8e0a1be41f786fea25306540c98f4c8e870c643a15121a24203940758dbea24337a40718e5aa23f005c00580c2a21f162c887808500f20e6c804511d81ca3c626fac0e301ca37d288bce9b01c638ba887c58b06ae4022884c04f1ff9441631f86e49b8f03940758dc6a1ef113418550f5852242aa3adc2a705060b5a38cc7190de11d2e3ad874aa1e7013402582b104260952876c04f00963a4c0728f10a1d71c2437c83190dfd43a60268f77032e3cea86fc19503263d2286ec1950dd5434e02781931ea5430e02790b3832a3f02845c00b003205d2832c4cb02e93ede042807907353b8e2f18647066e0c6c00280549dab150c2a381629d0b084c73fc28504f5395e09980d89b370b7c198831a9a0b11341e44c338026006c0108027209a0f32192c3870649309625d90d48fd705640e381a88fc30b941b247db8aea170a07dc42901f51f4e17985488fa302a406f47cd860e010c25047c982821f0665585828f370a340968c71013e431a3ccc6070cb6136a3c7c65b0cf11e1e06c82548efb0a0c6824763905a230c0588a6e8e331c64058876e8eb71df40b3873480e3012c0384759809a062c00f80888eab1aec346848c8ea7166c14185b48ea313f42b985c08e4b13ac392474f85fe1d3623d848c8e5b112c239472b8aea0aac2e2472585fa123238dc5b10b5e04b4619812a8e2f11e4275848d06ee1954349437b8c0e19341bd4711886a114c2154707808201d2377cf8106663e0a317cf6f1f0a135c7c6426b9c9e058638d81610f1e007c0c4873902fa1d3c030805b001a017c00f8f6f1b2e3e140da81b71eee3cec28b8173093e3e1c0b4c3671f01058638d90650ec605a43c1816104d61d4c377858d0c5e1d6a377c71700b60074006805d082a02fc3a886ef0162032c859462f810201fc2b7856d0eb2140c15f875f09f20a847f4426b8e361e0c832826b0e4a1cb40d0805f0dd2032c73f426b8e3609ac38d87070c5e06843f0470785223edc381c56d0b8918be108807f00be09a431786611f520afc2b6858d0f9a10543e28703088a02c48444615852217ae2b985ea82d305a40b0c1610f1516860dd8d9a84cf059c24a416984ce05a42d085970ea61f443e08787211618541d087cc8c2b10f42a7805b00ba18643328127015e0ec22d0c28b00b6017430a416982d2099c38d872500ba1e643e6416984ce1c6c2d087cd0e9a018402e805f02d210a402d8d730ea6019439245a18e22113438d82670e0e16822fcc1810bf11c4614582670e0e154400185b50e3601fc28285130b820afc16947078ada1f343e884530fb5099e38d87070516099c388872a84cf1c1c145871b0ec6099c388c56d0b1a17040dc85510006113484f42678e36419403f82bf00be01747718fe70542099c38880cb1d091cae39587dd08aa1f9a395c45108ae1faa383c7630e36419402e879b0e0e032c72887550e561144393475580be03cc3aa87dd027a067472b47078e061144383479b80ba3b8c3cd8c250e051e6e0658e9a8f3303cc77147778a1a17023a6c01f0311)) (q (ReplayFast.packedGroup 6 0x3ed2366c04f009a1b347cb41d3821a068c08a804f00f2013400581d30b9636620e9c1a3021a0cf40e98341022a040c0278003065a30846d98c271b6e1ecc61c86cd809e005c0f481f503de3f2c7bd8fa283a7043402780790016074a081c6b10b6611cc08141d38b9635e20e7c2972331040e35881a301d600bc05782730206074c03181150e86049c3ab838d009a013c7cb87130e0a065436a81cf1fa9074e35882730206068c057804f03a6049c6bc8db5071a1ca20e9c1030b6616b42d8800303461b34382838d0e821cec62481d28e0b03ac0178083009e01340258f971d563b947b2810f032613ec38986ad05820a1c10f8221056e4052081c04f009a047c0818db51b320e3438291931b451c16026804f1b3216cc2d685b1000601e46248741041a064c0e78d9084e71ac40d180eb009e3fe41c687048207068c08a811f0e8616c4075802f0106013c00b8757071a34ac081828504e61c5439f8fb49a5701340278f9700f20064143828d051606b47da8d2b041a3f52695c11501d600bc69a475780f22c8c3948e1d03620a2c10686d50e751d0e0d1804f00963a4c7558d67071a1d0a08fc08300f2005c005811f232a01b23a1c5b1009e012c00c81150e520a1c14681ad0eae3a0439fc1b5036e1cfa358c32d010a01e4358839a8e7f16cc2d6804f00061b543e78f4a83a701e40e9473ba06a013c89e86ed83263d2a358c1a30e7e184439d86ed224603ac017804f0006013402587431cea332c04a86b11a563e623a1c6ed01d6000c2fe87430dce112c8be4d2b88da45f23a1c04f001600646398cb48e77068c07580af0e8631c439d86e68e87068c075802f0c22448c029860f2222013c00185b10b5a16cc3a18c750362422c3e786d5206a44f42fe8f4a8dab002c36a47cf80f231241064743809e01346cc91130a2e368a39fc45b034603ac0a2873b8106043400b804f03461bb40828d788ddb043461046eb8036002c224830a8d9b002c00c81d702dd1a5e2a183ce83471cec196804f009a012c001874303460cf43668f831c1639d47cb8ccb0b16382477c80e512ae162c704804d009e332c2d8919b0d2e430c86b86ed1e7a36640dd8f788d9b068c019874300061cec02787cf0dd61b3422d846d0e7e34ac7148d090b6a387c00b800b0179387e025804f1d26002c00c810d051a38740b790d29a5711b470f858b0006005c005903f23051cfe001804f1bde32542da919b21ae07a478546cd810a1bac03c86cc8dd71f3c0d1833d0e86000c39f873b009e3fe471f8d2b0d2e3d940c986ea9c3b039458d80529c13005c00583c3017e112c21246eb8096013c75586eb01ca3c9a34bc58b002e002c00c80c304c61a5c1e1907c8f9f1f3c0d1833d0e7e013c28891788f9f1cec196858b0a2216bc239842283471d0c39f873b065a013c7f587cf0346013c7f5858b1c6a10841e184728f9f1cfc3a1804f00963a8439d8f1f01ca0e2c7f583e50686162c322870d0d82160a3a1c3370666000c39f873b0f9e0cb40258743207e38242c584210786387437f83db230a3a8a70ec73f06660cdc026804b1c3a3a8c739850b03ee3aa270ec05122121f3a704c33706661cfc6ffc04f009a45e47c081e918db145c7df4743809a38dc704851703d2387239fc32d0036002c1868c6d065a130487580510e861cfa62ac079189231541064c6d809e31b47538e3f009e012c6ff8dc29c3f01340278e0b03d207dc70f850d1c893a9e753873a9c7306848254c6d98da1cec1968fb71d4e11b40278003061e45942da808300f2012c00d80170016370c6f780e51f360c2c6ab8415231e45b4373810300ca0a143764dbfa3120d0a636c32d0036002c185873b0f9e013c02583c51c5236fc1ed8de9009636fc07286fe8f67006c00583c106151cee39d832d0036005c00587b3089611241858e39018a31b27ecc55d0af938ee17d85d78bae0eba71cc017001603140278339067e38d23d9cfb70f6531b60278e41066638e23dfc13f08d51ece39d87cf009e00646368fd9204e465c3d990311e520cf42318e3b20391ece196804f00961ecc19f834120363aac1e383d50f7d409e19c804d00960064199833720423e7475a918107b63da40c9873e9fb3005c005844b089202fa39dc7cf0e7643cc027804b1fb2465c89783411d563f541ea9026a25f013c8cb81e91fad3f660268339066e3e740f48fd8a04f065439f4fb7865a3eda39dc73b0a2e31b60278c6d1c820d0471f4c6d86720cdc724473b8f9e006463690f3204e11bc8af804d00961cec19c83371d6a45fc884c3db0e7d1cee1688079009e465c8848193041a1cfc39d8741051a0fbc89750f3865a021403c84710735409e027901fa03e0ce419b9006a03f3fec1a08ff898db0cb40278c6d061e145c6958df5866e0ccc19c90209a5734ac19e8d2498db000c61c47cf865a37d4636901f06660ce43e790f3204d1f3e3e78c6d08e1466e00b800b051a02f28afc1cf0d2d407e3e78df518da407a81ac1fb032a44f280fc32d009e40d419f915f203d466636c90c8a32b0a14081517d80f2002c8ca50c380f2002c861430f8036002c2aa8553061d457e23890f38036002c1e3830aa07f005c005903ea1af01e400b800b041a000c8c6903f8aaa030a7cac57521e51cde21b873698db31b4199804f00963c8e7578f2b01ca) (q (ReplayFast.packedGroup 6 0x3a261c285189d0f08140f24e8199de137a36cc6d90af939e618c84a689c311f427c84e09ce71a1c35184de9cd7054c2504e639976397e2be8e5d8aba2a1272bc41908dd394665f83ae9c9744844194e499956413a722c16d094138fe35e90c89c6f152c2a78a749c6b185c35d90c89c3f448442d83e910e5336e2c98cda9c3b00dc3b54e0b993242fa704c3fb07fa2e926ffc55920c1371e22a8a809b6b29bc5398db38a9a35f26d1c3fb07ce29626ccc1410fe536361f88864965b2ca427c8b2c9afb164c2728d7c9b1337cc72484631c9535f623d8cda9ad316446b3c559192d35968a285829ac72a842728aaa9a6b165c2c98a3e9a6732ec8278a2e9a63096c6884d2b87f60ff45324d298b22164c5564d0987e2325a661c3fd07fe20ca64ac13f09f531d6001918c8f37112c3cd47c988161f2238bc2fd0e2d1c4e27287128e9f13943a74c6d811a34a262fc43519851ade07586b698bb00b48a0469f8a961a7a3a0c4491d95056e0ad8740892713942494c55814a395a61cc29b0d1d309e0468f9a8d130a0c3444c218a9641aa187c4b1061d21fe01e887e98270b941e74b91882611ba4cbc6bd0afd263e109824c8f9f10542c647b3991641223abc2ab0fb51d560b384ed19f91d0e011800f02e91d06117818c8e7f05440c6473b993215f2394c54704a11c5604680728e270c04249417982f23634764470588920f2a376c5670aba158c60946eba10207040e446ab805a1aaa373c49f02a605ca36ac487005117c62ac85f08d9f0afc15e828321011b3625983248d6305640d446ab9a66014a2fed139032a1bb22f6c0e5185a263a2efc2bb18560ada236c89b1156059c461431388960c4a187c5370a6214f42a181a382ba062a0c1c3ed07e60fe45de408589d61232036c55b08f21d542bf4037810a01e4025832d006e060c0368339066e3ad41cd806d030600dc196804b06720ccc75286eb08e101b60c1803708da01b4001832d010a01e400d800b06660c3c1cd85ed0d5501b6036846d030600dc0d185b30b5a16c40258003015e013401783371f6e1aac73c8ec51cd6397c6e385fd0bbe44443588e8b18aa1f3c6b481b118e91ac6025804d03d239e2236c18300da00dc0d1832d0d620ccc23685b10d9911b6187846d0006255a187c04b061e3172366c04b009a1b3472a851703d23962366c333065a03ac36680790096002c7cd91911ac91b3607585ad005e11b422d804b0006013408a8145164618440d8912300a61f3c36a86cd032a065c73146cd86660cb402591911d0d1ac6196803703061aac375804b00da068c05783370b16397c6e38183006e012c19b832d0d560c3c001806d0d62461c74546b18306012c01b8337009a437473c46ab80960ccc19b8ea28be710dc1d083ae83bf1aec21b83a103bd17c682b85ba8bdb0c2c18683c1093616d22e6c5d50b0513ee698846a862f08dc116854885f311b42da41a784de069a139c16f0941077e32f83ae83a70eac2a441838346038c3784179822a043c6be411f8a72151c12a406d834602bc832806c816b000c2da406d806e0cdc027804d00da02d48bc8f870bfa3b147ab40b5834601b401b8333009a02d47c0911318d902d60d1802f00da014c28b8ec521d101b603685dd21de177c0d1802f006e0ce4026804b030602d478b8e991f120d7c0bc809520060b8408f41838346012c2ee90ef0bbe00dc19b802f009a3c5474b8f8702f202540678317023f060c2e640b5865a0c3c042807922ca0e6c2f186130006068c025845b08da16d405a8e5b028a04540878d63023e394205ac1a30bba43bc01b8095016a320c78c40b5834602542ee90ef0bbe00bc01b804d183a05e418b83db0b9a060c7c5406d806e0ccc19b8dfe806f068c027804d006e3c4477c806d1e1602d408181d503a23bb40c980790016172c0278c9500060cb40428c5508960e6c3a0838d1e4d040e03c800b222902d6027804b1cba02540268ef9015e45cc017832d0036002c6c4810303a617b403381b10daa3bb42fe814d0bbe17342f982f9016a3c7c1d6830a83a7040c027804b1cba02540268ef9015e45cc017832d224617d42fe80b51dda0eb436785171e3e0cf47934103809e013477c810d1af2040c0fa8f1c8207005c0278f7b1e06013402781ef1df101b60278037009a07a477c40378d6201b401b804f009a040c7cb81e91fa9040e0d180eb005e0cb4027804d00960cf41c681450c22448c2fa80530e76074c8898e7502063e420e9c04f00963f3c74481038d9e02541d680b4806f01b408181a3005e013c00180af00f2013402581d30d9a0e3401b8d091f063a4c1398e1d089631c435590d2806f1b341c6833d03a601b408181a301d60cb43828037059e0514308910703be05e201bc10303a61b3419e86e703460cb4382809500da03ac01780af009e13ec1608713075a113405a81310be200dc8a790ef0bc62e442fe8f5e8e270cb4366833d0206074c373804f0036002c18581f520211b9e0278003065a013400d800b19961b9c7c84705809e000c025801b0016317c75086e7a1ee30e227dc0eb005e013c4cb814309f608843088193202217d47af80b5075a1b3a366c6b1009a013c7cb850d03ee40ca0e9c06d034603ac373406d8d62068c03c804f009a002c0868115021e074c7cb8db51dca01b436681c503de) (ReplayFast.packedGroup 6 0x139c2c9854f181218640cd86711836321c0788bd104f9457e8c28bee9a6713a430c44e188fa0e842c9854f0cea1a840c28c871a661382814c0f1033642022ddc4f90ac216ea812c4f905f60e348124c8ba3ca322c1ad911906c60e1417284c1099a457c5478a992362299422982fb2051457e221915f07fa3a8465d8a8b0d76139c8dd51e5a3ca322a8f3c3a119d147968ed8a91155e2a6c1d083fd098213345548a670baf0bec2eb90be99c30c0467051e3874211ec2ac85930a9e3b9422986770cf219c4343865b0dc6083c6448d0f217947860b39060a3bf2a247508a92a3bb412454251a786023c0e8d38663075d322e645835b238e110c8ec83a109ce164c2a791dd1e0647244dc51dd9bd62a4a8ecca89239226da8e3c35b22ff471c4e1514f8522083c13c4c8ba3b20a141ad844319162a845478a990742330c8bf4c8b850a322c5498a870742456c8bf4c8b87fa453c1fe855919162a228edc437087a2fa28ecc28506b62a8c5488aaf153610dc1d083fd22ff139418083af0cc6190c326865b0e260de4644816500c6066c0f143b3a2fe0ecc8ebc27306c547568c79118a2ff0434142911906c6021c1be8385004a0bcc1728c9d18360ecc25085f983823a221d9c5f906b62ab42c884450a9e2a3454f83a109d60c0430286cb0c0e1984339864d0766321c08983789a67066c8ea49db89d2276a604cdb31dda3022315c0b1106917e62fc8445021a018488c8363010e0df41c28025020a34cc1418c9d214609cc3154d33821a11142a79119231e0d8c0129119010e0d6c1428c1b033645fc77684cb09822a9a2fcc5f91a65475607891d3841e42022fcc2830b261114086908722320d8c043837d070a009c01282f3193a06a408284e704e61df48408189041e14ec25f91810bf134ce69984e5088a460260dc105183547468c68a8b1dca2a52699c54f06c634cc13991d09a67043488c808706c600942738105088a0a141b182e505e6446404385930a9e0d6c30286bd23a6130425084cd23aa0af413e8d33033610047768a60a3ab0a1410986eb1d11474e2a791d195122a8c1d0906908ae29f260dcc1b04f9473e6ab91a187b6357a8cdc47b0a9a111c2bd91a10c0a19048cd51a3a34627028e6c19b1911472e109877d054a15c412b86b10499472622185932329471e2c98aa3088646528e2cc9909b5470e0c08950a38311f454a51bf88f2156c8305165a09e459273cc47d09f239e28dec167128946ee350918ca373050427d51b78aee09428dac3eb08022dfa674c54f19d11cee0cd873b191146ce2a88752a3632abc27c8aa6a35f04fc09d882aa207440c4e151ad89f22a528d5c56d0b8146a62b4854d229146461399190a34f190c3a651a58ab615fa8d1c9bb21ae26f28d0c59309ce29c471b9192a33f13dc28c519d807e01d28cdc725098e295a8cbc8c3232b0c04273854f0c3218146be86550c820de40db87128fa70bc43e951938c0e196c8c64e57872a395a8c8d18f06c909ce013801304e5463e03e9178a31b11f427c84da8c570a44273854f0c560c048c4462b95462a844dd862b098a2a728c4c47b0b2641628c3c06506f1461623d84e70b26153c302864123070c040425181860211ec2c9854f20b145fe6be90f3098a2a828bec28304260a9413d4a0d89d613bc5065179841a3a228b9c4ef1ad109ce17982e504e545b625084cd06151e4601b879091f3110c223843f11f11abe09f86aea2cb42fc514515f8b26153c54c8a9b0ab2139c64b915b87d629ea8a7c47b22830c0489ec08520be32ea3ccc4f90f31387e1fe8e1e9d130df47444717871a1c5a89cc53b0d1144be1be8364a1af0c040364db59b6a435c2a790f31b662a94180911389d601b2884c2b121ef15d42e250f3953e2a74776c4e71dd943ae18091569d03230c1808e80a1d3166c1098d1ca1bb0bc41b250d7954236cc55546e5929e25544a884f91ee50ba617486e49837041460d50a5a14a321a869c4e50c2d430e078842ea14f29ac5378a45143e29b453a8a7314ee114c272829b0d493f5614d8fd4a117164c23d84e520d741dc247506789ca35a23ccc59308f613943cc50578a161702825c675209140e6030904d07920f2c17280b9005132ce2cd8cb29df313e477c503588ae10aa819c4510de5409e2b18fd588ae176a7e7c835184228ba609c061005202f46094b578d7619d45ab4cc9827e200a5b0ccc908d12d5e5b0904916ad3f2e22a8bca9f6f1a8c320874c9f6b152c2a68aa09c930a4c7244fa3806e1ef23dcc0370f7118c614d8e4884db18c41364d098aba34227cdc67519993e5e012801301853e468ad857c9ef7066c6be4c8989ca32227bcc3a3175d3d7e33286929917322c7724e3f9c7e1b7a79ec3eb08022e0a78fc3fd08022e5a052c133014a041271ac5911c693c762ac89970d453c2e35d85829e07419c7724ef988ae0c6481c4bab88a611545d54eed88fa336a772c3a10e213a861d087110ab23a82765c3e914f53b262b683229d570e847558c869d8b2a3454b8aab155a0e841fe87111d57429c1d74e8188f63a042464e8b9d160c8a753cce10d752da65b48c028bf3153c4a68a8915462a7451383a108fa158427c85f896d3114c5fa4b4d96c62d345b68b6116d2382464390a5217d160605885809d47004c0ba4ea1a14a15fa745c52f0b69))))) (q (q (q (ReplayFast.packedGroup 6 0x166c10985710a910c7e18f87b306c106660cc81a8981329ac53b89b314da29c42748c088f6713c488c836306fa0e1464e827286c30c7c1b080f706b644641be87b29813114c2eb47b38b2629ac53a8a7714de139c2ac919b11761cb453687b314d12fde2798c9c8bab17542bf4bf1a12a32ea140c21305012d5e2728efb0e991ece1f887b28f330e8c5d8431f81ee29d45ab831f0f32303c537479981ee442450f875114e229ac2728593087246a218fcb5701ee1e6453784f1063e2f925a6c4e51c1646323ccc47b01ee29dc5ab85ff14ea38dc535835b22320d8c04382f108721e645388bf1169a115c5344bf1a1d216ac263846f14ae0f9417e913c96af03dc53a8a6b06b629b45ab875114e2469435d8675209229a25abc0f714d629b453b845316ae0d6c27384c10bae29c25abc0f714da29ac53b845314ea156421a8e370b260d6c53784e50bb635f485386190522066c109867121860a025a6ca77148a287c15e829b04b63f9a2ebd18d21c216ea07bc35b01ee1d441b085d716ae154c2788be5050a32cc88c8363010e0e141918ec91d12009417982e50b8e14ec2ab81fb099a128414881c10dd630240788bf716992d5e07b8bed16ad2db6276861696af03dc3a883610bae4464191853b0a5e155c1c285c705222d5c5068a9f1556435c5524b57a232021c1b1802506b613cc6598e8908662d5c5f88c0896af07ec5fb8b6d16c62d5c2bf4bf7858a18e431d86750d7a15fc6018bdd20922fd22ebc0f706c2175c5f68bf7181f154c2788be5050a32cc88c83630896021c1918e89004a0bcc172853b020a1bac2504c0d85fe3c0a5fdc2ff0e9e1bf637e869297ef175c2ff80f722320d8c013802517ee06a45fd4c098b66112c082908097fb0e7c5e74bfb89ce164c191853b22121d441ad844317f616bc2d8846f21020f94078854f0c32185c33886bb190e45945474bfb864614ec043859b17f60a1c2258e8a97f7041484085b308e52fde07b91190ea20d8c191852f0a76175c012808706b613cc65984330896041413f8bf1833636d25f2c4f12321175e2eb80f717ca2fb6764911897cb03dc5f28361854e0d842e34be581ee44241ad911906c6021c19180250026155c26680df04b6030c7258e1f0afa448435d882b1052412c41345d781ee1d4488c838506463b242e3853b0a5e155c15383630026009c88c84430b26153c1ad84e70bae06a48d186190ce2463c2d8908101e2321c8e48a888baf139c1ad84f3050a32cc22781750bae11ec5f286a31912066c0f1812121012f9632083010919175e5498aa1151229f41fe87b282ff41dc3a640f781ee44641be85af08e603dc278835b02fe13145f284430bad2f9607b9119070a05fc26284f106fa0d6c2218c088e2f2a1c545871714b505fe07b84f106b605fc2218a9f06023b120bfc35b01ee16c427984f102fe471a4c9d0e9057a09e4493c53b0767062425f417f8b26110c0bf83b3232a27021d9c593088646544dc91e3136d05fe8ef8aa081ef05fc2ff80f707661cb4463417f82fe132c07b892702fe0d6c491c4c50baf13442eb4797871a408a2ebca9f152e2a9438b8a6282ff05fc60783b301ee05fc5568a8d155617fc2ac83a1086e231c54f844b08de0f942be86bb0cbe1e5a0ccc4831cd505fe07b892706b6248c88c83631d120bcc17284c103f6133425085d702ca2f945fa899317e205fc0cc492381ee0d6c4918bed181a302c7508bfc97cb0e845f28c03172e3c7c71d90c897cb0e847728ea11c1219dc66e8ba48baf249c5fb8c1518222e9c1d08f1f0bad249e21b843d17c9248e1ad8923151a2aac7508a969247110c5fb8c15180a16541d083fd121f13ac270c30119d104be1fd82ff075d03de07b8551076601841ad8bfb23ae37ac2ff91d505061d4c396843322320d8c2738087070a009c01284c5035204148519081215214ec2c683e509c2469c1d0812e89c3249c48784e1124537ae1ad911908860df41c284c51813134474044e18742164c2a7847d09f215848c684e10d461b74343914f0b792fee07b85510766153c1ad8285196610cc88c8363010e0df41c28025099632742628bfb0896306c0cd8d7d1dda248a5fdc551196610cc142835b22320d8c043837d070a00941728c9d098a134460491850b26153c27390251bd6464c5fd4deb8742153c6f5502597c22e2c8128bea981330248af4e8189ce322c66c8e810d160c043a64e818ce618d48e84cd995262a2452f8a9d08a60e3427c904099172a6c5518aa90e2e299a07bcc8b01ee303e8eb831f8aa617fc1428cb3089644641b18087070a3a2401282f305ca327460d81c1094104be45791c9121d03de07b8c8b07660d6c88c836300fa0df40128013222a45fc8ec831f086e04ba18fc9c123922a82097c31f050e112c23780c307ca04bc65d80f121490c7e2c9919711550b76320863a81ef110c6078c8b07660a14843835b22320d8c273808706fa0e1401282dd05ca327418f844b08de0f9407b8aa1151e182e1d091a681ef0a1422d80f719b10c7e2738c1b03363a0207bc3a10ab2099465d86bb0cbe19d427083b10856321c04b845701ee1824305910b0c420c7c1318ff922860e3a66cca89117e11ec2258cd92281303e2218c8b22320df427391e52302303a8f2c4e70b26153c30b86bb0b0646ee1f284749813) (ReplayFast.packedGroup 6 0x2962861c40907de209a85ed0a91522114454250a988aa114c53c50a7a14a20ac1fc8a7aa14b102c1f88826a1470a1c09550958a963592833c27b04fa017c812504b80ba017c13e503988160fc420388569e3f0a1c5e480ff1e3d40d681a83f9081a2dfa81ac85b07ea21ca78fc28717923c7c07e80d8a04b086410d80289f3709f402f8f9a9f9f44e47724fcb8b2a164c5fa4fa588a241a27cdc2a721453c7e10982b10aea412c12a4ee5854e1712762c6cb0ce6416a62fc35d18bd285627384ef14293a262ca86cb0ce60d748244e8187e2101c5c34e0988a23e6c8244d15881246e2676c47d09f234547b94cdb89ce13bc5094cd9889a0a1c2a9859b19d932662778a0496a311545a845d786ba175a645c0f104f5109e8648e350d72415421385ba98bf10d42c986cb0ce6181c32d845318be1c4407885270a3e137c2ed819b1d0130861d1903497c715c41098787850e1e1a5e4c213056209ea491c213056209e23cbc59523cd1e1e13d827901fa03fc35887868e2f1154860467f85ca0d8a2fcc3df05e319ac33b427381ee3084178835b151a2a5c21a82730bf2248c55545f985e209cc54f84eb152e2a342a5835b0bf109ce13982f106c60c7c5068a9706b62a7c2a68a8d0bf310d42ca867e84e70d8c88c80f70bf20b9427982f30942021c1918e890a76070413945f9a2320e141be8bf706c60b9427982f3094200942fc828509e6021c2aa859b18a6306a33fc6cb0ce6412454043b389e632ca178c0f707660bc422484150bfe11ba178c3b322320d8c17284c505e210cc1be838509a2132c764835b0cfe139464587170f2e382233fccd919150bc607b83b322320d8c17882e50792105c1be84cb0aaa336c27184c51d920d6c64c8ec51c1219fc38b879788a6175c53082fd0f2d19fe21f843917c62f2433f8b889d8b2ba46454e4b88a63f2a704ca5d152a19fc53d4cdb8ea632cc8c74c9995462a4c54e8c9914f9329e14d85be993311542eb43b381ee0ecc610c4490bfe11ca1d9c3b301ee0d6c88c8363010e30843a883230a762a3c54c8aa71506139c23e84510746412433c865b09be066c1398fb520d109ce012855509e209cc13f8cb3089a0412610c3b306b62a3c54c8aaf09ce114c2eb8aa709823ed40698a82982710e421f8be6969b114c61c44878aee121c2a4473b8116146236fc45708a62f4a1d9c0f722320df41c283b30646171c29d8557054e3dec1b182e505e2004c01280272232459c2c986df09ca1cec226903907ca3a2c4c9c43f124f10e4543473b89ca021c2a5859306b633740828ee51d8a408a36fc5550b360d6c36f844d050e16d4278882d15263c7c5448a4d14fa05047d246df99ba1a962a5859309ce45221d9c36305e60bc40098025004e44641c2837d22ce421c07b835b0e760a0c3d98bf70dbe139c0d4877d0d4a113481c83e50766249c5a68cdb0a964104833492795222a6c7e786bb0cea47721d9ca9315122a8c513882d08a630842eb86bd07662a72352d11906c6009c1c2837d17ee06a43be87b309ce0a0c1798025010e421c030835b19ba041485189270522264c7258c0f152a2a2c22986a493272a8c6078a9c8e7744641be80f71ef60d8c17282f305e2004c0139119070a021c8b3908701ee0d6c7048c131932113481c83e5194e15645a6873b1326336e2638422932715645278a95151620bc229814116c11cee39d8992994f29545749094993311ec272828506c6009488c80870a960d6c66e8cda98270d8c17282f10026009c88c837d22ce03dc64c8c13089a40e41f28ca7214a139c81250a595122934549882d08a605042349093219140962ac835b098213342be86bb0d4246345308e6b905e01444a74ca794aa2a6c5518835099a0504533838d04c63c52609c0f722320d8c01282f105ca382464c8285010e306c273836305ca0bcc88c838506fa164c1ad8ca70982304a653c19b0a960d6c87984f30942070428c4c9986b6167c2198ae91e3e0f242ac84c12082463464c8ca69c130d8c17282f305e2004c012802722320e140439167210e164c07b855506b6139c18f81a9204a264c735844d20720f947048a55212b2a4454d883502823e945424e6b810e01f47354993804e15542198cdd15d20f2414383e5169a264c82050258b363c7c5448aa31526409422982131a3a175c54e504b8d6209e2820ca95086a2a2a812c54b15122a8c5268a93144e114c2ac829b0bb5249e49390238352420278fca89086a2a4a609c54b19ba1b2c3398a891526412453e46df88921cb460943b3876614ec36f4af18a9638445784ae9887e3c7a571cae9086a2b8a7bdc44908e53c7e21c8be89e3b0e342334b5d887e10e45ae4efb8ab615745ed4ee59ef609fa66dcc1b0336336a762c5b307920f94745c54b192d3a06148827c9cd7306c2d891788cff158c23d84f9231a0c64351867f094d392e4e1854b2116059c4aa4e3ba0be15f270fc0450619382e78e918c9c13152c6b34deb82ce252a4edc4e513b536d6223843f123d18c614d904f0c621ae422e90550d1d236621f844711b1248621f84471241337621f84471181335e22388c28dbf114c33b86df18be327685e80f119ad0c7e278827281ef03dc18f8a72981f13e48c690e11ee50c7e88c831f1d92131407b835b09ce29ac53b8a7114d2115c2eb43618aa2)) (q (ReplayFast.packedGroup 6 0x45068a0817f0a9a2aac7d28a82a35305048cac0cb1cb545060bf8a8ea27f13946a04c9187e23242217c49306ba1a2c339842e8e230e8c388463982ce260230ec61d0c71284e27684e514251a3e21e8453207a44fc34747a18a021e82875c54b0b2613a47088a26a14705fc550506989da153489c8e1114453ede7db920297d32fa42c14deb89ca37ac6a0505f82fe2a62814c56b0c013eae7088a2a977f44e41fe843d177d38264e08a8f0cc22aaa6bec39f234d27c627684e513e135062be8be9a0be1f1a5dfc54d192d1c462b580cb0e21249e2b589268e231144388492781961c423d0c20b05ad1c46704842c86ef327c1bb45058ad647aa0bfc50502fe0724549450582fe141454b46a78522149a330c593232914160bf8505229e2a6c5438a7b0a9a0e8c22b90688a5b476c5df45278ac60e8c22b8d41215d14160bf82870a0a14b41098be30522249c29384e50a9a2a1c8138a7a8a4f13942c9854d17d22f5457483a30d960d7433985268a5b05fc2a684e50a0a292c54d8a87144a29ec493829b204d149e21890291af9141628280f102fe249c27285930a9a1b2c2938a868a0b46a423d85930a9a05fc14385050cc2083c900827d05222a1c5128a7b10560e8c2b580cb0a5919862a891a9050e15b47d5844d21460ee411545058aa246a42b6847b09ca164c2a6817f050e47c4107850508662a1c5128a7b14da0e843d045058b36154414385b50a0a46aa0bfc17f23961a9c0e486611546392c3888a88977710f421a8bbaa047475c81146618a9a05fc8e586a70aa20724143920d0b2242f4330844d0ea6138c21f86170cd2483c2a68591087e185c36e92110b76131454546618b2215348e58287087e283430b86050cd2198487591412423153462f520fa2822a32906c54d0d4e2a145568a91217a034a327c64f0d25482e32086848e2329f454f8a27105a0e8c84e86690cea0d7438850eb94f229ac1f390ea9a1b343426e519586ba4652904c0e31d190ba617485be833f114c0cf52078ac61594510487188a611544384b5188a62d42902c4f913b9480e23d84dc9f57166c7d59022a40308640d451ff830212a2819c4352065382617883e09a2b1e3c26d46a7a29e05fe0e4817f153e05fc26881c9087e297c544838d06ba29f41f78e0882ff10fc26881c9141a05fc5318a8d0a9a1654528838d1a2a20c20bfc1c9141a1a9c17e85930a9a05fa353c1c909a2296c2c9854d141a47fc1c682fd06ba1a9a8ffc5930a9a2834365867306ba412452c51fd86ba0dda8e6c54d06ba16543658d7d2052149a755c35d060217cc755866301e2196c8e69080981b0fec60651fb951229e48fcc30123013e961d18fa4a3ef2a7c8fac3010f2d28362738a0ca3e3166c8119081004647c28f9c2ef040547c601383ab02bd422e2a6908a8a4f19cc31a85269c8f47c472347138b26153c83b8712a3e33acc0708f2ea3af004401191d699cf339c33c51ef825604b401e80c2a3db321c43151eb873e18028eed1dd16e60fcc42a4ecb9d962dfc1f6885a9a67164c6994c918aba32420e4c4cb039147a6043839aa3cf02a406d50f589ee43d28f2c54b1ad1109e2138e0aa3c719cc21651df82821bca8eec3ef08122192667c3fb199e4242666c3fb1999476600880230185475e061812aa1630bec1c683fb216217ca8eac2910e05474e1d18451213947461c68d148a4f0d7482d85272393136c8e3c4f7235533a617d8ce8a373008c01383aa86f306dc1bc51a985622f8a7cdc2a71f35465e2c885931829411621f8e349ddb35a454841c9899a072266ccc991ad1302623e8eed0ba6066c8e94b4b8886465a0e4d1b519b234ac0e48b4b087e41145328a75151e2aac1d0835d1811411666c81c9169646d469591391c6e46a48228a23087e3842822c43f236a44e471b90451c222872822c3a105f630242f9835d0cca41145154ccd87420bec1c68c090be60d7432f9165199946a666c81c9169610fc8da8d2b227238dc68dd145209e287a5a5cd2b14ba289454c8a6d16962a1a643c3a106ba0fec604c2fb071a0ebc1bb864d0cc52d2e17d855f197e17ca0e4d10919b234ac60491a91c6e110c8da91390426166c30c86170cca19c435d81c91a362a3a0e4d1b5050e0e846438797076203c417b80af1696072425085af0255346e2218a5b05f642fc6748d1b151546d627384ef137d321e81e8c8706ba2ab28d4c44314ba2a1c50482fb0f2d302666c8a6b14e60d742608c08a3470e8482d519b8022009c1854d1b873a346a8cbc43f08722ed28c9c51f19d1346e2a9847f1a3532662738c98a07b0e8481e4a0989ce13bc5044e5188a6275a290c52b0a4239428c8c5950b262eda5becbbf080e2df25a5c5450906408a59bcb3716950b1610082c4a31f299454c83fb14e92cde2038b36a30b2b3c2008ac4a06f2e646038c0317a62ffc18c84f9206d46061cf8ce88df300dc37c401580ba00548334eab886e3aaa8bcd02504f134ae8bc8d2b207221b40c18bb0a2f346048da9178a3032eb45de83f516e945fe02e801f204545e65cc83e917a5459e06c824aa2cb371c556515f951e0fc453c514f8ada3b928a0ca81106228ac87083a3213944f68538a9915060fcc41951398b2a164c54650f38abe157451050e988a22a0a870ca8d08a22a0286bc4230791430e861882307e6) (ReplayFast.packedGroup 6 0x34e069863906f11e1e6948a8d1502249c55646398aaa05fc2cd844b050e13864ab846e81a71e1c109828706f205fc27084151426153406986388f4315845ec40d395062a3c55784571506034c547478786f205fc20a84e114a62a0c5168833151e2abc22b83a31d1119de131824a8c73465c5fa8c15124e2f72270c4e10c1705fc300c44b08e11386270853b0b8a1384159817f0a760de420a84130f721e2c3cc44e193920a1c1bc817f082610543dc872d07260e6476b44d588f6136a216c4570859124e0bf844b050e166c24985330a7613842da449382fe1e0c14382a7092609e429787a1003206a2249c17f08960a1c2cd82a709250de630084d504260de454685950c1629ca300c63909aa084c10783790b2611ec2a68443060219dc4db89ab0742157c30046778cc241a2328c0cb1d3118e626a821306f229ac21c84e50b26153468d44d589aa29cc2218a0d23ee2a3226ac2870c72135475589b689ab18e41438eab06f2135454885591bd518e626a837914d613942a68a77087235a2293c439192d13561bc850509aa149c54685950c1710dc4df854d09da3eaa293c505050e3aac4db8a230abe2f244a444d589aa14162ba82b10f0d1356535843906f227c48c8854d1c22181435e90bf0ea22b4a216c3a321350de6216837909a9138615382d70a12170a26acadd1c1229d21bcc17f050e112c2cd821b0a660de48f7827509270b5c611872c86f305fc143844b0b361b5c268830906f234a42718493150218e4539449389a20c241bc8d290426083c2a6847b09261f1c22183a109aa481c180860089ab15345428a2f060240a2249c17f050e112c2cd86d709a20c241bc84e304261f1c21c849286f3084c107854d02fe480489c8bed06f22a045398a2b0602110c1cf856b0c0211e42628aa486f31344143844b0b361b5c2718213041e11ec1bc84430c16110c2a68a7914460c04282437988f615345348a1f136629ac52b856b06ba10e41d182fd0ba63ecc345865106f1124e2a68a69148a287c53b92071fa90de61bc8492885b1f0c506842d232e0a1c26a8add0f9618c48cb8eab09c113568cb854d050e2ec45e38add09aa2ee2216ca0d02fe112c29391cb15c603c472b88750cee10dc1d0886b06022ab442f85f30cba19cc216845710ee01444c4486b850e3aaa33bc86b14d229dc22b84390746271c21686770c82124c8de89b2938f0bf452b487594d62a3453c8301073e110c7814527941a15341438d290a4e21d44e3843723e9271e5e28baf124f10e426a48759a522f345db8639860218e2435cbc5087221aa31cc4432301149e1438a0d0f8e149c7558a688a4f2b8c69480f10a9a0a1c31c892710ea2f8c14884390a4d21d622b83a30a9a291421c842d0ce21b8c61c8d33138d18e61d18ae301e20a1c75586388f8f34a45068a6b088621d231cc9f50c72416c33b86410f8d2b8e0bf82870896408a56ad1e30d95249e21b84d490bf2e0c564892710bd21ae5d78ad515c621aa493c457124d2b8e22b83a3124d1f0e4fc87c295bb10e42218bb893f310e42218a6a93930a1c15980fd04f51f7e17e82668f8728343e1856d0fbe18c42b68fcb0ae6155c2a6828709c23aac5e0835d0daa1b2c0788c088fbf15b43ef47c38f8627243188595141a27e4270c4e1178527e63e189c9050e3aac53a49c9939227e41d08f7893f3165450684e114e52726506828723991f0e50687c30fbf3f2c5dc87cba3f22f3a3e1ca0d13921f7c3e18d7d0f952726143855123e203f40bf917f0f3121d68fd8a6a8f33112c65885c08c630e843cc44d9889a0f2a26ac457191507263c7905a82ff05fc0e48a93039205fc54f843f039218c44e484e7042614ec1078eed02fe3b9443a854b151227e453e85591c9615f41d185930d761ae433a86a1030a415482484d909aa34324e4c43f139121d61f8887493f3164c50884e915e118c6776817f03923e9482f8eed02fe072414386311392167c21a8bef179615641f8857d0d761ae4350905519da16fc5f582910aee1e1a4e4d05f1dda05fc0e48287139213a450889f91402067c2ac83f11acd272682f8eed0a96164c0bf81c9050e34245e58c5f17ad21d620588748c63417c776817f03922724571843516be2fbc3188bca9393417c776859302fe07241438add09d2272450889f9140211541f883a3193a413a56ec54b0c2e342436e8bcb17ae2d545a68adc9f4b084c7d2505fa212417a684c54b1a11417e776817f03923e964dd90a5087e43aa776c1c902fe428a3d0c287054e3e6c2e180fd0f413b163928a669bd735044a4463187e218c236ac59308723b12242c4850da9322e1d18619204e19c41488c8b085905fe0bf90a71dd905fe0bf8a971dda05fc4dc8a7b0aba37aa776c17f20bd3a262b180cb187219b633683e09acf0e8c2be8c9d8d761ae433a9055193a10b26a0c4e502ce35025e4c47b09ca47820bfcbc902fe44f25e4ceed086a16548a0854d050e3a244df84ed0c3219c421a85951c2228ac54085f71ace03c45e48aac8db3156436c4e899dda45047d28f1f09ca15348eb84e5086a15347448a84a3af10d46b44fa59dda45042a691d71f4a28828ebc4e5086a16542a68e10a2bf1c9452d4eeda3ae16dc8a0854d02fe26dc8af843f09da3bb28ebd1d722122a428ebd14102fe26dc8af843f20d1))) (q (q (ReplayFast.packedGroup 6 0x3c5c71680eb10c6216c42a885906ce3a82372c1df17d62ff42cd84f10aa60a1c43584c108361b9256ec69f23320dec56e46e58dca098c78b8f451c5a03ac41146e583a2072c08c86e504fe160c109825b0e7e3d147e28f89032a25d2372c6b920aa07440e58287023209fc13e82130522096c39f86e5182b3f140ca8f8897fb166c2788553050e21ac0bf41df97fa077a502ca0509f2280a5fec44b084211c23d0c6ed0f412f5e14b8bb885473e9c76c8e191eea0a8c7834bc79a16285a4b0c2c50dc9077e4b0803f03be13042788b838d6a4454578c08b1b4525865e3896115c72d2c57149d99ca227624b0c1df15e22d2c2788beb0982077c250848312c22f1a578c08b041925860d68af10a3202341cd8087057634ac4b08b83083614825c1c5b904c607cc7d44af189ee34ac4b0caf1160a1a4420d8b8312c23c841618fd0978f077c296cb7d0a5a34a450a9095155d2f0e14b82c6977327041628952976f3f6c0f48f9e969f124c2748e348ba739340718eb88a433cd480b82c31fb5077e2788553051a2fbc69581df0932077c241828d09e206bc0ee850d061e106c1318bd683bf34ac2788beb094213040e881cb00c6077c5db8b4b00c6174c03485208ba72d2c0ef8ae3169e174a0efcb4b03bd18c63188bfd17712d3e5828b83217a0e7c53d4adda35a2a5a3e1ca6717f22f1c60387c31829148620d8add15c62c145c1852112c21a7c27b85190736021c15d8fcd03ce3ec24b0c2fb12c1174e694854b0b062d3c2ac86b9217a174c8e08a96969f2c1454d8b4f1785392e4ca87c312e90dee8b2845309f22a2a0efca9b169e077c1bd4e3f9f8a07a47c44abf957e2b141fe8aca9c2315648238cba9c1725d41c6899c97d713045f54b3d8aee32c42a44ab1852e2ac257fc02f00a9258659e829715fd256621f91d08533258414c8958969b2d3486f8f3a977740e481a4afd880e2bf2296cbbb0a5938261288deb815215226d1cd1b0a3134ce52081a11555342e60a81a116692fae0208beb1a1634ca2eac2970ba9073e0e785f09963085465849f1809a27c2699cbeb1ace13c469985189acf010435a41cf9ace073c6bec9d309f227526b3d20513bd34ce5f58041222a346e03e850289c313848c74d0d9416114c5034b4d832e2d325f5c49f17d532c610b802892c30a6c1508960993b00dc39e4c97a17a297259ecb5116792f0e21f837b14ee2f0c64b851f075d0dee60a8ba9232e0dec5e34c978afa1b0c533867b1e39322e2738e0a97d72fac226828d190f13c462fc553016930260a0846b887e11aa5ffcf8b03d23f1a235c38d08d52fae14684f10aa62fac05a4bef800621aa5d5c6df206e11545e74b8397562e0a5f5c0410616009c22581250316098c2128d2b17c6402c78b8e2d01d621f25f1c26312aa2f6e7c481931eb12f5e7c481f720192cb60d781dc960b43242f891990d860a5c33d8b2d087e2c142334b2d965a2caa582c5910ab2466414b8e8b071a139c582437b89ce153c1c6837a8f87139c643437986f21f0a5e6c3a308ae42ea5e2c44d209a00a405c83ca976f2d2c54c8a75151e29945db90b0978719943618a9b20a2299a5becbc517862df25e5cbcb16212bc654c8a8f08a62bc25e5c2fb160d2d3e53b82fb14cd077e2c18a9103be29da580c6ab1b612bfe580845715fd2cde59b8b45169e0fec5b24b37966e10041fe8b3c978b2ea45e383fb180d2f0e20083fd17352ede547845715052ed64148457104d2116149884497072eb422b8bb490fb21c443e845710e52de66d191dc96bf114443d4b4da1be3dda5a4c21d05cd028e02280c281430284051854895bb2b745484af195e22d244328a6514ea42c45474b4994ce2a448588a7695e32a642f88a9a90ef2ee45c7838d10ed2b8e5258a431492291422990b095bb2d2c54d8a6714ee42f485849f5933a06045ff49f18096020c15d824a93db0224034879a93c7098c8b349e18ab62f6a4e3c57f21923bea493c2970d3d21de17d83fb204121d614d868e90d7112c2da48659c7e45c242fc06903c121261468069040a07823e1c7c3169d0de61bc83eb06f2101442544038016006c027831106b10de65a483f910910bc61bc82f108060fb45c247c396b20fb4428478794ce0fd4542460b8802103443244e189c210041f589e289c327b41fa89e089273cf45bc83f5175d0de65d8886d07ee2dea178c86107d221e2069c0d306f215540bf844b05e2166c14385b509260a9428982d68927124c0bf860b082643cc3e1857d0d761ae4346866709c211ec515878715191386879915f09c21c9450e44e18e4a13823e1caad08f638ec7624787906210b454044e1904610b452c42f182fe0de406984930c16104c20a82f1155627045418a65155e45f417e80f1151e10e422b895302ce10ba178c0d302fe0de4249841515562a0c4198a2d155e2a3c2b583a306ba10e422b842d05e210aa069c4e10f0e034c1098a0d0f8605fc3e5c44b22751e1e270821301a60de40bf8413141a1f0a282cb391572032c42344e186f2283406984e10c1644e42a6817f050e104c28287871cc61aec34687c68a0b299c52d892714b113862aa817f050e112c2cd850509c205fc20987c28f8f11ec39247c3a1e644e42a687c30a4f44e42938a8c8f8743cc2be86bb0d1a153423d8c970872457a31cc4391521) (ReplayFast.packedGroup 6 0x10941318e370c72124c2738e348c73400c6d8836f1fe103f60e780fd06f6112c212826303824354695811d9f5a07bc7c440fd8dca073c225842506f6098c14681b1024213c40f181e509423ebc28b85450c7203f48c7888281fb2774148827b023a03fc07e49dd88962b72372c1cf06f60484278849f211e028c225842504c60a340d881e31f5e18e4372918f1f123d640c989528dcb3ebc84780fd024d18e62128b7d17c503f62258425021a03f413b91671a32448431c89dd0dca2cda4eecf4f1b4e1aac0c98f7e92c3149c35bc4830d6d1bb601480ff20cd1b9614d86e48c733d6458081931f1114b637689e08a4f06bc0f14427834206f20e7c427039e0f942968470884f073c2138aaf1d022a6a213c17f06f62e0c5dd81cf8982154c27881cf1412109c50a89d1155e152c31c8d64884f0dec0e7855309e228242138cdb14a6290414b8a8f154e2aac1ae8c0e884f0dec0e7855309e228242138cbb0d8a18fc35c90550a4e25842a584ef1ad210e451b45278a9613bc6b484391491109e2ac854b13ba149c2a589d5139e109c4e949dd8a9627744eb89df084f139c2134527852e1a448da91030a4d28262cd828710d528164a282fb1285276622189b2839f073c557817f142a27442a58ae91ac927462cb8593166518de18183a7079d073e260817f06f6073c5298a41052e2f5c31b9055154e2aac8d88f72839f05fc1bd81cf140a152c5ae9172839f27444ec81ce940b32ec362863f0d7241545028961852e2582502c54b162228245958b1d084e2ca24e8c54b039e274414b8691140a114c21c8bee9707294c54c8a41052e2ee431b90550b7e2a0a588c54b16212da62dc8f4e962313bc8224b0b80ba017c84046b789e21ada582c4e10a3116867d085a11e812bf67ee8ff30b723fd2571c06115f927ce4f98fa71b4a06dc7a649f393e606cc0dd8d9e93e7364c0da8f4693a3317c4e846cf80ee08322e9c07b23d114b622685d306f6112c21984c10a5a2b8c6958e370d9e0a5c5858b050b7227ca585ccdb16222f2c3cb8b248ba7112c0bf44e180fa08321bdc4f109c2112c1bd44e189c2174a18fc31f06c9174e14584f10aa6174c05a4af182a606b24f9c9f315e1267e54c8c151af91f0e7c48fc5032a25522e9c7c3051604842788b0b0ba6081c0b58895835e07822e9cd2b0ba5220e6d8900706ea3fc2437c135218d174e3e18b4f1a721f0c5a78b0b0866048409390c7026610940e288330ba628544cf889510de47b44414b4f804631fa585c28b02fe081c88782d7054a097a581cbcf06ba2f723e1c28b09e2154c3e180b495fb0b940144af1941238d24f9c5f108a6326471a487d90fa2c0c2008b0a90fb0ff457e487786c6120417284a08d9f38dc3678a091ad22a62367ce370d9e21da3e1cd2b024221f4278828b03be38dc2198d29142a35943e1487d89e2048414581df086621f454c8a091c6e35a243ece3718d221de66d8a75151e333453246cfa332114c66c46b78022009c8b645d39c6e31a20e2c1c51be603946e441df840e07920e2c0e301d63982090c1c503be04848878bfc824307140ef855309e21d4c090917d04bd0c5e12f910e83bf07142a984f105160c5c0ef44e18aa613c41458317889a02d20efc1c5051613c418b84c11736112c092812103be01041858027054613c46b38af118d5077e21984f1098238dc16084a10902120c15181df061e106c2708e2d1dc23e2478b86b71eb10a8e1038b2c83bf10cc0d681df1a560b3c0d683630a8a38dc16088770a3202341cd808703161b3c11a841b05462edc2e990bd133d174e43e85d31c8e135c5b48dc717dd21de16782910316106c43b8bab133d21de27b869110ed077e71b82c1061e077c270cb7d09c22d3c8c741df884a2e0c5f58d291c6e077c50a8d65178d077e71b8c69153234cc50389f31a1a077a6bec97f1c962692634d1b51ad1317e6be89cf08a621925f7ca091ad12fae76c8f751e0e386435bc1930d6d2f9e69989c097073d1c0f88f6086f70a2c62f4317838a0a2c278855317de127c0e2828b09e2154c18b812501690c5e26081c50516154c1bd8b9b0b4a2e0c103910f05ae126418b825e970713c45c14b9b8516321a1bdc4c1038a0a2c27885530a7e16d40908b8300d2443c8b084f109822e0c10382d70522097c2129101046a0dec5be8b9b133d2eae5be8425173742f45db499f933e2e6c028888a86f7109410384c10f660dec8c7887717ee26445d58bb690ef142c5db86df10ee2f9a1bdc425040e0b0434f91991a560a8c43e8e4709ae0dec54b4b83807e2e0a42cc25118d209320e2c859038a11345f584f10aa639441e78e4d0a861282728c12317dd393601f855310b207142268beb079e14fc0eb86b508e5342e22690d690b3154c5f581c509e22164211844d07922afe29f85b490b307142268beb0246108c1e847b98dbe2f3c22a8be68dcb46142038abe83bf42c44f441c583be166c2788553050e21ac6958beb03be2ff4034859b09e2154c143886b038a0e6c4c8895706fa106c090812504c63fc478b8ffb200638b4770900b066610a40758858838b077c5f58bfd0b3613c42a9828710d6130437284a10a8a1204241841b00d6016c68587b9005203fc13f81c51f5e098c7a28b4d12e9342e2cd828710d6098c7f890071e8a342c0928cb29a17)) (q (ReplayFast.packedGroup 6 0x11c42aa8f7b022e0f145f78003022a0cb41e283b7082a15546258c5f186a30c262fc25f09a608bc11d84b10a9130d60f58c349897017401b84490aaa18dc18384970a16097c6588549047630c469e8c3583ea380a618ce1b03d2381a5f7c111000604540318d750fd707ac0fa81f11ba6373c6e887eb18912fae1688c2293d70d148a841178892045c4f4c3c508e1205e0168054822f11242aa800318621c142098beb18621c1420983e513d2045c2798816822f138c08a811702222fbc27991e513d61cac745855f0aba2b0240bc065102d30c622483b708e127a622489e9181f105423849e989e601944f449eb80ca27aa5e8c00f17a12fbe61a80e518aa30c25f5d07d00ca26c25f1c0e51b712f46012830c9693009c0128b48979f05640c44b7d8ade063a574c38305d6080a3f1c7e3028204fc3fc47e3909604f446b47d9861e1f5686a84a0825313cc09447bd88a2338a3d7c4410de51eb62248ae88f573eec85747a9a09a0f223cec2a905b11b8632986e08f2b36fc2be478d8a96111c71a478588f6190c32d8b7d091d17a614485e88f03152c2238d648ef313cc3a9477584e6312a3b2c15d03191cce02f805b03b61cca387c2e106351c2e230858e8e1303ac0728dbc8c97197c32541b983721dc22c4c2ab04bd0f660728e6c84473e241108fe483731de411187750371088e11186f0852b13cc83f4223852a15ac1ec8223019616243c490530d72188c2e28ee505221d9410882268c770a442e24589843e1c2c3bc429587b20a543958760852b0f642c486f10e121de402587610ed23e540a087650c760a5472d463b82820f6c87682958c760a54163463b8c761af4829858b0f111c263bc83f30ec21cac3b48141009e012c73083db1e51162637883d90ef20fcc0dc87890ec23f642ae872b0d8a1da431f81411f2207ac16343d984461de4027804d00960f641f287090ee23f6435c90550f1a11542df85f1052213dc2c4876104aa151425f87810b761e122c4c77907b21c243b8878d07ca3f6435c90550b121c2410f91528b13013422a85890b7d1c3600b800b082e030a384c7710ef21e243c684550371189e2b186270b7d0f661ec878c8b132f3c7c543d98ef21c240dc87710f120fc40258eb70de2039479a42238ef2088c1ec81b90ada1c3c1f9877087b3088c1ec82230b121f5237ad105178516263bc83f30e19088e11186f50b1206e43d487790e1a05041318f188b13088c37a87a90ef2020c3ce87d50ada15c415e87950fb20a6c01b87af0b12161c7f245898ada1de400b800b082e162406190650e1d1e763ce86f50ef211443f1479d84461bd43d485710ef211542b6879d00961c3c0a080cb1cb6162473047a98ef21eac0dc856d0f5a11543d446f58dea1de43b8877588a21dd2384c77908aa1dc237bc43f0c2d0e9604a83a507c11bd611186f50af6012c37b825d0dff447474d46f78f7a020c111857b009a005c36c829113c51bd63de82230dee1b6414d86f50aee1bfc38447bd8ee21ef42ba878c8f7b1de411186f10af61c2e12e870a84f70a1c13d470b80961da48d487608dff17c427c870a87b30f643bc45298342137a254c0f30bed0f661f8840b0dfd088e3b8877907b22f443de83f10aae15f436086b90ca6188c5f18beb0aea1d842b987810aae08a411185290522171c27b84a897c7155c2b987810aea1d841ed8be307e215f435c86230d82194c5f78291054e1d945fec21104492fbe2e384f709590f665e885750ec21dc4027804d00962fac1ec8e7501961bc21ecc7790f7a2f445f585750ec21dc41f885570afa1ae43118bef0a560f641144bef8ee2155c3de877907e22f442ba87610afa1ae4333909d0de12fae2ba87610ae61e045f1c1810e692f463bc8771009e012c3c6845517a23c8a5ebc0e51e552f463bc87710f1a11543de83f117a21de43b8878d08aa01340258e7d0de2039477f4bd197a21e042bb87610af61b6412f8bce97a312942f84bcf8096088474d47bd8ef21e243b881b90ada11543c641438286449402a470f8e1e115437f47af8f5e11543de4bcb889a42623cac79508aa1e725b0c43d07fa2d825dcc04d0096151429b8250975704ec72a4b9b84220a4c1124b8389ca1a343508cfd16fb2cdc0b2819b03b91a5e34b84a096db12f40c544d589ca135259bc4e524052cce2cc91748e9b13943a649d18b222742595c33d0066015225bc0e51dc60cdc25b8c1d000e00046374b29941205fa58ec54d16d9119e2338cf9215d08161028088962310e43024b01808a423c05f4ae9882611c256ec3191ff52786022830a93bb0d9c799499f88723a2a4b0ccab0afd2256280808891070ab4044487d827e1104234483780d23a1a3e1c05d00b604b23d8c43d199d1e8680583db1ff508de11b8548802b0a1c02e805f00fe2f4400a45db852e176a3cbc4370f2d1b9614b8a328bab0fe420687b0892715643d0437b851631c20e7c297106d048621f8d08823b0ea486340f7839e0a3407b844d190d03de26081cf051a13c42a980f7016903f6098812d013e34e207bc37b04c6073c146812109e2112c07b80fd02d622540e090d503f6109408e8b3716fa463c43e85590ba903f614684f112c103de225842506f610cc13181cf051a048427880f70dca03f40f08faf0f86124c8c7899e8f8710945be87c28927) (q (ReplayFast.packedGroup 6 0x36ce28b8d5a9a47354c16f8d49032e353c2868c2583f2358216fc151184a43546ab84a305be348c6aa4db1a342350a6d3c4b5004e227c8e7420383e635840f38d4f096a080a6c1cd831a9936960f581f91a9e35840478381162d367e5e78d4c9aeb35d46a34d9d8312008c06d4d9383d2361e2868d4e9aff029c6f5420383de352c6bf8d570406062a6bfcd47011e356c8d084b68407009c03e82029a430b9c69043838a1a3582106c20d038209cc6bf8d4b1a92150c29c90dd010e0e141c18d611aae12fc6af8323094a0aec6a985b90326268a6c1cbcf1b0308cc6a84d7f9f5e13141318d5096633ebc6a64af586921b3255ac3230111214e232845f1de507f60fe8dd48c1f183c598829315e92116307829b052e2ad241fc1cf108a214a0e7c1cf107d35f678b80e91cb503b607480ed01de36ea6bcc813115602c44d94d7786ea0d9c6ac4b6d870e2db425e8027040535d62328335071d34c62a8820704c634c46b9c5ab1ae3145c2394d318e1e34442a88555083d31c60728c8c92cb1544698483987ca16ac237870f98e215442aa870f07ce0fc453a470f8aa220e4387489f870e080a41cc3eb1531203e7d790d503c5202e003831a839f073c41c462b8c56232a3f8c7f11016050409e889e9017259409d88a48fe3203c405813f0fe12ac614d8ab087bf0e8c1ef4d6f887e297236ac4e70da90ec61cf83eb07611e8e1ae8db287b30684030805b00be01740328d9d1ade0d7407987a282f305e41ec4727888e10e43934723888e110c3914d6d8896336a66fc4490826337a3cfc5950b2e1e7a6b2ce4f02fd1f7621c843f0fb92e3602d805f17191f1622184390f8934561ae84e71a2a10aa357c4410d5d34f678680e51d1d34de0718e249a670a6c6ba4c959ae23732585cd7f1d76044c6f147e784262c2a3d3c05f00ba084c13f479382263602123cd79048d1d7e2208c9482c301fc0b082b68e631e9c3f3875f0f261cc2140c05f00ba0ac41404d0d8222051267cc021001a0c323a2c7450e66068439c421d804e009410e4ce38b26139c223861699b716642da4cd989ea0c1c7224ccf83c6333604585ca83a3154c0e84cc386021d3263fc30114e931c62a8855514d2330c53d4c6f92962a4c0b389b883a307440b8466fa1f219ba387c55514d903d607a870e98d311e482c4c538aa22a0a625c4e5231125862af8960986315a48ff4c0f80d207925fec555051a314a5f7c16723152fae15a80d897c715545cdc24d04a204dc70480d896d70ce47b246db80221b6a57dc16520c12aee0c08bfc93d316bc2d8812c933f009c00f801900220a1c8bc47eb8aba114484b466d8ac619b485747b78b5e16cc0f047a9889a1ea23cac55916ad1d3e3a784011c751d9e02283c88e3f0a841088268844b0e8c3b341fd8e3e07f41124721889a0f3a38fc115044919f608a810f1ad9183e5b58afb05422aea306c56903022e6a2f0c37f0651116644185c4885f10bc089810f1b0d10be6bb81151d85091e1238d5687bb08fc6a543d99aba377c0888df2853f37640888dec848f37bc0888dda847f373c0888de4844b360c0878d7283fb044c75f419d82ce2a820beca2702ce26aa0a5c4d70f6d051e0188054828703bc0728e98822f03bc1ec40f9831e062c11d815c81a310e421740998132033a05bc0a1017900d622489e90069026e145812c80cf11246074035875a116c1608067006a026c075814b0c2217d405b4067889211cc04d806306f60344224802d08e2104c3fb88e5058203e4001845b0aaa051c308860f2246444402b806707260e6408b8c5511ce050c7178beb03fa388a0a1c1b10e421c7c22b88f30e563f3c44188cd11a6438c0ce829f1c29045e001912117d607f46de40f981ca050a068c06306f6026c224845b0aaa034462f83e5082a03e40168c5500060b040a3860f2222019c0d881170ff203940be8224822f3154001817d044a0f6c08b8e32844b045c6e040f998aa0cb48a8838b05ee370c72180e50ff220141ee879481a30cb48a8806306f6026c160844908b6155406881470c1e1834888867d01f200b403384ef08e2390c1f2841506be08fc71e40f9848e0b0404d845b0aaa112406881470c1a19f4307911121fe1844883832d0006018c1bd802d0672019c238841506be03e411284ef1b9608fc6e240f989de0ce469b80990bda03942cb80f9183a15ac4cf8804848f026c2aa844901a20b0404d845b028e183c888800300c60dec224855508e20f9420a82471c6600b403381b1022d091e001835f0582051c306867d0c1e44440168067036213bc08b8e31047f10a41b8891523ca116208bc1eb03ea07c46188beb05ae380c08b8e1281a30cb48a8800300c60dec160845b1bb600b46f081470c1e444403381b101a208946eb87eb03ea07c416a8dcf1ba2045e14185e081a32f8c6dc83db0ff1026e62f8f7b022e0cb4625915117de0a440888003022a0b04224845b0aaa0f9420a80d11bb637841128db907b6026a112c1370d92036411a8243047e091c00780251c12125c18640d1865a04d408680d082fb04d419680d1820e04143a9800f004a458a04dc02d01ca052443c86112246441c02980cf01a205f404d855f0afa17641124c5f889211c2625c44913d130d60af81ac97df3dec5f78c318a2e0b625f7c0031ef611242aa8beb0892) (ReplayFast.packedGroup 6 0x3382674c44319d1355e2a58e349aab11e46184d538aa644aa328c3f90ca1143e2e3850f05ad35468d5850b08e916062c088309a9f162c8874d4389e641f22c0c5811a86298a6a6c54d08f213ac83b87249a9710e45464d4988f21c926a3c00319e516066a38aad09a22aac6a486430d8232ec1f285809a93131c55284cd153e11e42c08413230629ca6a3c4d115561604540855d082629cc1f28751154a133454f84790afa1aec34691828b031344555839508de11242258d4714e6231c5468aad0ea22a942ad85809a8f13441ca846f151a112c463844914e62aac2ac85818b0220c26a2c75512a133ce2aa8cf29a8701444a84cbd95022fae5bb8aab07f220c25d6d1b51d152dde2688b7714c52de62658a9e96ef2544028883096eb0cf4818422f851208ba5b9cf1b01ca3a724efc4e509da277a126c575049a2fac12848578a9a153c5bb4855883e0e54210460b90aa0fd4305485590aa0fe42028b7290ab21541f5885690cf2de47658b7510ce0fdc5d64c63878a4232614c21d05dd08a60c080cb0451309602283c5211e030a60cc1a304a1305e77b80e51ce107261ae81c909b52d1e2a78cbc9663157c58bc54b22912bd62cb82110309117614b91e519761b64362845d15e92c562058cba95eb18fc5e145bf852e16fa574c20b005525ce0b8817509e645a24b5c43f1e39210625a818e907f018c0da85a0901f0c0452b475992d61d6417d89728eb30c044b5471b837606d479c46eb918a29c4058882e8cdf11841e9831b0cde103a35fc2b70b891ab609b82b68d530a4c1508b4686db0d9c1b686a88d4f0cfc38591251a59148e096803d0255123630285230919192604f81048c1300f435f460385de0c9a270c7b9180d12f61fe8e8a897312e40cb81931de912e677481951dcd12de279871a87072a244a489b70eaa2a2a1bbc52320c10c3e2ae8a7885bf009400980bc8307060c16f840508162eb216fc18317a6060c1ff8bb084cb0994444886d07ce21e2132c26522b6219a132c3fd1b19093e29c8547049d08be10382d2841b10e4273835d06ee0892101c1431af907ce27a84a0839f420413c80f10d4d070e150821101960fe4708415987d6024a0a5c4230795042e88a812681270e7c1808443075d014e2a285370499013e0e7883f05360a84420402b85160b5a000c02b043e052c6a582651a8600041018d9e805700040158d4f009e0242015c14b1a9609946a180010056080c6a6402b83e6354c0a58d4b021609946a18d4701ca024c029815903863514356802b006235240e0816e83e707e46c38d60838709dc863410b8216352c0a5c1e903ee0e0a085cd47000201dc029810b1aa636946ad822f1b71042e6c082651a8600040c790d91a92065c6a7808f0976356c6a38d571b6212da030c32d0b9d001e2598f048003000400381e91a95013e285804e800f000400384b5009f07b46b04007800212f40c540019a9e00046c18d5b009e352c25d8006809f353c000804f00a601846318387021501860f78d4c8003145c000805300c2353402f81c280c301846ac8d571ab60cdc000805303de352c3ac82df162e131c0a58d6080c30004029806103872c5c6a5850d021707dc6b040019aae180c60c8c17038616bc2d980010c12143428b8d611ab607dc6a5830f101e138425c84c7098219246ac81f31a9a083408585488c9330a4885865706ce355418483c11aea3572304c207000113865e790d903c500062868d610a2e356c27081f71a9635441678d471aa600046dc41c39832305c0e184e10a2618220e1c5131832305c2868d610b6a070c6dd46099892354202bc33700ad180e6d9850d1ac2180c6a584a51aae128c3048cf11ab20d9c8688d548c130d341a48d5509462ba46bb8d5a8c07128c7d78d4d0a1a07cc6b045d180260d9225ec15903ce3532003c007019d08be6a88001843e08e4119823b045e350c0008d5285bf12d43ac426f85c62bd2132c0931b250536047912c821708bc6a840fb870a0d92066c1af1cfe06a2049c0930046062404980cd1ac207e416f40cd8126008c0854093802e007401180531a9607a40f78d4f1a9a024c63081a88127352c0f78d4d004606bc0fb8d61070a35641c38d5705c2357c00b81ef1a9a07a46a781f51aa6024c012800f003a0994812827704de351407d86090dd635240a680310ba1001e0138ae9064e35641a48e82800b0d34573400181ca000400285dd21f243bc066800703f235845b68d57162a07c42518b30800b306460b8b2b1aaa0b9c02a832d066e355c25d8326800300140008031019a352430190d50c92128c58a8d57097a30926c9c05301b134b6077805480a7014c6a58d2d1b263582696c05303ee352a1c1c3831a9d348e0af81ae86970d2c2f0405380a636746a842df9b02354a067c4bb0315014e6a38d431a46039416f8d61021605446a4803100a6177487780cf1b0e354a067c1351b4e34b406742df81ca36f401882df1a9136f66e18d231b7a1ab46a281f9026a354a691cd231b96350c6e18d611aa2371411c90d89b97348c0728d469b07145c6a74d239b06063c6a882331a45360e25a8d6103f207cc6c18d529b0f07ac6c34dc59a92065c6c34dc39a8e03946a1813703f2354a6e0c449079d367611c8d9c9b7f0d2c2e74dbd843e2f3c6ddc1f31a9936e65e781f11a99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e0dc803700060e5400b8289040e13cc679800b0ed22a94026872d0e31002e01b84cd051201e4005844b0b9602ca00bc4cd01860e54224844b0206002c00d8311003205cc00b80bf0e321d2c6fe8e0106ea0002026c04d0ec2064c0cb8e028187030c3b5800b002e02f400c816f006e000c26685130e961eb438c8c3b189237ea3b5c00b002e030c05e801902de0e54266874b0ec22e4438c40c3806e01e400b800b0f5a030c88a837a8ed300dc14480030016006463991368ec301346fb81951bf11ca62aa86f98892336a267c3132229012e1f69156806f00dc8aa84cf0095100e9048e2080971be439481950806012a37cc76122661be2267c0191c3a002c0ba84cf006d1d8670e86f9006e00643b587690ec11dae20186f90e52013407784b88ed331dc267c4cf04c5100e0dc8e1d0a2e13343d6840280971be4394804d009603a47a681931ef9012e026804b0e7b39940c98e6e8df31be4268873c8e8f13d45fe473d84c600da394c7290e7a1d1a3b0c04b01d91cf62688c9c8e53452c01b470d8b2a2c42378c4eb177d0d862758c68828713ac58b40378de2012c00b800b006e0eb40619120806f1dbc01b8e1d0ed2012c1b081430ca21dc20a1c04b0286013402587610ee2092c829829119550d8620981b8806f00dc3c4422384463a62041c3c5014500de026804b01061ca45dc836113e241c46bb86f9006e1dac041804b009a1ca45dc836113e241c4386906481071da404184d11afa0af43c884c50e7a0a6c7d1473d806e01343da8d030e791e4626887909b0315bc2c64d7d8372134437c9071082a447c8324d77883206e26bac29b1a052e462248b909ad7139c84a498f9f5e263a6b4c6c90e05124623c84909acb11341e84d61888a02c41d84cef8aaa02841df8a62992b1d34585ccef09a9044e5858c94821f043c08981111be1043e000810f1b15357e26b8fc296172c2c08a810f1ad5338685e8ce1150d109e30f8426836706cc6c742bf8b820afa6aec92f122a115c4844d4b850a09e2132d04d079d060e0c182648923190c3298491032612aa6a2c3990a3108ee11d8548966b16442cb8b3499c32a6c22b8a7a99930a9c1418278997b255463ac167138508de6588236970b21bc0934a1397762e641f98860941f2eec43c8b8508122f4a325ca13141e13a4605434387d24244325834298970a344644c0d8a9a312a584cab116112fc614b8bf097f306543ac4bf1858e45348644beb92021004479462b8c5629da5e1c025002603123c6c4e70f192df641988c9016229d25bcc13f17852d8e82a8f72910f07d40f88f6e885710ac5b1891d0276221a5bbc7f711aa050447445418a7614cc2a085471a4517e61d185f904492dd63dc8bf8918f13ac670458182821602353c0330d4d04be21e812e906f15c45be442789d2109a112c43904491f46145883681a7122c06946ad88921f42298c531118d090e12186ac96c31e0c6b24129840e04a258ac3d31b35124e2db8492802b008400a452d8af614b20efc4f303bd2aee0468c7a854713cc15146ed850e1bb2556c4e5234d198621b8660955710f4606471389d61c4a216c56308592a9681f8c74802b003400a452d8ab214b20efc28903bd0bc630582f0953f13947db4a9785063e6a546c4372079121e10a8486950305c40ba81530f6d29ce2a58a8e868b0d144c84a63808642d2528c02501b6090412482ee947f0104172830c859b0b342da47298a721ca2515cdf514560cfc1a0901a94572dd480e49bfa2863fe24a8c449082a11ba463c5370a8a14f4301484f817602e4242479785c6439a215c42b027a050446e442b9992213a1b6c6190f2e19c41b6842a8b032f0c8a68b1481c3160454b8b771556038454083f10aba15f4361867b0f7a2a322fac97303c903860708a510b0217d454b48319d4e160a327c64f2085119e22a84668beb050441845a389e62ff2256c2931ab50a862b5831908f2060425542578ad22aea070c581152e038454f84cd14c60e3412b8aad01c22a7c2658aab0b022a5c2668a63080e352c6e38bf084af038454f84c1154a095c2658757155628ac4a8855b0afe1ae431185c705220a9c55d8a3e84af038454f84cd01c22a7c2608aa51502159c5f584f714c60c6412b8aab217e1b0432984ad0e56470c515425796f2038665e854d1a96160454b825715562a040708aad08aa0a844df84ed1ad1038612b8aab0ea22a9485f86bb0d1a11e43958a2b150215742a680e11a8a26fa070c0e10bd22bd41538a3e84af2a042c08a9704ae231c41884c5154a168c8a78aad08aa13448608a630d0a19ac07090ba8b4713145528d351a9613446a68a6284af160454b90e104ae2a021f0c4fd0ead0a8615083a5852217a212bc10d0582160454b8beb04ae0a445bb8aab054216641538d35074a138c8da8bfd007629ca1d2c581152e352c68442a18db22ab212bc28b0b022a5c2f482d502fe28fc1d28257145620c406582a0874b16045f585e902fe34d46a58aab0aba2eb2150c2a10e062ab2070c3a3151902ce279820712e6077a01dc39f0aba0ff421e857d16c21aec35c865f0cce0ec48ab83e1074a00ec07080b30bea168a150c2a10422189a16ec75505ba31e21ffc14107fe45726adc21121591f4620a83ca86571f4419583ca95ab10ec0798ad49ab3112c23b4ce18886) (ReplayFast.packedGroup 6 0x2e0621c89488e0b036c8a383a90e092dfe36482d495ab0e8c22b8ad496cf110c5b348fd888e110c47e4aef87020afa4f8c55509e6166c5048d08908b010c09347938abe156c5774101850a009400789f102020222307c8450c1d19f60708a47146a26d471c8a208a130ab401585090b8d0f761ee867d0f263af256fc55b15bd2d9e22388fa95d713e40704ad395d60ff45694acf89e2154c84c49df887e110c56742d384be0b4a4edc9df13b62d9a48ec43f123922ee221844711752dde41683f914f92d0e1088bca95bf15742af8ade9683081c5df4ab19562077259fcb3301ed279e27784e713cd2cee21c8a5a85330a644aa45bd8ab216f259ccd591ace0dea292c525075d27562cb859313a92cbe1468d52961315742ad8a7e95f3227c2e04acd8116307a564c03f008604c2562c5370a8a14f42a185531832027406c813715892b1e16585b4914331544504ac58906062c0294ac389ce0382560c13f08d522b627788ac957310fc223891a95631b4c0f049e59c5a03ac78b49dd88a23002244c489014127162ba82b50b891dc62cd8770919b165c466424f849e068a4b8c391072e02224b7c2af011120361fa840d101925b62268543109e0f2a4b1c0e51d2d256e007806b17092546671870d11ed1d9e3b383ca91df283430b4405880a20941fc8a68880b0fac20288268077115401d48d58b22432a466c593165d228604e8178908f0aa4044483b941e15223c2c44711a91d2e223843911cd1aa63548a648db313943c246a98d521c44519882303862962354c6a903722b34563883b159215643a5829119de1b623a5c5e9138a2f244ad46d98db22b0422b8ac28e3f066c09446a9943a28cc38886a9108e070c59c46a997fa1aa2388c1b914cd1aa682786bb0d8a18b431f871f03ce30da313c0cb0c4d1416229915885270a4c55c82930d522be2149cb0905262ac456641b98a0a1cac3b48505229e06e43b48bed14be05c44504295969a250a0dcc769037214142cc88ef17da155414a82070ada1c440ef8129035e348c00880230db60ed42e580db011a2542388c1b90ed2141447784f30b320a2467984c514be28cc2a684eb0e962fb42aa829508661cfc3a180db119a287452c8a5b1046430c38848ef8b3206e42d1876902e223bc52f495193ba250a477cbed0b32168c450cd691362250c50e8a5914b6208c070816701960d7473445059142442428248eb8426168c6a58e7f1f5e217605282548f5f153482c45058a0a22843b4856d037216640b8822b07ca10546b48d0914be26c42758a430a9a09643d781671dd62ddc09f8caa8a0b1da4450850505661c0a282c769114206e4262818f0aaa0ecc5f68b9d089216642d180dd0e060a4442e854d119a23ac59d8b4112c62ae45a1850503020d7473b48eba2721abc5ca897116fe2b1442d818101962eaa466c8cd11cd217659f885d17262e041f988ea91431da44a888ef14be13144f28a428f5f44e44b8896f12da1fc445084510f5d27965198943104627944d8814102ce080416e8427173d27964f28b950ed62e5a477c1b911de1da23a5d139172a2e245628b7f172e0d741d1874a92a316640dc87690b46297c03388b9148629742a6913909d62e2a477d1ab0a162542466c8ed119a23bc47287f711420d7406581811ced2f2e0d08e72886315545e5426d86ba0e8c079826d086134262d1817e973b13ac2738b9c966f068459b4d0388463c5a677cacb07f22b02388c0f30e21336e3458635166d32de3da83ca996311046844cab90b62dfc562813b23292c1e0d08c8891d3111c21f88e8822f2c1c5a28293159503a608b8ef101d2394a64ec16714bd27764118c9d01d2039479089dd1e5d327664a80ef1cb2065c7294c959d6a3a941b38eb298ef31dc64a836906ce36a264acfed06ea36b263bcdaf20020dbc7f74161855605844414c7390de1712630c02b0b120b6a624c2f71ac92ff6532882307f229623f5c4350fd52fa65f480e0978b34640954bbf854e00aa5dcc5c30a7633225c8c55d162d2e2e8ea86ae91d72e4c5c088eb171604fc85b87bc8017002c677426580160992531c00b14c508de0058236909f002c427448580161212574c00b15d12d1e00590fc967b002c690414d8016053255ac00b15692c460058b3c95eb002c65b4459801611623d4c00b0f512b8e0059178840b002c10248838016220a44ac00b11291bb600586ec954b002c5714a1380162f123ccc00b0f31283e0058cb093db002c4f649f18016419a42bc00b18c1082e005820a8113002c0444029801600a23dac00b20991e4634c8c308f1314dc2e047718626034a3b7c0b110451db609d82c88e77059484546fd8e2a1cec039412189de0482378c00b0aea171415a8798810b110c18086f10a3a147c37e80848c67231c3194719880a1c62213c42723151d2e23e874a8ed71d540b38201084f109c34a41b98372295a3a5c2110ad21a1c35191c883731da442b8a5f14b60c0427584430e9606e42628b9e8ed31d44269476186ba32523a5c3010e6b0d748e38c948e33231c78541b9a27231a20b9c28905b5040e18387cd079d024e8c18f5f0125030e5098a0e817f35fc06c40b38892108203cc39f168d002e0058734809b3fec7c484a5201900de14582da8017002c70e401b89ce1db200cc39f15e9005e7b681931f3d)) (q (ReplayFast.packedGroup 6 0x10ee2d985b10d2d102e21f890c87e3139c3c0437991ea23ec18c88e2852710e445f4261887e24120e1cb4b162d06162c9854b21a5039e070818501ce20720c2c1c301ce0fe451040e781ce10140e140e7830a039c2af854b0afe1af441491b50e19097638687fa830b070c206857b17fa1eb40c241f386021d82073c0e703e6157c2a5857f0ca21aea114c3f5104d089e3fc83f50fed07ce0e1840d07f2039c2bd81f3099a2ff20f9c59314fa139445e8b8b14f1061685381c281cf070c2bd825d01ce10142af857b214e06144b2882c830b15fc35d867507ca2d5c17b8d65018e451c41383a710520d8c112835d07aa3a52073c1c3080a070c20683f90abe06142bf86b90c460a341f28555045213d48538d6d13e207cc149896101ce089c1088a3283e71dcc1828cdf0e8202ec2a187a902d607ca114c1c3081a15ec85389f10f5a1aa20c2c57b0386061413083790af609741148555186a0c4c15c804f1a0d09860e1857b13e20de2114c84d07e2212a0c2c1c30af60de40e1840b07f215ec0c28b53089a0a343d68b3e830b08a467781c3081a0fe42af857b0d5206140e1840b07f22d4a114c1c30af60de42cd81c308160fe42aa831316a506165aa857f0d76164c2a5847b16ae061417b8228838703840e1881d04c2070c21d893d099a12ae0288a1c8877160c35d868d127a05f48c58a2684c3070c13085830d76152c67188b284c3139c2bd81c304c227944b289df1a2509860e18261144e160c35d88c7143d09860e1826109e6160c361867b051a351c61a8a25145e05046728a2284c3070c50d4229873a1d020e1c2290386157c2be86bb0a96272413086510abe15f435d843b0a96338c02888b88877164c498889b09d22cc421d894884c312ac2af857d0d7615ec130854b095a1854328cce30fe518562af857d0d76152c671857b0842194445e44ad89e2154c2af857d0d72188c35d854b089232cc3b644ab8af609842558b9f1a0512ae2bd82610af6108c5238651104108a60e186150aa613c450489e5099a13042af857d0d72188c36086530d7618b4114867d095638e45d58051146512ae255881913a612b44fd44ab88fa060430684ab13960c644e6467d8c2a070c2a984f11412279426082290abe15f435d862d126238e449f42298abe15f435c86230d7618b44a08821146219f45278211045127962a98003062518562af857d0d7618b40e184f10aa6185459489e5175613c42a98b290abe15f435d862d0af6133433e8423186d2d7605d80b915e929ee266842293cb164c2738b5d2129272626681c292cb0a3425ec44d097918562bd81c30c2a10cc2c984e71c2d1dfe0c08a4e8c2b0a3425ec4cd167d10b60ca8fbc859313cc104854103b9070e2af854b0afa1aec16489e50592070c2c984bd14de10b45068e17086e2a22216c55f0afa1ae4333862314fa13cc146877f105a32ac544842d23a62a8c5498d6d0a6614bc4e48798897b0b240e1855f0afa1ae431186bd0a9629f465589f1141a328a164c1c3097a0b24272859311764252164c55f0afa1aec346918b09ca164c2aa8615089225941d9846d212a10ec1648a699012059c40942c98abe15f4362863f02760b240cb894892cb157c2be86bb0d72188c2a5876d99c6306230ac55f0afa1b1431f857b04c22e7c724876d0c2a11b4637844121291db6413882b19621fca30acb9f0c2a22f44a381970ed918560658e5b01b6346436480a71cfe3c6451b8451147112f60e1855f0afa1ae431186bb0c5a185453484bd12ca034c53d49658afa1b042bd8261051a13cc4b2885500060c4c698919f0db112f62af857d0d7629a427285930af6107c61b882b097a2092534c8c714d130de2bd82610ca118562af857d0d76070c35c86230c5a185446c80d3186e29ee5d584ad135a350449f48d9851a1c162798d468c2b070c2af857d0d761a348c586c50c7e1ae4311862d0c2a034c61b8c6f175612b40a089ad18f224fa30ac4e50b2642542af857d089a15ec130828d186a2f143828615087e20aa382c6b920aa29ec54290a9187118560658c590b45070e526855f0afa1aec6848a470cbe070c45b88211ac229120e1c55f0afa1aec3468d210aaa236422483b30abe15f452386b90c461b043298705148625044108a310542070c6ad8a4f0c2a295246ccd0911b21394689c593212934262af857d0d761a346848d2092cb259468983129a4329348c58d159282059c4d74d098abe342452684f3051a15f435d865f1a8e291c0ac8a449a1329342af859309ca2d7458b4cef842228c24f2cce31185042e06e8d19228e01ec08546518ca2451c4f24b9fa35e2e7a382c57b04ba1c144104cab905a12b451d4ca38e1a2a2261bc0d30cf930d62cc85a2983322f445b87f3095a22d2080c01d020130062cd8d0882c30a9c0b0408587fa02121bbc51b06ed1fae1f887ea8f57164c651448d8a9a12322cec5910f5512f621e84bc85470a2415141c989ce07221bbc59d06ed20fe0fd883e97db10e468a4bcba1ca30d2556c44315592aae2728aaa8e27110c3894ae3a0962b8a5e2d14717892eae4098e39103d2e7e6cc88c0972f13cc67949e18a920b9c1df89e0972b1f7484a48e1888e23825c9c9d121292e2e21d8b309227111c21c8912923b111c48e4b8988261802382c4130e0a19425c2c44314e1) (ReplayFast.packedGroup 6 0x6a6090877d0352466c44b4049898201220e1c79f172901262bd80490386048437e872b0e4613d414481e50546004444b85cb1576368a3f5c9fb158a10ea37ec1210e5613c4472812119ca438c2bd86fd0fd527ce4f388e88fd7108c29689f30fd523960908049089223943ab850b08e5239627880490892154c0d6c75303591fae4e88773236a2c5a0d6d1b50a5a27441498b1680930124090857b0e5603da024c121035a0122398c2a5035d06b63918d068093048467284f10af6012409084250d6e06b43f587310eae1c1c38a80750316004c4a886cd1456250a3f5c6fd0e6303044724723854a17a2024c57b0fd613c458081210942120c672804905122cb2024cb01024212842418ce5035a0304024800f00ea2efa024cb010242339439580c10942120424186fd009200a43918d8523ca1cc2580c57b16021fae14587ea960313c48cd812116020a240ee8cdf035d2c063838b01233604845df81ad19cb0a0c66fc2a505ad2efe2bd842111cb27cc6bc8e2103ce3862113c447044e10341fc88e494331334178460b884211d20e1c28b097904866728bbf0c16070c2bd84bd050e0a3450c89ab144a28842cb8120977f182c073857b0d6e337c1038129177e2f620e1c60b0af6070c14684bd1a06039c0e18d078d6e0a8a681c60b0386039c5a08cee8387182c07381c3051615ec25e41c399ca182c0bf855f236a34d40e14cef8af62f62672c60b0af61fac14580e6977f2efc0d74cdf898215ec30580e705161fac5a591b501c2164c56947eb89e2154c6b68bd88c17337c3f584cd0c15337e3f588bb01c2139c66d4ca39aae299a287c3990726143a5e7d0f3162d1fae2668cdf01ce15ec3f58129040e2f3c12f8b4c8fd7328c4a58943071a25243f5894699bf328c66f91b5098231a42ad8cdd199d336e2a5858319b61aea66fc54b194646d42c186bb19ba336e89c8616999f44e458b4ca3899a11240738ca30512000c6a94ca3994611246b84ca38982328a655ca7901e622f2651ccab089215ec12f800322ea225c21d89fb031a1acc2988ca299673d640cb8fc499570c0c383857b04be0c9c0c78ca3969a250c498894f1136251c03283191b5531a653084071529102e35e870d0d76164c671840b0c2d245e2f9891698b316cc0f248e9a27223a484a4c37899a2eea3b0c13f0ec1149629286169833111c8c34c0f835e2cfa42ec85d1cfd2f6626680f68dfb01cc68d86fc97a7285484a4bc180a2201a5c1c4010be52dee2ac8591162e24de27589368e2f0fcc38b493789de24da5a9c51313e52d0e2858a2a8e67016c4a889f30e65237e3f888de964b0d7459240918a1a0242598c54902c61ed2579c08706c917e618c85f892730d744404277824e09dc2e1461d914e019449c40918a16024444a41bd837a1874162462599b6462a256c4f30959183630b86250c192b4e84a8ad3162d25c62238439122922660b38b0a8fdf22642208934839303cc1d181c88f2311ec5c187908fcb1b242f4436186020d822b5c2ad12e22fda2b4c56915c2159c57945698ad215ac5ec47a589d22d0a374d12103fa1ba2294c47b0a511d760988b3102551cbe1948b528da32ec45e0831916f510be2a686d087b31fbc39787a50eba0f643f2429f885e0a7c0004b67a0ae11ca083c107026a1712384c7091bce038c72c48fd8cfa156c5b3467d8a963a2c2be88fd08861aec35e867c80af00c402b41d385ce074a508c4eb14212d5628e8b0a95a7156c2af8ad2966301045aa4851966221440a0891e942313bc5084bab8a9a31a246fcf3703ee3bf2324d08117161922428c8511662237a5c6cba506ba2e3a487c443121d2e2e13c81352101222675483331d612016444880496eb036c8904b558262445403d90c696a714e429b82f4967f333c0ee4b31827a04ec5b24889911204fc4284b0b8a9a41aa511c5950b2e2c923dcc0030a9113863dc84e116ea11445ef49fb89e2128247acd371d1d18be47a862e93e3127c26949e5878a2c0240cc8191349277e89a81932261274e4e98333067a40524e9d013066e40424e6c181100104461238333085e00044e681111bb127366f683331bdd272e69d8eb488ff11fc56249c9870e17024dfc44d06110976223825c918f001425f489789e2120c250450f9106143a1eec11303260f72426c8791102115c44b40c3909a030a406c80d118d21365dd884c92cb112483e49619f060cdc7c345d98afa17646ad4951a2523df40cb8f3e921b3da419b8f66880724340ca8402921b383c0718e7a920b3d4c19b8f5691eb06547d08d5f1f91238e19c916e91c33e6419b8f9c91b73f041998fbe91af2c2c8c548c790220fdc4c548af937e450c8bb484d909a10241f78878909b22241fb8bd290970f6c7ff481d9e0a46aa40cc35d13291976314865c865f0cbc60647f790f22f4c09e89088e030ee42a4434385f60d0a37dc2fb06320d0a2eac5d50e020fd437d476d8e961db43fb47fb875231ca3fbc439088e245c4818e7912211e164708785088e235c73c88da8fe710e44144293888e0a4a3b9c447087222ba3b6c439061d121668e848516211d86203846b21264142246c57f0d761af4346848c8e83165c59843eb87d618ca354c05f00b6078a34bc47d09f230c233ec4e712a1194627990628c2b401c28b8fc4895b2e3442b8c0f0111))) (q (q (ReplayFast.packedGroup 6 0x11be21584eb0816109415880e10b262c5c2f58b0888570a4c215446792260c3c5ab442b89d609a66ab8268884b038469a829309d6152c58b851f0aba28d453c8cab0da9102e01d80e687eb152c246851d0a3641621d8c5951a990dde2cb8b0a85ab2ff41fa840d104d05866a2851907260582169c59908610b462cd88ea855316542fd42838a022ba20a7c56308cd025e1998d2680a704c404f886e807700ec39580090076025c2bd814f09e6081c72787d100a60ab444a8ab50ad615cc269414f829e002404b817f1a6a28344c98bce829f00ec04b87830516143c396409780761cac0a7809684230a9c2f4409780761cac01d80090422025c1548cdd050624dc49f874112790aa650680e10b260aa44a5889b1962251a154c2a701c22a5c07885eb15be2f244dc89b5192226da04bc283012e00ec49f82d10bd60aa2168c93d0abe0a444a3880907f21762154c211050600ec4a78479127a157c04b893f1262002449b85c70552038427b857d03423832141d0f304220a0c07042a9801215ec20287ad09a50a0e2a5857f17921aec67188aa812f15ec04b803a842300ec395821084db0e8c5f642118af6002401d80971376335c46180e1144e28ec0d0821114fa09b4544409785060a9c395825f05a902161f28c48809332044f4403b8076025c0048aa305a2012454d808504c229da024c2d10012025c2bd828909e6081c024910f0bd2097c15484ad09a613fc1c9851885a300ec465844700122a8c27582699a52397458b4267860220c2121c25f006d00ee04b803b01c2432435d86a10d1a1b0414484f3040e04a436c819b09f232243e3835d14b6131c545403b812e00ec12182618006168a121c00911861e34070403b80120b045378243021a0984549803b14f909861218009129a012452f80511059090e0048a6f0886432435d865f0ec60ec453e414f8af60c5a04bc0090486025c508895518ea053c54d843f03530ddc5aa8b16829f025c121814f106a06a432186c104c21eb45334261881a397a0d4c95518ea05668c580e0829f255453b89c30602099c349866502b22a1204bc1a90486025c13084ed21921aec2c8854b044e053a130c2430352432435d868d04c21eb40e1c1c31285098604b8227a1921aec3468bef01c1025e86486bd0b22152c2758097210626e204bd0c90d761a3404b8b891362070e3e380e08353090c00481a9044e432435d868d09da059c0e187550b222c742638b84848700241218aa2849b1c547bd4243801226ec2778d5708722a22113d0c90d761a34113894519860382113c97b08862dea0f7c5130861070e34681c30929025e275809683871f7c40741a989d627646ab414f8dee252a090c40712d5025e3b98d5680a70a2c1694049872a1cb2018c44308020bec16840098982133409081a9049a089c024857b001216642d18d2b0b32168c35b818b084a098c2928f89035e07bc7d6400989e20934113817f04c234d400484a100a61f746c2840b03850026278822704c221dc126817f21c62eec2bd804904c60c1c18181a921a20eb4126822702fe04842ba8599021a154c0e18a0f08463d648018fad1ff6284c24b8031029e0b840b1854913c243dc12187fb1c5a448477080970011070e6c281c284c30934113817f0af634ac5a591b51a6a42520d4c1a9044d09362668261024227142ba8227049a17543cc424d844e0984090857b0092160c35d862d0aa613c4504844b0b322cbc4e282630de2007c00e86cf031609344f18b4d041e0a4439c874504d10986677822784c2089c61b426195860124113826085470c646db422782420124151822709e215d42a9857b138a1be433b83072212041c131842b003a016c05e80d90dd110ae18183070aea0c8c4e28449011210ac1cc83b708dd10ae2ba85990aa6283c24b854888172c5c2ad8c6886e700f460742618a96160c205857b123a10ac84a8263191d089e13084cd0f0e13341308ac3044e355a130c4cd009214b42be86c30cf6098430a89210c1634a458b84e706e62dbc49687bf1809182e296857d0d8619ec30589210d8219143528c11174e410c602461584c2133430a8ac313a21e044798bc11151185613082a30892154c1d98a150a5a15f43608653099a34a430a8b168cef098c3f542618cee14b42be86c10ca613345618d5711d2247455c84471cf2098233bc2a30cee0124266855308920ecc5618d570a5a15f43608653088e14b435880e1117a231427c8e790d3e0a5c46946b18f0a237233bc4cd0a5a15f43608653236a355c30ac76d1225182e5ea8b5b170e2b0448545258aea0a14158898f12450b462a582d10d7615f428d919285a3197c29242a391762b0c89c82a2859b029433b42a396122c5a0d6c3190bf9014e2a18b5d0e41012626680491776012402983e518bd014e2bd82f10093048402982a30091014e02981a98af603da029c4c10092081c02481210546012427881210aa606b430581a90866000c1668052835346d45c94053809204840d481ad03f615ec029842321a218520d6c4f10aa60b4469480030b6a10cc5d6855917a506a60d484490aa613c40d646159ff627cc19b86148c170a943be917d0d62029412541a98092081c02481a902420a8c305852d13a223e45d6405385aa16c425087d900a5182e2bd80490a2e182a151c50d0ead) (ReplayFast.packedGroup 6 0x23c19e8f868cff2584047c08f0a163e32305c36f1f0917ee40b8509982e03ac284408f811e17b60f68f768a13094c70243aba19e2d3c1d542838a120a0a0dec29703791736807884b1d3915de56784d28a53279c8a2452791721dbc52b44d986ba0a520e2c1c512a112fe2ba80e689770cb486883270bc2009406d89ca89630e8c3b6448d8022313a243c487066e0ce479944879e4e0d04794448591c623820cec953033a270223bc03b103106960d2817e85530e8c22b82a887eb1bd42df438589f21394246437182ca00ea1adc2131a950bce15885c285ab153452f42c9921a0d045b5429589ce463211ec57f219208f2120c86514cd08f62ad8ba2845f098c4574117822e132c26680f7098233c411e849f048208bc867912f04be0a5445789b0852b33c4457874b09de328a13ac8ad1aae23ca117c4cb04be090411780e6848308f4266849f022e130467884cb0f66096c2ff88af15962ea44ba8b451aea2e8211ec4f110ed087e3728a42805305b40b58028822f08f417282f3048243dc2e3850b099617a412d80e704e6133410f8275115e045a13ac4f10942130439f84cb099a087c4e9894314c209d40c08a1c84eb097c7bf423d847a0d92120c31f047b0e142e3421f8982133467841c39a2a29320c3c56d04ea1c0a042c7eb0aee0212067c0470082149a05cc44d09b235941d4875c810b021446c80b905ee264c27583f48173021414684f3017211342aa8abf079d02162458a0d0172033c0708593010a10e438a408587ea021484a40cf8916283405c857b098e033c17b84950c861b0416a8582819f35941f28be881731fac10f844d091604342bd80b9019e169c14682870516046c506817104c6061c26381c31d9e3bac11e845b0bda399c1298b2121e23d3c0f58f48847b15ec0618be8838715ec13190e30916345453481c318de05043e481f11e01070e68a8a690fd6122c0b884c70af6098c50681c30bd6274465e823d0a8e0f241f2824113c614a48788b4c84831fac12084b51a7a2dcc2dc86fe847b155430584b10e0211c20e1ca690fd615541488b2104060f941dc85830b9a1aec0fd868d03861524258860a8387122c0b887eb047a2d340e14187819e169c2aa87eb077e19fc1e2857b0516098c245828d02e2283409180b90176131c67c830d12da121417181870a1612d4286901f0529061e2bd8263091605c425f8241040629a46c78f5506e206a2067c0cf077e15542bd848b030e098c00180bb078a0bdc22684c712ae0c34171901f173a0fd423b8d6e830f02e42aa87fa819f1fac226848b0af6033c1e4853f030e00ec2d18170830f11341e483a70a7e02ec2aa82630c3a061c3e18a12819f1fac16484c7019d0b260108808819f02ec24583b90aaa1fac3f3857b1016098c001848702ea02e42fd83e5089a213c014848512ae033c03d82c9141a0d6c25d85df13c514a65c0909486b70bd4457835b0b061aec35080e1146614a44d840cf81761fac3f3857b09160ee44058263000602e42aa8485090e213c2fd83e5089a255c406823d019e17ac45789d1173a160c84a86bb0d1a35bc070894306261c848c5480d8aaa11342bd82630006255c05d84bf210e342c189911518ed202e05d803b1d8205c42928175109e2fdc0c388c68fcf15ec40545fb8b361f9c2fd480b87721554001880b098e342a405c86b0a0e1cb2404c3b9089a1f0c05d8555109e000c58847fb80763b04001856a8feb05fc87147eb8486039a378c6f114161ef450347df97e62b940c089948d7f1afc0b8855309e2282487147dd8ab22c5a35fc17f15e109d609b86be815709d4055473da1de43e41ed880b19050c768dc9074838b1cf42fe8197032a0c72076c0ed03890bbe1778af88fb30fb41f989788e7b17f41eb873c8fa7036c8f3800f004a1a920dec20103791f3e4e687f48f7f254446f42b780f60adc38147b19456161c301478d9b6e3d9c0dd8fd68f0f218c448831910f51ac678285c0842f085c850461d8a721ac2151c9751342262c30e880d05451e162f083291e0a2c1237dc38d0df5043e0878ec7021e35ec6ee448389ea120c0b584a08f03150c66c87b48ee70b7c61947398aea16642a984970e711b8622a86e08edb11445f645f9911e22042fc88928e8b15c43e746e18ac616ec3708e788e8329340a0882c8e730c1c1db83031075182e2bb860a8e63417408e472182ce26c238ac94902ce26da37ed0d510b1093e2b88551049e092a37cc86d177a04f447f43638fa60d8a37bd0c1125507860f081e502a61cc2378ca0b103604f445846e98b620b6a358c5430a8e2e6a1b0c54d08860d82327c2fd0c9e3522352c30d079919de1cf83e917f519161c687b0820325bc080462d90a63daa30ad1e51069182e8db809d10b117ee10984848bb306944cf4503810e140a2eac0ff210115ae2928a62812f025c6974525804e3a8a121c57b0a4a081c12184248a4b122c28fc1710075147627688988a3715ec269450f84be08ba27fc0250209123667e8b630d1511be346815882ef010c0bb80bc884b13ac212446799ba2c5a212c40b02ca0a4c0d4440b884a002466b8009084a102c5618d5714fa157458b85971546442451d437386e6149a136c45704d910ae27280e0884b1094205842b056211bc21c84eb061e1f6c48984670afe13dc23d836b2389)) (q (ReplayFast.packedGroup 6 0x137c0d082f3103d03d60708b570afe1aec409859306d62c72063c47b09ca0dac26d40c58b7a249c26e8291103e066c1ad40a980122a0a04cc909063223c2030c0610632218409d8b4480c321e409d8b5880b306547e4405784a6036405483cc80ab0d248684039928e059c4da40339cce0394775402f913e08748f9402d9dee03ec02b8f8b018a3e1c03084631b2e01647c08c7b021a0514308802d018a3e1c0308d9700b23e0402b8c7b00824454146802f00723e1466382e300660c342268d52805b03144b09123005a381407d8afe805f03147c380391f0a05a404c8f83065a03140308d971f163e1c231802d1c0a015c1a38f8900aa00ba04cc32d018a01846cb8f8b1f0e00e47c280fb00ae0b8402c8f8106aa3e241e9831b0c8e184c02a8ab280b300e47c280c503e100be0178d2d224a163a02ac10d18f500e677b80391f0e01547c080fb1f16118c04c8145021a0cf402c409980aa3e0407d861122462caa01ccef7018e36fc01c405581ea365c03080c70132015207ac0c706aa010402b85cb18d60b94663830b0e8e28fa063cf8b1f1200b4702802f01f603141a68f86818b145c2858146813f0e6c224830880c33e1c07d8061102e179c3108f8b18b63bda04cc3470b9d01867c3896100c20da47c240559dee00e61be802d1c0a015c01c85e30c26015408681151b2e17442e5405586fa015c02a83570735015607d845b028900e60168e05005e03ec02a835f0ddd00ce1b4830b0082365a016c039005a3e0401983451f0d00ce04c8f8306fe027c83d80991f0600b4019803901ea0bb40638bc2813f0e5407a409980ae00e460f8d9700663e240168f81066203ec40b85dd21f2048a016c02d1f0600cc7c48339006605247c380391576365c0168f83008a3e2407d88170bba178c877861b03760eb4062809d013e39c476983d7013106ee0198f8901ea116c07d8353081d05260168f83037607640198f89066a011401c80f508b603ec0a48d97102e0c442f1861b093e102c1a9841083b300e45e141bb875a3e0c0198f89066a05241c78d96805b00b44f58f86805b05246cb802d00663e2407a845b01f6310a019c033037607642f78f8083b305246cb860b006606ec2e7414980ae00e460f4033837600e401989e51f0100ce07a8ef71f1606ec7c1845b01f60ccc01980550bba178c39e86131ce2052404e914701b22c844e28f7f053a218a0ddc0f50072104c0604039998e331407a80391b2e015c01e84ce807303d439681d91da6046c77b80391f0203d42258cc703fe3e241e28351037507fe08680fb13d63e0c19c88170bc6184c3858f8a83b33bdc01c8f81008a03d422d80fb1a1a18448918817065a1cb46128f8906723e0c83784c10f2d06ee8ba8308828f17b47c6403981ea00e4086845b01f60dd47c38ef71646145c0dd8f7682472c547c540f586ce043407a833b065a03ec0918d970a2e3ddc0dd8c5c82470d9c07a803d18da21fc6628cc703b103d67c580f5024639c404e845f01463e02091c1231f120f541c08f8680b3316c07d86570cb2448c309881700b2051c0a48d9703fe3cec8868f7688bf048c7c48f871f163bdc353810d06890e0622f80fb10e5048e7c3812306cd0d1602b8375183e365a091c3811f0203d402b8cc706ea365c0918119024a0d1420f438186aa0cea1b3c0f501810d1625b86d686770cec07a88671f110cee07a841c811f134c28b808e81eb03ec07a8f8706763e241b3834110b603d47c3833b068a3e221b3c33b1f1203d47c384651f020d9c7c1835307010d9e1b390871f090e0619d84651f020cb47c480f51f0e0eb407d83811655119619d8f8901ea3e1c07d83491f063bdc232835310e50e3e1a980fb102e0e062f1861b068a103a1a6c45f18850d1622f8f8a867703d47c383c51f02015c1ba8d97183e3bdc08680fb1656178c309814508c63e2a07ac05701ea3e0419d899107360e047c583450dde325c8d58422868b3e2c7c18f8906620f4c52c433b868a0d5c1d68f89065a3e141a68f8306763e2a1a2c05706fa0e6c1a283571f110d1602b837d073603d41f290dd210e0f247c1834506a70f4c7c5434590fe365c7c1832d1f0203ec40b85dd21f2366a07ac35301e90cee17080fb0cde3bda07ac057068a3e0c1e28f89078e011407d8cc5198e174c5a38f8b1f0a0f4c4ab8c271b2e0ce407a881681f703ec77b41bb836206d40dd8f6f0d7e3cea175cec10ad509be04e808283f3350c0b841f186ce3e1a07dc0ef1f1203ac7028c170a1202740418f81026e07c407d8d9683e304dc7bf8887026e3dfc0f58f8f1eed03ee7bf836f1f0a07c47b781f90eea3e32047c49f1699015e02b808f1f0e3e2c2318ef681170d5462840579f16015c6cb8ef70676023c7c3807b18b6195c89185fa80af03ec7c1826f1f0a023c7c383671f02022c7bb805703ce3dba02bc0410116023c7c382eb00ae072c3734057969a015c79d42eb8bce188419d808f071e3e1a137c07d223103ee1378f8505d619fc6cb808b01f63dda33fc33b1dee19fc70280eb022a2c6c40b40fb83da03ec7c6467f811e3e1c19d8c3d067601ec33f881684df023c7c3826f1eee022c1b48d968cff094c60b426f83da3e340478f8704de05a219dc08f1f0e01f4196867f1f120cec19a8f81102a3e0a33fc67f00fa1b9463e8f808dcb) (q (ReplayFast.packedGroup 6 0x23f200ec061006e007426080350ab62e14010859307e1026688480e700e31d6c153850d0b8d00d601b8593006a0074273867c806b132c04c8bd8804300dc010801d0982133401a809906f202a445c84010166233c17d855f197e01c2059c4cd098200dc004803501320074010849f06f202a445c80e70f661cfc44d88bf11660d7417d81811f2502a604c84cb006e002424f8021099a15d42e0850b11721cac18a822e8133166401b84c1099613342258577097e2d9a01ac037003a13042658bd9006a23ec47b8099120100d62658bd9006e007426084cd006a199436190c912522fac85f4035806a0bec47988e711da02661ae8c8a806b01c401a8beb122d01c64768b83122100d627380350062239a01ac35d006a334414a4037899613045538021043a00da030c4cb003a286201bc4cb099a299201ac4e723fa17cc1c591ba8043008401a8517016500d601a84cd098213c42f08518806b13340034021803a132c266802108ea11c42ff850b0a2e112c01a8009093e1b1c01b902f03da3f4a01bc2f1203a0dbc6db4035806a00dc5c68051103100de79280ef205500d64368861068e204417d8fd3032e406424f8f62804313342658421003b130426584cd09e2154c224847308e217841c5850b0a2e0f9400e800319e600d4038825f006e00846e08061073a14e40648c5504c62d9c2bb8965049a091c04c8aa711e224ac48a892f1df2242204cc52d0afa09d435c866707c61fe402888a280430bdc24f8009004217f44ca89a513161ce4122820c80c301846e040719ffe07b47e04037806a13042248473099a178400e85170bfe132c12f82e1001217f4131899508ee262c3958245205900d6260844908e613342f0801d000611c41f2850b0bfe132c2a9803717b200d41dc83c50c1201c404c82e10472002455382f306160d447968a6501ca222204ccdab1fee0dbc7f5403589961304224803709e211cc266800319e611c428b80350132002424f873f0152370204cc4490c6e000c1f28553154e4354179802108760d4424b8307076e448411d824900e100d626584c1089213c40018cf308e2154c86a843b092e0edc0ad401d898213c401a801d000633cc04c90d50875026622484710132130400e80030aa60ee407c40998982112400e80371a52132c5ec847107ca02642968310815314e42a383a90df9026626584c10892007401b8bd909e211cc0018cf3006a11c41f284cd154e0bcc04c83510152448421d8c550d8e07f2054c4f10aa60ee4038847f0fa901c62bc8764806f2d9c2ba818e803b00d4224847108e6145c28585ff0982132c26684f1003a097c0388037154e07c405483b902061ca42e381a7005a18bc0c08af68207130426584990aa62f642bc85e50f7102a626084cb0ad2112423884cd04be0f946e0853923ce2d9c8908350806f02a426684cb09821124239851708e2007412f807107ca142c278855301ce00dc3a9910f05b2058403a8b4f0d9221bc01680bd03fa44844628807094a0cea054c4cd0996130422484730a2e11c400e825f00e212641f284f1001e036c0b68043007e040c890853916ce0c6c3c3849306a2152c86483450d7a167c12e407180122d340f8401d89821334265801d00122a9c53283190151007600e800f006a112423883e508e6130426685e1099613c42a9849902da010c01f8103000614e430e8b6706360444131401d806a112423983990726132c27885530596099400f801d00fe000c0388cf302de370430e806180c2047a0b7c16f062602f2132c2cb093200d4224847107ca11cc28b85ff098213342f084cb0aa60994001802d0c3a0bd45078be30aae15d45ec833503e229940ca88da866b34a4188c0e10526139c7454265806a112423883e5098211cc26685e1099613c42a982e11b82099429c83a902d62d9c13186b517b204463a98109062214b42be86bb0d420cd408888c50632241c48184d912150c46553809902222992170c4cb09e2154c131872b17b217245a7800312c90b2e01a844908e6145c26084cb099a13c40048021112e12840f88af504ca14f42a28537169a0274679825500c30b2c1314035889211c41f284730a2e0e2c26084cd09960bdc24f8307078a00240108aa703e2321c61382e1011e12e412f873917b20c441798061006a0004075835190c221342fc887885c3112423984c1099a132c24f8009154e321c2d381f10a2e008423883b7092e142c2a9815b05c2063c2658739061508ee2a48a0f0ec9056e12f815b04750d3611880da869324ac1ae8914868f24e44494345a36a185219dcbb50be10cd63a589e719450c6e26684f10aa6282407b8c73024d0c466ae8310835b13a46ab408184262172010c01f03160084040907b00121fb43eb8749035a1eea13ac74b04e90c464958909041a2452185c0e109f22aba0dec1a103790bce2b0856717bd0b9624084a085c72da47ad42e19f92065c7ae426b8e5609aa059c4cb099a11d40598472853b111c2778604848b115c4d4421d86322a0a0ffc085081507c6553898b063225d20ecc17d127906ee65e8aa282d329a44164149848a068a0a3c6c90b8905162a78a1e827704b42918c6c82472d5c0704115827e18ec3e040fb830200b207acc2b01cd031e2bf86bb0d42038423d84e516ae039c2ba859310262c7406384f701ea) (ReplayFast.packedGroup 6 0x360453f40f5899613442c680af0a7242e407a83cc816316340578539217202c41e684d1099603d65e88b75018d02c605880f51b0242e40c7802d03022512058c0b101ea41c454281a7049225541cf84d10996299c55182a10cba04ba0d3c0b120e20eb4300862a816303d42c681a7016220dc07d40b18c02226c05880c6834f0eb45a581a709a2132c52c8a7d05fe29f42c884eb1755069e12483e708aa402a07ac3570b1a02bc2ab8d81217213442658a21145224f450e8a27063203d450f8353073e0fa417f8445075e069c33140f5899613442c6853921721ab41e680f517a22dd21abd071217228ba1a9cd81217228844598a290c02092426884cb143a193c5134129a1721314103812912a10d462a6894c83ff00740b841a9a14e0d4c07084e50b2610141a88b17035215742ad816503fe29fa1aac44317650d4e00e8b7686a310e453c83f9018d0d365a58606837b13a40de434789ca1f721a2c9450162226a101c203018d0cee02282df017a387c24b80a0866b0bec322429588720a5218dc4ef18310c560438aee862315743a742f588123022179c0a7069905ee21b817a85c32b7c2b440ab826a02aa165c5930f49017e02f8732858b165456a429d851a12b214ac4e723f90a0e3a1810484eb27d45764265893e31ec0ef425d8062092454c894b00da2894121825f1526130454a822583020872036c249006201b42668225152a00c412e84f70eae2bac54d425d849220ac54c822514ba103454a855b0afa1aec3508225152a2a1c070801b88fa006a112c4c1049200c4036c06d152504a639f8191025108361e083088063038412e8a5d04ca2a64273820d006229b2106c227152a08341328a9901c2089c54a80850449099611384c51529097611384c71529089e1248a9901ce2b0c0ad84a30492089c54c89c70d761a8454d8a4b01c211f427c84dd124e1a7c0cd8a3904af0a441ad4227844e09262688a5d1296091602880c6844f2a642a5855b044e2d2c2bf86bb01c208ee2c984e70c2d08be2738ecc84530ad442b422782b630d44608a990a96469435d8ce301c108362608a9282b7083454a815b098a2a62106c15b1532132c0708a9318de0834845822f147108364dc81a1091611f40ad8a99129631bc3aa876b0c4a1a2c52584f709f2188c3148a9b041a1d5c51242018eaa33ec34b415b93720384274859302b6080454a855b08cd056e4dc84ef04022a5411382290866056c2cc8201152a156c4dc80e102fe11f42bf8a390d761b140d086a10c7e137427b8acf1496039c3ed8291058a252a114c201152a156c667415b953616441008a950ab626e4114815b152613b4233415b899a056a114c9b90af613bc1008a9517b2089e1148a928403130454987eb09822a4c4dc894b18de089c1f085eb14960ac41008a39084e0382113c4c1129626e45498227153508be0bf8cdc82b726e454d85590b2215ec2a580f71182265c14e406d95321dec070815b05561d5c1f084f7152a01b41808a6d045e102c0b288d706ba2a1a117c28305a5056e070847b09d62a640ad8a9a845331bc8df406d89d601b454c422599ba1cec205421d831e00b2106cc3121ea095a0d3c2ff092105be5be84250ec501865478061150503ce20b80c7082603cc0b781a71802288c54c8a83086a050430b8a530cd2474c3958a2c834f03cc0b784170826300451183e5153240cc541416f882e2a3a079c417151e105c20980c701e605bc1f28a99150611443de86830cea01820b7c85102c31cac18b40f3882e2a3c20b8413018e03cc4288a991b6a0f942ca90e90de503ce20b84131b6a031c1f280f3152e3f2c07886170d060584547820d07461b52079c417082636d406383e51446185c36586690d0619cc31a81a7098e2a9c079816197ba300c5fa845102dd03ce20b80c70826058427b8757151e08340798a98841b105c54140f3a3a617dc46880f3156d069e37889fc82df1bdc601416188fa137426d81a11649044623d842e82072d2470f40b98516359405c8b3902fd031e063882d015203140888832818f0074415843f099620cc266882320a21af42a580e10b26139c30240a98206031c415801d105a03140548832818f20d441180c7105a0584265883282c3208c11480c5105a00744158cbb0d8619ec438896a8207134441980c5099a20b207ac82b018f10fc2458591020620b406284c5106502a626884c5105e20b40548835104e158c4118d490d1618a473c80e0818b15ec062882f02c2031c07a883482c315ec3f580c5105e038423d84e507c220d40adc3711bfd02a6054815b104613440ad88231066444c18087ad1049056e6a486430d82056c088c11101c1056e8d288328223134441182fd0e6a20a2081cd4d105d03d627e80f4818f20cc062882f01c211ec86486bb0d1a131c3928822818b038423d84e510661fac0888821234a1aec35c86a120aa031c41a810309f20312063c0e108f613942ad906102ca048c063840b060230d441241119066156c070847b09ca1fac83091a502ca1aec3508111106a1d5c27b84dd03361df440f8b370252204a088c833234a1aec35080e108f613942ad906102ca040c27c871f09b9040e4198559102613b42c887f3162d02ce59b80e0815313144174061844a038201bc6c905ad00d62658bd8803b007407040218b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2461af82ab098202f4280801d09e2066415384cb05c20c7c2cc82bf0aa61334169810716662b1c04881c4847b0e9c29a41c599ba10ec8ce823d038902461af84f1017a0664153826b055a0b4c359809086bf171415fc4f105a600740cc80bd054e13042ab856d099a3c1466e823d14ca007453d8b42854f332429d8ee4817b13c40cc80bd054e2ee211ec1a906bd02f600e84f10f1227ec26582bf0b8214e41698b4f017a08f215fc7890eae132c278801d0f9a0eb415683a3057d0eb600e84f10f9a132c2e183a38a7208f653d83cc8373152c694860482470e8c24581b9047a299c2ac8123081602141c0423d891606e411e86b920aa299c0708a610b76296422b8a5a8747059423786bb03dd075e0eb86b4873b030c71f438f81f62a9a1c1c4a3031e03ea1c0c2fd101d0dfe229845715b509162db8349048a25221bec58b115d0de6764839a86eb142c8d54371a21e162c000436f883a0da6000822a86cf162c0164357882a00021a4ca9106920d5c0dc836389a22a3a1abc4cd14b50d2652d8349099a0d5a1afcd3517590d6e00e8a8883f300742cc8555089207e21abc72b04862a221a4c34914b60d5c2668a8886af28dc2cb84eb09160c3c2bf8b170d7627e4149868d186a02141c14349a212039a1a2c07d13d906de2d0883f036e3d2219ad1ef0181032e4af89a3130e266c065862708aa14ac33642f5954e1f7c13a845101f50b5e0c08a2c81f72b8407d898a829b0a9c2e3814d0eb50b3e1d08ce8858b00746b142c389d60b12058c4e70602339c8d1406f84c6030403780b084831e3c117423f919201944e041f5971e2e942588b98816f03042aa80b683df06a42c141e5803a09720edcfe11e260b0c7e141cd84ba10fc85384ed19b5071e17a920b1a9107160fe834911e2247c1c69000834f0b240c98484834b2b8c27f827c831345a40f2415784b631da09ec5af181d04a62d781750d51042e1208a648207448406340bb80da031c5cf813d116d02e64b488a7027e2672058cb7d1bd101be4288804809308cc80f40378bb205fa017c4790a39005e0b487631af2059c1a2400b987e31042da4001898a132c00581030016069c85c8001002e00bc3a18d3906a500be85c81db034e000400b84d1031e002c4338037025200bc11f80c6802f037426885d28003002c01b80b1217215442688003002e34648a382f301b6042c3f287b10046003c0fa80750a4e06340004017834e002c2688867006e42e406380170e7e1d0c19a8d390805005e06381db034e002c4338037217204a405c8e6d019612aa005c4c50016005c0378d051aca02ec145889d0f5242e40c78ed5034e0694005801700de34146b280bb051622743d490b9031e3b5429f8431074e14e40ed844d178a00dc87181c7039a071416b8af9009101be00b806f093604c6001843080df42e4098806f0992063a037d0b902621b6c0374131898a002c00b90b903b60a2c2268bc5006e015400181ef038900be637816907e6277a005c017089a002c017849f079100be00580170a7e1274218400b802e05c40058d050a7e168a005c0b11d8214940b88017051611342a8804702ea055c2c380030016075c0984017899642e400b80c709a21a743e980ec802f031c00b802f21720b3c1e691e703110b3e85c9147005e06260d381db2172097467083f31d6e032c459813d1e69005e01781a7006e076c85c8189018e097467083f3002d06260c781890986132436d424988c218b20a3cc6f02d204f4236402f806e076c05890b90aa215b438191ab1dca051c1678841038a16644e484b3005d08fe11f8e6c834f317c30080b1034e449c23884750b66145c16b41f5818e014453041a781820d4a05cc051193a26c2037c4c5031900de0ed80c7006e0fdc2688942806f07d40378289034e02e401b835280df42e405c806f034e07d4124835381da031a124d1e701b6228438383cc83eb42e40ed80c7228e02e42468357019642e40fa81891cf507d605881e903ea3a341678e9e834f02e444d406f818e02e41a280c103b642e40d3893d1136032c6e480db00de037201bd0b901b600dc450406f9142003c03741a7818e076c1f689448173031c0ed80b907ee250c0d387cb0fb1069e0ed80c701720fcc12481db089a031c05c83f72276250a05cc4cb06b602e4081c4d1061102e61a990b90216319c2d18551089a02e405890b90b0e13440d3810286b70d4c85c810b18ce0a2c2a88ea506b6113468285390a8e0d8c4ab8c9486b713443ac410b81b61f940854357a17224f2085c00f02150d4e85c81db018e032c49e423f819603240ec913483b7251c26881da806f036c01b800f199905f654081e4800300040b8817d1c020dd46fe417d88da05f40c0823e866b081c0b841db83b6031a150c32721a230ca0edc05114b100e601c8a7c8093079402481da84031b345898bf6834f0a2c2a88ceb12ae35640bf40f592ae28aa058c0f5099602c453e8947217228848388a85034e26d410080e0834f0a2410384f301c213e43c840b189a203d40588d8121720a8449e8943034e031a150c4d101ea360485c80c7031e03ec25541a781960c641fb84bb1d5a451c720412f8e8634e207acd8101ea360473540f589a22982058c0b11b0203d43758d810162134453080f514e241c4554812f0c020cd4124412f8162) (ReplayFast.packedGroup 6 0x294c541813f071a0c641f784e7192613ea03bcaa70e7e01da03fc25b01ce077a014c02901ed01de12d81db005900a6260804902d600d40c584cb016a0074014807b00fa082488c807704b6039c15e802d011e048203bc02900f601dc142859b006a02d4024849902da154c109807f01ea072c324827f183602940568025046e040a07ac07f005201f426084cd0092166c03b855302d60ca488c801d0412127c01a82850316132c21181011a56113c07a8c97176d040602484990b3605b42a9816b093e132c266801d0f0208f411b80c30c7101fe260804902d600d40c580b509960b3474240298982012424f816b006a062c26684cb016a0074369810b00fe021c2e9911902ae0abc08080810e5e00a2085c049006a13040b582850316132c05a816d003a042c12d80e7057a00b40d28117011e0704090cf09032a06ba085c049006a042c14284cd098202d43d3808904e604840e0851718360e2401283268243012400e816b016a1334260818b09960484131839c8243007426684cb0845042e2608049093e00d4142859b0996133400e85530a06427c227810b0846015c10140f7806a132c07b80b503ca23245298a41155e04fc1fa8a8281ef02d401a81e50982133407b89c70d8a18fc361867b0d72415409b8a4314aa2d440904137826e299c5bc88b8826f101c56088cb0b7e22f207bca31116a1d8451940b9826e2502047c1f1017101be3ed82290a31012626684cb09820074004808f00920a3425e80f70d6e0664695841b0b3215d435890570316254428687db14ca154c515901f092e423c11681d28093023c02490f709960024557801d016a132c00484c1154e089c2658009099a04f40378a64827b00242658a8280df132c2608009154e0fbc22a86e112d61a143358bcd17e9012605a84cb0012133400e8db505220124037813d125e247c484838d07de053a09ec01d016a132c26680091b6a0a44024806f02961304553813d027e089a0a5cb6516e21a6c5ac838d029d04f600e80b5099613340048291009201bc2608aa7058e089c541863d0cf60fbc235406f968a2e644788ba914b204fc1744049899600242668a650402125c04782b10aea166426684c109ea01bc0a583270aa604f402483c513c2415c116901e809313042658009154e312c54183190b66080426684f500de052c193808f0092058c02e815e82c70c1c39c8cb682bf016c12340498982132c0048201092e023c2ba84cd09ea01bc0a58327003a007c10a873920ae07d40af804902c5057e7d781a6827b0c1c2cc84f50aa62ccc09e8b3f0776057a100c08f0562133427a806f003a132c24189fb0a86108c1e483cd0b660dca037c01d0996002405a806e811f132c05a825b011d07c6553827503022af409f88d0811f13040c782010012133426584c1003a00b413a808f03e20a3425e819883e3133400e800909961304100802d04ea023c05a80b921a207c4788408f805a2a9c0c0808f15960e343f442018982120c0c684cb016a096c00481df805a2a9c0edc2d712a506be4b4881903b5042e2658263016b007427a85530512081c15184cb0982133401a81df0a3206bc05a844f04ca108c3b9820109ee108c5a18c97021506be26082a309ea081c0ef8da283132ac40d780110b9606220efc26b0e460a8c01a8207051213d40ef8483054e01f40d78ab0854f133413582070512007427a839b0bd202340f041df854600d424f8abb03bd0a8e395826b89960c5a0adc0e1137a13a42bd815b01c2164c0d4909482b700740ad8b4b088223140488bd8841730d404841c584b60e3a09bc77f1435017e26581c5003a15d404884cd1a5613044e2805f04161cac03e813680bf007c839818b0e561b3c02f420b8aea2ad20e2c01d0122107a09bc4c10122007426684cb0d62106c69581c50112171415a813701ce096c74c8aa70f420e0a0e2c091099601ec0e28b4f018e34e406c82632241071604884cd003a132c26086b70012062c0cc8d2b0836098c5ed41999696250c4bf898b1c1607c41a1414b86060b92048c4cd0296132c07d807509e2007426087850332415c28c84f70122108c5a14091932602420ccc07509e213043c284cb029603ec00e830713e20024553819904161ad40e285191826063c27b809100921712105c4c109e21e144f88009003a299455389c100622a0c18c83ef0f1907d64c5899d03e2382c1f79030838b00245328a83063217f44a9419989960074211414b81f61dda048ca592272279c5c88091154d03ee03a8be509e215cc26687850aea15b412d80e70a7200740a585730ada2a9c2ba84f7031e024407d802d06320bd47fe414b89e213343c2825b01ce2a9c00e814b093e1cfc5a78d0b01f600b48ce82f502ae174c06f85cd094a3ff20a5caa702963fdc80284a50439052e5538b03171a206418c8f5303260872048ca59174a11f40fa407581220c1418384f105a616642a984c10996125c4f8800900ea14e42a38ee521c60f64598872b031d02f61ee824702f20ce44a140758996031c03a80bd0b661cac12f8b7f224102f6048801d09960c140a5807581220c1426084cb13e2002486884f105a60c1c03a801d0b32154c1e2848d0676062c2ba80c30546097c5ed4091817a142c05e850109e20664153826b06be0ab410582ab09960244083c25f1f71)) (q (ReplayFast.packedGroup 6 0x33fc0f68d3e80b700842a8855510a900e62a8855503060e5417840218016008441c803919fe3444632912703d6347a01cc5ab0aa21554239841e804320e401c816500b6314c2a98a7d0aaa00842ac913f0c662eba010c4eb0aaa00845d9835504cd016e00585a90a32154c01c8525011e04e402d8d0103d2335202dc3db00b5023e1c389f680b7002c67b81e9199500e641c800b0b52146427b85530b5a15442aa803900b6023c25a8faf16da0774049819d004206ec2f883db032e33da049ccb907b632d202dc0c90aa215540498099013625fc02d8aa68137002c2d4851909ee032404980990aaa0084296857d0d82194c04d897d130211e42f883db094d026e2aa80210192024c29683eb0133154c4a64093801616a428c84f70aa613f426384b5005e25342a88555012625fc4d286771696111439688a6812714bc29985550fd60954148869113020c444d34039801616a428c85530aa2155401c84fd098e12d4017808f130a262c4bb8989131a0bfc3ca40398aa220e42a98555007226144c58977004214b43194039801616a42d6808f1f5e077401c8ca903ce329201cc5530071023e0478197032a3282047c00b1952064c660408180160cfc67a400b8102026c0058099018e32140478092813302042a885530132026c2a8800b0076098a005c553001632b46988168813716ac2d6855503a203f2005c00b013502060638555018215446b9841f0306326c0758c44801732342d585ad0aaa16a404080eb0266002c04e8334813732342d585ad0b52020407582530015023e642855104be16ac2d6855501d6023c61d813301aa0cd204ccd310339024e04780eb04a630ea047c5530aaa03ac0728c2f025e3132040cc7118ad01fe1208a8c80db153c229808e805f01b42628a6100da132c070807f09ce020427c802f0ac22cec16a83a511a901fe070807f12861a6404980810d2e287203fc06d0996297c2a68b3b227201fa049c0810ac200bc59d806d0996297c16a84790132038427287ab012623540cd825681332bac0404093843e2352047c3a10b3900be03684cb167644e452f8943005e26c2044c58b1ea1020603684cb0e2101d61718f5c80db2994036801d1ade299403a854b227214a40f7407580ea012452f407594ca07bc35d848b0a9644e45ce8d6f0c2d01b60918a5e80bb0d9c7cc402181c2008402e81ef0d762d2c0c2405d80da0174024805e80db07bc35d806900422d2c2a5807500d20084025808104ba0ff40364081801200840258a6d148a06a408a407584762492036c00900ba01b44618115149901a602e8075009201a203ac9c500e901fe215861680eb01a41468651009601d414e807d156901d6034828d0ca2442402590fb00ea0c8c42b407589e60a3442f8ab480d3152c0108b4b03de1aec0bf805f11de27540e688cc8043008402e81ef0d7601d44e2804b064600742258599051a0a7418986511a620224564806912e501d62a580750f8a0a043cf90cc80eb271402587990043102c0ff805d03de1aec2a580210e4e0a043cf8074804313cc02e804b064607bc35d89c50a96215c0448d45073213f420590d50042020445d8d3500e9008627e81ef0d76152c1588d3508ea0f9401080759586185a025c08f0ada15d402e8573154e01fc029801f0c6201d471b85570a7628b45418aa1151e038421b867714ca0e5463f872d0096024c1448bf7040e13dc3c8895281270d7421b89c1047e0b2c0588a4101e21a22025c0e106ba2a845418437145a014c279804a811f15b42ba805d0ae6023a025c9c105962904063804b07da198c069864d06362322047caa704b6076c10e407f803a007a03ac56d00ea29d200fc01f00eb15d402ec00901cd014e23c847d1815007e00f8b4b0ada29d42b68a8304ba15cc55380531542016e23c809280a7133437d8a64803f15b40c140198b4206dc0d98da08013007c05a801f003a007c0048053003213043958d3519ba46d4569401980ea007a004c72b003e002424c801f0012006424e82d28033007c0048053169e00642a98599063a0eac38e40539dca006600f801d0132155c0d4857d0d76007c07d8b4b0aea15cc69a801915a5007e00f82ad0bd2147a00fc51f00b61cac047807f01ea171418a801f011201a402985af00ba1f4203fc72b014a06a42ab82430afa1ae4333825d144e2a2453e91d3018d017618a90fb1092220a02dc08f003e01fc03e889517ed014e14580530135007e145805d003e003402d8129025901fe102808f0af601fa052c08f0e5a023c395851f014a1e0c0a6834501ee171418a845881ef023c3c1851f014a05343cd806b0896166429781d70075029622582ad1ae200aa047c0f70ea203d42db808f065a0d2439582430f2606a42be825d0d7619d446180a5147503de3a885b7011e0cb41a481a90e56090c3c9840b03f2090c2bd816f0afa1aec32f873714dd03d6108851e814b12a453e408f8ea2146a03fc28b18c1006656f854b01c2056c274847d135626b44da8019136501de5eb8eae8093132c014807722120124260873f016a01fa03bc01d00ee00a40d480e11a6a023c1058b4b1ad5023e66e8d6a80ef00a426584cd003a288c03b820b14ca03846958a75151e139c16740778052007405a84c10996012403b8575099a1ac46da8a23154e09744648a6501c2) (ReplayFast.packedGroup 6 0x24070802109ee0d7400e815709aa1a8c32081f90e990086003801d0f5a1da200fc03b09e60a140e0801f01c2012401082b3056230d403581dd03c62cfc566800f04b6035c081406b812610cc2cd8c3502ae13942a6816500d6151c29d821b03120bdc17e802f01e603f41e6406b850a079a010c01f02c2018200fc0e10092164c0ac803b050a13cc0e0801f03ba07ec0b081e0803f07040b082910076059401082b30562007c070804902b2164c10882850b3600ec10b80df024205d412d80430205008603580ab004101ae01d829102c20594070804903a2056410881c104fe07bc0358844842f086c2ea421182ae38dc389815a83df012410c817480430384024815708f605640b0816503820a1484080f103de085c00481ef004206ca0f0ce37169607820f3c2832101056e0ad8a6c83c30a4483681a883830024024815702c203840cd81c10f45056e52286af02b5062623d84e50b2610ba0b9c25b03b600b20b0c4f3050a00242ca80d103ea00740ab859b172e0384108847b03f21eba083c4f30be900ee01d80b5818e0146017805102bd026613080990e461cac00480b502e6055a04cc2890e0a00ec1448207016a13cc083851909a612cc0b0800301310586017825f203e0f044574107840e00ec28781610312041c0694189a236436c1cd403b807603820b9c54d02de058c0d382c3035900ee887803b17ee0e441cb825f1c9e211c2f4403b898e0a2410380b509e613dc2f48173018e162468d825f046a0784152818904c2000c04c81250e12079c0ab862500762a7a113c47b033608ba030c0e100923ed40ab84e504c203842c981b90c3219c40f78060843f06b40b7825d034e158c21f84550bb5085e00480e100c205bc33c86710ac60d7432d86e3215e343c26f415782ae2a82029c15700a5076e0ab81da838b055c0e2421182ae0b12030c15700c103ce0ab80f28417055c185420982ae2a9a0cec157033908160ab8be68403055c36841ff82ae1be20fcc15718fd07d60ab897083e3055c31841ef82ae13820f6c157144507ae0ab87f683cb055c59a41df82ae192a0ebc15716f9074e0ab8bc683a3055c8cb41cd82ae3f2a0e5c1570dbd07060ab8c128373055c6da41b782ae1e2a0d9c157176106be0ab8b18835b055c54141ab82ae22c20d4c15714a5069e0ab8a40834b055c51641a382ae29d20cfc15715ad06660ab8a0a832f055c50b419582ae2f7a0c2c157180d05be0ab8aae82db055c4fe416b82ae27020b1c1571191057e0ab895282bb055c4bf415b82ae23fa0acc1571ac5025e2cd8213012d055e561800903de1af42a5870c822b14fc08a405d865a15b418c83ef0d6201720a6c2fb005d052e798903a82931064000403b82ca00ec63f8aa082870fa4017413f874210f41b6413d9fe63fb42148eda800f354420c8415027235448d58375083200bc2c58007115d04e62658308826f28ac1ac802e826716bc62c400b80161222097c00b185104b6005833a8253002c0a441238016427a090c00b0639045e00582ee822b002c30e410b8016085a080c00b034503f600582ea81f7002c30140f9801612ba05fc00b017d03de005877081eb002c52840e780162cf2072c00b01f103560058bca81a7002c3bc40d180162822050c00b01410326005886a818b002c17c40b180160572052c00b1845027600589568137002c1734099801616d204bc00b0a9102167798ebb08523bba040c25301b20ea41e74069818e0a6469e405b915e00ba004c009048a252426880a9007301440174031881200ba004c05b151e0024548806904162a240048349151e00c42ad857f0d761a346a4403180b600245488a8f00d2020402d800915222a3c034820b15110026547800901ce2a3c2db805b03de1aec35c86bd0d424154070803109d2025c01c8a3703720a1c1098ced13f202060428a8a80732a3c018809701c207bc35d868d0e9a1a840d6836b160d00c60708a8f0132026c0188081147210fc01c40318136038454781ef0d7241540048a89149200745f8916b00621184273845c8137038454781ef0d761a3400480c7013629243e38cc30b0200bc53587ad0061026e51b80998132038454780490136167c01c409b8016084c54781ef0d72415435d86a100b60a340708ced09e628242db809b208209a204dc00b00b613cc5048a8f0b6e026c5f0843f04d1026e0708a8f0b22016c0428b4b068d026600580e1151e07bc35c90550d761a84346805b0132273c14382131652138c2788ced1402330c501808513dd026600489d7151e07bc35c905522d6067c54789ff003a026c50040978b6e025c54440098132027423c8a8f00122a442ac803b09d62bea04eca8f0132016c545808514d61c64062409b83de1aec346871502b102665448a8f0012025e5ec805a811f0bf43d6802e80b7031c02d835b011d016e04b805b06920c3c2c882930285025e02d8363005d024e00583b2811f0914054808f00b61344017408f951e29cc66e80e1227207bc35d8617193213940248a888103007458f405b80a2252201cc4e71aad008618080d08017154c2aa808f005e016c0058309012e0cfc19c8d248017002c02d808f004200e42a985550612349c0d58bf919a5002e02d808f005e002c2a9855519fe0c24040408f804215442aa885500420e54005850b0e1e))) (q (q (ReplayFast.packedGroup 6 0x112c239828b00060272015c0af08920d5c00e803b02ae01941bd828b18be04ac1f280f708e6359c6e0853f023a029409a802a80cb00741ab803b02e206740ab808f02d6077c09184950d261a5432a861f06ae00740ab808f0076077c12680e10242019418d81bf09ae3652094cf5301923d5a091c4f706ae002c0b781ad003a055c070847b04da0022090c35702c5045e80484291dbd03f60e5818508a20652078c45500da21f2067c01d02ae023c0fc40cd801605ba017c333005d032619b802e81770ce401740b3867a00ba055c33f005d0246198802e811b0d04017407f87ee00ba037c319005d01b61f7802e80d7158c154406186e200ea02fc011019d014e2d8805280bb04a40c740538b5e04ea014c00b003f007c0d3805300122b0c0b7803b00523ed40d48297204e06b2029c4390011012e01d84ef02d501260d8815f033a06f200fc0e10b2601240ab8fb509ca11ec02581f50c0e196c00f819b045e002200fc00b00763ed42c9815709ca07d4302847b035205bc00f828504f2083c10981a50aca0a6c3438009001605bc142859b0a0a0e8412e8b970345012e01d81a9001605bc279801f050a166c064825d00c2068c004804b04fa09e4078821310ea0692025c01f0012002c01d81a9050a166c27980c900c2068c01b825d01c201240ab847b02de066c02581a50aca0a6c036868f041e03c4066404b803e002400582850b3613cc064806103460974070804902ae11ec0b78e8501e201fa010c29b12b9002e010800b0096132c5064021809613440298c3509960c243a880070042207420e81368043014c61a804b0b3233ac14684d10ada132c003850b0a2e0de404690ab02661edc08387431a7209dc4ad400b809613442b68053000e00840058c0106dd0086003825d00ba012c26884cb0042014c3a8805f186a29bc01780c7038e29c202fc02100be165c02584d1005e132c037835100d501be02584cb00de0084268802f058226ec0638741081231e431e867b08d501be2a6802100be165c02584d1005e01ae4ac80c680bf008402e804b09961d4402f806b018e28ec0a089ad147a0b7449f405f8096134401784cb00a61d442cc8ceb186a44242198b0d161e0ec4004405d80961344017812107f600241d0859519d1012e025800b00ba017c0ef81ed0096002c02e805f0ea20824003815708f206744c98b0a80bb014c61a81a3009607b402481570ea20d84104404b80a6001c1438c01009601742798049003e055c0e685c301c2056427b850d0db238dc1a6405d80a6001c0bf4021804206a40298007007605fc037402180a6008402e8b4100df1cac005405d8042014c0048c3509a200bc0038a4500ba0e8412e8aab01c101762658a4c8043001c3a880530996134402e806b0e5601bc04881c302e21fd44ed8a4d19fa1a2c34a86350c3e28c44d780e103422cdc2138f41037e07ec11980630e36207425280208123017439584cb149a0174035872b0996276c3ed84f700de070c67e868b0c6a28c405989ae80df1d44527406b9e3e014a02ec053000e05fc005405380ba02ec017806b00de014c3a880070412134c12d80910096063c0e286b1083634ac56e405d81fa02ec01780ab00d61d4400384cb031e09745138a9d0302017453e40fd817600bc0038cdd05fa03ce60680e0817701ac029806f0ea2001c26684d103be05c410481b902ae067412d8479195e2c2a055c0bb015600bc268815e8177057c265894c8157001c12e80ab0c9e251a055c751129d01c617e802e80df01ac038800a80d71cac03585991856048c0299109051d01ae029805f086601bc26880e100d6055a037c5750b82014c2ba806f0ea2017c26986b1005e001c285841d07820df2037c5750ea21ac4029805f000e30ac285802f02e2121c0a382c880a71d44029853b0aea15b4005801f041200ec6a5819102e5014e029800b1dca014c005806f09a2415c0178751103a024c02480ab041a08aa037c0530016007c2e24053800e012405d815701c21d44104806f05ee415c029406f837213942c98baa80a7001c07080490176055c2728fb50ea2164c39584d300a604dc1f280f303e21714556829102b5014e88480bb0ea20824024815701c2001c2cc84f309a606e48458163036e0594004805315f2045c1a7801305da0c842a0806f167e13dc2d980fd039207cc1e481b281770384063875109a21ac4003872b005e164c024825d081202ec0ae81870632291c53e81611179061e2c98a4f153a23140b0c54d09ca1104197875e82bb3c442c58f288243001c12e40fd947212c40d7406b833a422a005c00700d603f415b87510ada134440e802f099616640909071030e031c890800b01060de41be412184b203f63a8806b0ada134440e8d690b82142c000858b005e132c6a788af01af05c40178c63224205a448240ab86fa04da035c751031e02ac0358049099a00bc04890e30ea2082400380d705f6076c1028f71093e3ce206bc04b041205740cf81810d62080420d8d2b1f3102ae3a8820900d6012404881650d6e063426690e3000e076c1028d2b08363dd2035c7510412055c7da84eb0156067401d806b02be06940d381a90b2e1832055c15709d61d441048479000e09740d3843f06ed01ae00385991696168c0dc40219e8636440da8f4a800f008402585c1000e) (ReplayFast.packedGroup 6 0x7402d85cf06520c9c0438025020a056a00ec01b0002162c8878051003600cc000858b221e0d5c00e80090016132c28b879d1f7202048908169001a3d6a019c01b0002162c262834b0016145c16c86c9031e00ca028c84300350076005801b0002105c262806505be0c9c246858b00b600748a3818d0067006c000858b005a1314032835707ca132c28b850b221e05c416c8b4d0522031c019805116e6051c252815c803b006c000858b082e131403282df064e016c1e1848d06ae132c28b910f02e21e740c58081169a2ffc00480c7029225344a38033003a32f2008c0110279019600d844d0516019400186d680cb006c000858b0a261ba2031c32700b5015e261801a80a329fc4cd83f30195012686885e11fba02cc7f1400d801a2d7c445400d88ae0032023c89108a6221201ac515018900c67f280bb01563f7c8688fdc805324cc49d814f1269007e09c801a802300bc0a6400d88a621ca002c01b09a2006c265801b002200142c68539079a15c48a38202800b0044006844d089200243b98029079a00c4843800520f601f40438073015a015c076801e8053006c22680110ee600342248177077a13141938035026e174c28b850b04a600a4063812101d100c60088030803f05c40b48113003d00c61e684490092015c1a94011878e004401882f306a500fe262801a8063006c1e383bb0b4a00442c3809b0d4a0034226800117a2112400484c5006a0d4c62a912701b243c42e98031018d00d62d280e4803f007c3fe401180362f442c6857101b6080a006c00d0036018c1de801100a216cc2d786a900c6113401a80c68023006c03185390b1a0ef4000844d089205947608259008e004401f8065006a01240568057001613140c5811f0522019c14f81790122091a033c7ff1002201c1c2880280cb006c1de8050808f006c03183bd008e014626282a0808f006c2d9844d00c614e42c68ec10f6a04ac0a8800104b2112409b80510092142c2ef811e801b0eec006844d018e0f1c02380ec80c70f241e68d05001a018c02086090b6616bc28b817c80c7006c01e83cd1a0a018c2b7813705be0c9a031c03d0792169409b806301f203ea031c3cd0792003468285a50a8a02da01ec4d10035003600d84d100361d9c009800d079a00f42628326801b006c262800c803f0214124814b1eda10a4768400d8ece0034868844d00c6007c0634063878e0d4a01ec045008600f409b85170265007e00d8035003e0104032800f0ece036c06c85a50012174c2b88137025a018a032c051210a0f2a028c047026e174c02b4047803616941868bd101b615c408b82310b190106265801a806b006c265801b098a00d2018c01b0e060104023810f006201fc0288951114900d600f80350022150c29f8539016e03b405f80490db60f42018c01b0002291c12e803102f21484229890a80c7006c000806304ba00c43f1815d01923cca031c07f00a20972024c3bb0ba604da01ac01b0a720da42c6803501260b441de823501d900d600d8539003e1634004800b06d216541d485470a8614fc0848439006a03b411c80bf00f6174c09b8c7b01ce02f445e807f00a22464024891a80a311446c480eb1e6900d600d8001077e04dc0c585d30576094c08f4029803600043df401f80ce006a00ec06f08ae01da00dc029003606a40048051003e002c01a84cd003a03f403184ef02da06ac0cc856301e201b4342866b098201941044063801613bc0cb405180a20334005801f003a03f410485d701c10146260801f82b201e4031801f0f5a01ac028800b02ae153410f401f803e03340ab854d0b2207d430b8683019a058c12e81ad0e2e031a031c02903be002421c859502ae01c4091404989d602d200fc0510016018c0b7801f009205aa031c1a7005201ac0fa81df02ae033c0b5811102bd014600d81a880930124070401b803601e406387ad00a1012e7f8802f1ff5006e00d84c7027e01e404c80f3014a05c40ce80e102ae012c08e918b0d2a187c10281bf00c6438c03c842301862d4c09840f3827e055c03880f2827f130400d411d80f202640b540b580e22eaa00dc01b099a02d207bc039018d019603783de8037006c03c809903bd006e00d807901320674005820902ae11e4247868b0c52057c1058d550349006e03c809903be06740ab80e100f20264005820908f2123c3458635001208bc00d8065023901e600580f700f202940f28e37158605bc0d1825d03060024229813e80f3030407b81d716962b0c20f81831be6311c0ff807903d503de0d1800b01ed04460b3800b022104a60b880d718aa07f4236812882b70224059813c82ab02240a9c0c9029b3ff476e84291fed052653f845713b904ee05980c91fd500ae0158e26811f0d74047411181c2074408841359fba00bc7ef40f383ea03cc0ab412b804608640aa815317160412091c19d20f104860188c6e821f05e4046810e823b13e40e9411781361dca07bc01f02d600740ab80e10cc20022052c00b17b201ae0668009035a03841ae843902ae11ec2a6828700d6308410786790cb608bc0cd81ce802b2d8400a406580ca1df2047c14d02f6327c14a4089822e4002032c22701c1018674c80bb1d2500ae0178e28802f00ec015806500c200ec015801d03ae000400b81710ec6075c1848381011101960a481d68077)) (q (ReplayFast.packedGroup 6 0x240088001001e145c28580310696000c03e810100522ffc0a480b9001a01340344011802200040c581148023000400780310696000c20e807d0046009c10a885901620ed41db8009013a004c04d8015225e004200ac00104e21cc2009cc5501b22bcc008400f800200c420e807d0006003c0118027042a0c9c42c805b076e0402007c0030066000403e818b001e094404d8213016a0054194813a801f00040c5800f022a000c003848b00fa042c62a80d9010e0024194805b154a0552007c033001e004c193805b002a315406c800902a6021c3f040158062001c2458c630205001e020803d018e001c01c8072800f001c00a80391309005605c8008800f3c640a080391331000601e8001000e346401f80410016451c36480dd01b6063c03d800f014e1d0c016850b0a2e2d344aa8075002e39fc13d91150179001e000803f000e000401880331a3200fc020813b04de063c016801b0032005451f81fd041a11cc04880390f9d0066019813b024e002451f8154802f02940fb8fe8802b05540044007864e0ca4012808701bd000601f802f0002001c00b825d006201dc5a58015127a00c41f280c7028211a434090551872014200ac001000e005c12e803100ee2d2c00a8019044a29c200cc03100ee0f940a28021107a164402f91de802b006400a8a7e80330004003801704ba00c403b8b4b018e0ffc341865f211202bc88b40178002097400b801900a100be05b821c803300640058225155100860058ad88033002c517401788aa29fc4a38015844a2882003c0070002002c020801506a225542c88017003224dc010802f16961d6430b8f510dba31bc0ec8089194e251a017c00b180201c4052804902690086020800b000e0004018830918020f140638071014a23d200cc041000604340d885a301320c243ac8019024a45ec3558da880333a4471380e3018d005e00a80070082063c0168003021a00c40b885250e8606c42d1808b0eb23a4400b8b271b521aac0718d391c4d005e0f48fbe802b001c020818f000600c400a81710a4a13cc2d1808b002e006402d83250a31006600480411d82002c000838b0ba62c4c285806f00c2013401b86ed008644844468047011e21a200bc0310082022c28b8062802b001c020818f000600c45a685130a2e00544df8099015a035a00ac18f005a00c40c98016800f00fc0188007000201dc0208103091a0b7c1e2869d031a0c9c0148017005a064c0484007807a000420e80308003001c01880650002030489080a880031cb4000851101a100060008031021a0204003872d002a006401c804e8033001c0388003006202047ee802f1fbe2b9c03f812e802b001c038845b13d60054890804f1d1e3f9c7128fdf1e1a02541ed8c2d1839005601880811849000600080150065000600c80c7000e255469e86ff000216e4068850716e5005600c8031018e000c0408007002a029447a80b300763f7200ac019000e255401880650102005401091d91f2e1bb40078045006a04ec193838700ae1d6457e40218032031c003895511ea445c010845700110086010805c803300643964035806201940408f97014641ec09d4019800e01c414380d1006201940638955000600d427986ff00a6448407f80090232020c69c8457003224ca018c03d00b200c402a803f0bc201041c983990096027c2384055807e00cc01e805480c300b4216804d0125012e055804a80b3019c03c80c2809b00b402c84a5216500c60268085008200fc03380550a7201f401985e10156063c00f85d30db62f44016806f000a1d9c06f8175006200240308b4d044202ec4aa837f1ff9013601f803d01860134285808c818700f428b808d80aa00ca026c03d00aa00cc2f0804b00ce01f40468085031e007c2e9804d000a0cac037822312bd023660a873f1965015606180c900aa02347fd40c3811a02cc7f840ab817602ac7f5401b811a032400d40bd837602242368d3303b102e6228825c80d3260c0a0805c8037057400d4001800201a205bc001017102d600090c4815b00043c240a580020a62050c7450035026e127801a813333ac00d40938002183a027c001009d024600087f0811300040e14085a0e2006a041c0011a2d020620c801a80ff161400d407d8ae2006a03cc56f003501de20b801a80e700044b3407180020ae2037c001057901b6000894080d7162c00d40678b1a006a032c4150035017e00d84cb09d62b4202ec001148d01460058954806700cc063403b8106318c00d8585092e0282019cf15007a03bc0758963200e38ac137805b0b9e315404480088053006c1f2858b02ba00bc78740179ea20bdc00b80b306963d5a00ec0110011005e7a9802f1ea1000600d84d1003600042c5801b003a00a40608001083a005c06380331c4e00e400e8a048067006c00e80290182000420e8017018e0c242618039129e43444a3806f1c5100a600d801d000200ec20e401d803600042c5801d00ca00a4383801b0052000400e83c10512000c36b81d505b500a6014801b000200741e08289099613cc103810701a6017a014c03f00360074000803300060e2c1e083b700ca0d5c1f2800b099605c42c285110a2e46cc16c829100ba03545a680190fde00a2019c01b098a007402a8001082e0f1403284cb0251007600d8009098a00042c58065082e) (q (ReplayFast.packedGroup 3 0xe01e80f68003002c01e8001000a11c412e800121860024063800300722552001c4531e6a00e40a0806c800301ac00580010062001c04080a10006003400780110056016c0608f970a220e4c062811b06ca0072007c007006202040208001014200341848012801b001c0188081007e000c19483270a62003407a800e802700c400380c7010203ac0144011800e000401880810142007a006c001000e00c4040803f000601f4194800d01f5003e000807d001e025c04380b50021001e01f8006802302fc125400f822a0002006c213000202d404d4007807a003c2e98007001a00c424580c718c644845e880d8801b) (ReplayFast.packedGroup 0 0x2002c020803d000625144a689550b22251c0a1839f121d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31766 : (runProg 6 (evenMask 217) (s31766,get4 s31766 0) p31766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h15 h23 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h102 h107 h109 h111 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u87 := (R u23 Z1129 23)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31766 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4746 u76 76),(R Z7754 u28 28),(R u1 Z5 1)⟩,⟨Z1193,(R Z5286 u109 109),Z1193,Z1193⟩,⟨Z2256,Z5846,Z2256,Z2256⟩,⟨Z3428,Z7090,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4881 u76 76) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1499,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1499,Z1499⟩,⟨(R u121 Z2541 121),(R Z6284 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3758,Z7231,Z3758,Z3758⟩⟩,⟨⟨Z637,Z5020,Z637,Z637⟩,⟨(R u38 Z1729 38),(R Z5524 u109 109),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 Z2859 120),(R Z6522 u111 111),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R (R Z4016 u76 76) u107 107),(R (R Z7424 u28 28) u80 80),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨Z926,(R Z5156 u84 84),Z926,Z926⟩,⟨(R u71 Z2013 71),(R Z5674 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6933 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R Z4294 u26 26) u90 90),(R Z7589 u28 28),(R (R Z4294 u26 26) u90 90),(R (R Z4294 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4786 u26 26) u76 76) u90 90),Z7808,(R u65 Z30 65)⟩,⟨Z1358,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u107 107),Z6060,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3547,Z7124,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z421 65),(R Z4909 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1566,(R (R Z5406 u26 26) u90 90),Z1566,Z1566⟩,⟨Z2611,Z6350,Z2611,Z2611⟩,⟨Z3803,Z7265,Z3803,Z3803⟩⟩,⟨⟨Z687,Z5041,Z687,Z687⟩,⟨Z1792,(R Z5561 u109 109),Z1792,Z1792⟩,⟨(R u57 Z2941 57),(R Z6592 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4076,(R Z7464 u80 80),Z4076,Z4076⟩⟩,⟨⟨Z1032,(R Z5185 u84 84),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z5700,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6982 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨Z4396,(R Z7633 u28 28),Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4813 u76 76),(R Z7847 u111 111),(R u65 Z68 65)⟩,⟨Z1381,(R (R Z5338 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u62 Z2364 62),(R Z6132 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3620,Z7154,Z3620,Z3620⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4945 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1606,(R Z5445 u107 107),Z1606,Z1606⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6406,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3862,(R Z7298 u80 80),Z3862,Z3862⟩⟩,⟨⟨Z777,(R (R (R Z5075 u26 26) u84 84) u90 90),Z777,Z777⟩,⟨(R u4 Z1836 4),Z5593,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2960 121),(R Z6708 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4162 u84 84),(R Z7502 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨Z1103,(R (R Z5206 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2173,Z5781,Z2173,Z2173⟩,⟨(R (R Z3258 u111 111) u128 128),Z7044,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,⟨(R Z4556 u107 107),(R Z7690 u28 28),(R Z4556 u107 107),(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4847 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5358 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2461,Z6212,Z2461,Z2461⟩,⟨Z3710,(R Z7198 u80 80),Z3710,Z3710⟩⟩,⟨⟨Z547,Z4990,Z547,Z547⟩,⟨(R u1 Z1672 1),(R Z5479 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2745,Z6464,Z2745,Z2745⟩,⟨Z3884,(R Z7358 u28 28),Z3884,Z3884⟩⟩,⟨⟨(R u65 Z856 65),(R Z5102 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5628 u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),Z6900,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4254 u26 26) u90 90),Z7535,(R (R Z4254 u26 26) u90 90),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨Z1126,Z5248,Z1126,Z1126⟩,⟨Z2212,(R Z5817 u109 109),Z2212,Z2212⟩,⟨Z3353,(R Z7065 u111 111),Z3353,Z3353⟩,⟨(R (R Z4636 u109 109) u117 117),(R Z7735 u28 28),(R (R Z4636 u109 109) u117 117),(R (R Z4636 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R (R Z7760 u28 28) u111 111),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u120 Z1224 120),(R Z5294 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2260,Z5856,Z2260,Z2260⟩,⟨Z3445,Z7099,Z3445,Z3445⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4887 u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u126 Z1541 126),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2556 u117 117),(R Z6304 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3763,Z7241,Z3763,Z3763⟩⟩,⟨⟨(R Z650 u109 109),(R Z5027 u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1759 u102 102),Z5531,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 Z2908 120),(R Z6542 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4030 u76 76),(R (R Z7434 u28 28) u80 80),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2024 u111 111),(R Z5680 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3107,(R Z6939 u80 80),Z3107,Z3107⟩,⟨(R (R Z4306 u26 26) u90 90),(R Z7593 u28 28),(R (R Z4306 u26 26) u90 90),(R (R Z4306 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R Z7816 u111 111),(R u65 Z34 65)⟩,⟨(R Z1365 u28 28),(R (R Z5322 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z6080,Z2310,Z2310⟩,⟨Z3579,(R Z7130 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z428 65),(R Z4920 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1585,(R (R Z5411 u26 26) u90 90),Z1585,Z1585⟩,⟨(R Z2635 u52 52),Z6358,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3830,Z7271,Z3830,Z3830⟩⟩,⟨⟨(R Z700 u80 80),Z5050,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1816 u107 107),Z5567,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2946 57),Z6632,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4094,(R Z7470 u80 80),Z4094,Z4094⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5192 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2119 121),Z5707,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),(R Z6993 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4434 u107 107),(R Z7643 u28 28),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4828 u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1387,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1387,Z1387⟩,⟨(R u126 Z2386 126),Z6172,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3651,Z7163,Z3651,Z3651⟩⟩,⟨⟨Z493,(R (R Z4950 u26 26) u90 90),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5450 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2700 116),Z6416,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3868,(R Z7303 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u116 Z1847 116),(R Z5608 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2964 121),Z6887,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4184 u84 84),(R Z7512 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨Z1107,Z5216,Z1107,Z1107⟩,⟨Z2183,(R (R Z5789 u107 107) u109 109),Z2183,Z2183⟩,⟨Z3317,Z7049,Z3317,Z3317⟩,⟨(R Z4576 u117 117),(R Z7696 u28 28),(R Z4576 u117 117),(R Z4576 u117 117)⟩⟩⟩,⟨⟨⟨Z287,(R Z4863 u76 76),Z287,Z287⟩,⟨(R Z1469 u30 30),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2477 u64 64),(R Z6224 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3718,Z7209,Z3718,Z3718⟩⟩,⟨⟨(R u4 Z555 4),Z4995,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1695 65),Z5488,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2781 62),Z6472,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z3976 u76 76),(R Z7400 u80 80),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R Z885 u26 26),(R Z5125 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1928 38),(R Z5643 u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3033 57),Z6912,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4262 u26 26) u90 90),Z7557,(R (R Z4262 u26 26) u90 90),(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),Z5256,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2244,(R Z5822 u109 109),Z2244,Z2244⟩,⟨Z3372,(R (R Z7072 u28 28) u80 80),Z3372,Z3372⟩,⟨Z4666,(R Z7740 u28 28),Z4666,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4766 u76 76) u84 84),Z7769,(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),Z5302,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2267,(R Z5865 u117 117),Z2267,Z2267⟩,⟨Z3471,Z7106,Z3471,Z3471⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4897 u76 76),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1553,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1553,Z1553⟩,⟨(R Z2584 u52 52),(R Z6316 u80 80),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3780,(R Z7249 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z654,(R Z5031 u109 109),Z654,Z654⟩,⟨(R Z1763 u102 102),Z5549,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6554 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R Z4048 u76 76),(R (R Z7446 u28 28) u80 80),(R Z4048 u76 76),(R Z4048 u76 76)⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5167 u84 84) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u120 Z2062 120),(R Z5686 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6952,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨Z4322,Z7605,Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z7823,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1370,(R (R Z5327 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2320,Z6103,Z2320,Z2320⟩,⟨Z3595,Z7139,Z3595,Z3595⟩⟩,⟨⟨Z453,Z4935,Z453,Z453⟩,⟨Z1592,Z5419,Z1592,Z1592⟩,⟨(R u116 Z2643 116),(R Z6364 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3839,Z7277,Z3839,Z3839⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1820,Z5580,Z1820,Z1820⟩,⟨(R u121 Z2951 121),(R Z6644 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4120,(R (R Z7476 u80 80) u111 111),Z4120,Z4120⟩⟩,⟨⟨Z1076,(R (R Z5196 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2159,(R Z5759 u107 107),Z2159,Z2159⟩,⟨(R u126 Z3208 126),(R Z6997 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4480 u107 107),Z7656,(R Z4480 u107 107),(R Z4480 u107 107)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4836 u76 76),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1391,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1391,Z1391⟩,⟨Z2402,Z6184,Z2402,Z2402⟩,⟨Z3671,(R Z7178 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4964,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1643,Z5467,Z1643,Z1643⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6432,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3876,Z7316,Z3876,Z3876⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1855,(R (R Z5617 u107 107) u109 109),Z1855,Z1855⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4216,(R Z7523 u28 28),Z4216,Z4216⟩⟩,⟨⟨Z1114,Z5228,Z1114,Z1114⟩,⟨Z2188,(R (R Z5795 u107 107) u109 109),Z2188,Z2188⟩,⟨Z3321,Z7056,Z3321,Z3321⟩,⟨(R Z4596 u107 107),Z7708,(R Z4596 u107 107),(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1476,(R (R Z5377 u26 26) u90 90),Z1476,Z1476⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6244,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3729,(R Z7217 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z599,Z5000,Z599,Z599⟩,⟨(R u65 Z1703 65),Z5498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6496 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7407 u80 80),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5131 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1933 38),Z5652,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z3048 121),Z6921,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4278 u26 26) u90 90) u107 107),Z7570,(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),(R Z5273 u117 117),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2248,(R (R Z5828 u109 109) u117 117),Z2248,Z2248⟩,⟨Z3412,(R Z7077 u80 80),Z3412,Z3412⟩,⟨(R (R Z4733 u76 76) u84 84),(R Z7744 u28 28),(R (R Z4733 u76 76) u84 84),(R (R Z4733 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4779 u76 76),Z7797,(R u65 Z26 65)⟩,⟨(R u121 Z1279 121),(R (R Z5313 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,Z6032,Z2285,Z2285⟩,⟨Z3505,Z7114,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),(R Z4904 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u23 Z1558 23),(R (R Z5401 u26 26) u90 90),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u116 Z2590 116),(R Z6332 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3786,(R Z7253 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z683,Z5036,Z683,Z683⟩,⟨Z1773,(R Z5557 u107 107),Z1773,Z1773⟩,⟨(R (R u120 Z2928 120) u128 128),Z6576,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨(R (R Z4058 u26 26) u90 90),(R (R (R Z7450 u28 28) u80 80) u111 111),(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5172 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u120 Z2076 120),Z5691,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6964,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4340 u109 109),Z7614,(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4800 u76 76),(R Z7831 u111 111),(R u1 Z42 1)⟩,⟨Z1375,(R (R Z5333 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6112 u80 80),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3615,Z7148,Z3615,Z3615⟩⟩,⟨⟨Z473,(R (R Z4940 u26 26) u90 90),Z473,Z473⟩,⟨(R Z1601 u87 87),Z5431,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u116 Z2648 116),(R Z6390 u111 111),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3858,Z7289,Z3858,Z3858⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5071 u84 84),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u4 Z1827 4),(R Z5589 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4136 u84 84),Z7489,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨Z1086,(R (R Z5201 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2166,(R Z5766 u109 109),Z2166,Z2166⟩,⟨Z3231,Z7037,Z3231,Z3231⟩,⟨Z4506,Z7674,Z4506,Z4506⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u8 8),(R (R Z4841 u76 76) u109 109),(R (R u4 (R Z166 u3 3) 4) u8 8),(R (R u4 (R Z166 u3 3) 4) u8 8)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6196 u28 28),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3692,(R Z7191 u80 80),Z3692,Z3692⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4984,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5472,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2738,Z6448,Z2738,Z2738⟩,⟨Z3880,Z7339,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z849 65),(R Z5089 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u68 68),(R Z5623 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4236,(R Z7527 u28 28),Z4236,Z4236⟩⟩,⟨⟨Z1121,Z5240,Z1121,Z1121⟩,⟨Z2204,(R Z5809 u107 107),Z2204,Z2204⟩,⟨Z3339,Z7060,Z3339,Z3339⟩,⟨(R Z4618 u107 107),Z7723,(R Z4618 u107 107),(R Z4618 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4874 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1495,(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),Z1495,Z1495⟩,⟨(R u57 Z2509 57),Z6260,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3738,Z7222,Z3738,Z3738⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5014,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u38 Z1713 38),Z5509,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2836,Z6508,Z2836,Z2836⟩,⟨(R Z4002 u76 76),(R Z7416 u80 80),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5150 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1949 38),(R Z5668 u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z3069 u107 107),Z6925,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4286 u26 26) u90 90),Z7581,(R (R Z4286 u26 26) u90 90),(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),(R Z5279 u107 107),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2252,(R Z5837 u109 109),Z2252,Z2252⟩,⟨Z3422,Z7084,Z3422,Z3422⟩,⟨(R (R Z4742 u76 76) u107 107),(R Z7749 u28 28),(R (R Z4742 u76 76) u107 107),(R (R Z4742 u76 76) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4747 u76 76) u117 117),(R Z7755 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z1208 u8 8) u56 56),(R Z5287 u109 109),(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨Z2257,(R Z5848 u117 117),Z2257,Z2257⟩,⟨Z3430,Z7096,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4882 u76 76) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1530 126),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z6292,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3759,Z7232,Z3759,Z3759⟩⟩,⟨⟨Z646,(R (R Z5021 u107 107) u109 109),Z646,Z646⟩,⟨Z1746,Z5525,Z1746,Z1746⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6524 u111 111),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z7427 u80 80),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨(R u23 Z928 23),(R (R Z5158 u84 84) u107 107),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u71 Z2016 71),(R (R Z5676 u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6936 u28 28) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4296 u26 26) u90 90),(R Z7590 u28 28),(R (R Z4296 u26 26) u90 90),(R (R Z4296 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4787 u26 26) u76 76) u90 90),(R Z7809 u111 111),(R u65 Z31 65)⟩,⟨(R Z1362 u28 28),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6064 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3572,(R Z7125 u111 111),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4912 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u23 Z1568 23),(R (R Z5407 u26 26) u90 90),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2613,Z6352,Z2613,Z2613⟩,⟨Z3805,Z7267,Z3805,Z3805⟩⟩,⟨⟨Z695,Z5042,Z695,Z695⟩,⟨(R Z1813 u107 107),(R (R Z5562 u109 109) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2942 57),Z6600,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4084,(R (R Z7465 u80 80) u111 111),Z4084,Z4084⟩⟩,⟨⟨(R u23 Z1038 23),(R Z5186 u84 84),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u57 Z2095 57),Z5701,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),Z6985,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4408 u117 117),Z7636,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4822 u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1384,(R (R Z5340 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6136,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3642,(R Z7155 u111 111),Z3642,Z3642⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4946 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1614,(R Z5446 u109 109),Z1614,Z1614⟩,⟨(R u116 Z2694 116),Z6408,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3863,(R Z7299 u80 80),Z3863,Z3863⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R Z1839 u52 52),(R Z5594 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4170 u84 84),Z7505,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨Z1104,(R (R Z5207 u26 26) u90 90),Z1104,Z1104⟩,⟨Z2175,(R Z5784 u117 117),Z2175,Z2175⟩,⟨(R Z3259 u128 128),Z7046,(R Z3259 u128 128),(R Z3259 u128 128)⟩,⟨(R Z4558 u109 109),(R Z7691 u28 28),(R Z4558 u109 109),(R Z4558 u109 109)⟩⟩⟩,⟨⟨⟨Z247,(R Z4848 u76 76),Z247,Z247⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2463,Z6216,Z2463,Z2463⟩,⟨Z3712,Z7202,Z3712,Z3712⟩⟩,⟨⟨(R u4 Z548 4),Z4992,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1689 65),(R Z5482 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2772,Z6468,Z2772,Z2772⟩,⟨Z3885,(R (R Z7359 u28 28) u111 111),Z3885,Z3885⟩⟩,⟨⟨Z859,(R Z5115 u84 84),Z859,Z859⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5634 u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3030 57),(R Z6907 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4256 u26 26) u90 90),Z7546,(R (R Z4256 u26 26) u90 90),(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨Z1127,(R Z5249 u107 107),Z1127,Z1127⟩,⟨Z2213,(R Z5818 u109 109),Z2213,Z2213⟩,⟨Z3355,(R Z7068 u80 80),Z3355,Z3355⟩,⟨(R Z4642 u109 109),(R Z7736 u28 28),(R Z4642 u109 109),(R Z4642 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4755 u76 76) u84 84),(R (R Z7763 u28 28) u111 111),(R u65 Z19 65)⟩,⟨(R u120 Z1228 120),Z5296,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2261,(R Z5858 u117 117),Z2261,Z2261⟩,⟨Z3449,Z7100,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z363 71),(R Z4888 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R Z6308 u80 80),Z2560,Z2560⟩,⟨Z3775,Z7243,Z3775,Z3775⟩⟩,⟨⟨(R Z651 u109 109),(R Z5028 u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1760 u102 102),Z5544,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6544 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R (R Z4034 u76 76) u117 117),(R Z7437 u80 80),(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5163 u84 84) u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2030,(R Z5681 u109 109),Z2030,Z2030⟩,⟨(R u116 Z3117 116),(R Z6941 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R Z4308 u26 26) u90 90),(R (R Z7594 u28 28) u111 111),(R (R Z4308 u26 26) u90 90),(R (R Z4308 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4792 u26 26) u76 76) u90 90),Z7819,Z35⟩,⟨(R Z1366 u28 28),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2316,(R Z6092 u111 111),Z2316,Z2316⟩,⟨Z3589,(R Z7132 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4921 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1586,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1586,Z1586⟩,⟨(R Z2637 u52 52),Z6360,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3833,Z7273,Z3833,Z3833⟩⟩,⟨⟨(R Z701 u80 80),(R Z5052 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1817 u107 107),(R Z5568 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2947 57),Z6634,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4096,(R (R Z7471 u80 80) u111 111),Z4096,Z4096⟩⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R (R Z5193 u26 26) u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5753 u107 107) u109 109),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3205 126),(R Z6994 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4462,(R Z7646 u28 28),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4829 u76 76) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1388,(R (R Z5345 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u126 Z2390 126),(R Z6176 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3653,(R Z7167 u111 111),Z3653,Z3653⟩⟩,⟨⟨Z503,(R (R Z4951 u26 26) u90 90),Z503,Z503⟩,⟨Z1633,Z5452,Z1633,Z1633⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6422,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3873,Z7308,Z3873,Z3873⟩⟩,⟨⟨(R Z784 u8 8),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨Z1849,Z5610,Z1849,Z1849⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6888,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4190 u26 26) u90 90),Z7515,(R (R Z4190 u26 26) u90 90),(R (R Z4190 u26 26) u90 90)⟩⟩,⟨⟨Z1108,Z5223,Z1108,Z1108⟩,⟨Z2185,(R (R Z5790 u107 107) u109 109),Z2185,Z2185⟩,⟨Z3318,(R Z7050 u111 111),Z3318,Z3318⟩,⟨(R (R Z4590 u107 107) u109 109),Z7698,(R (R Z4590 u107 107) u109 109),(R (R Z4590 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4864 u76 76) u117 117),Z290,Z290⟩,⟨(R Z1470 u30 30),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2480 u64 64),Z6232,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3719,Z7210,Z3719,Z3719⟩⟩,⟨⟨(R u4 Z557 4),Z4996,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),Z5489,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6476,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7401 u28 28) u80 80),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨Z897,(R Z5128 u84 84),Z897,Z897⟩,⟨(R u38 Z1929 38),Z5646,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z3034 57),Z6918,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4266 u26 26) u90 90),(R Z7558 u111 111),(R (R Z4266 u26 26) u90 90),(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),Z5257,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2245,(R Z5823 u109 109),Z2245,Z2245⟩,⟨Z3373,(R Z7073 u80 80),Z3373,Z3373⟩,⟨Z4672,(R Z7741 u28 28),Z4672,Z4672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4768 u26 26) u76 76) u90 90),Z7771,(R u65 Z23 65)⟩,⟨(R u121 Z1274 121),(R Z5308 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2279,Z5868,Z2279,Z2279⟩,⟨Z3472,Z7107,Z3472,Z3472⟩⟩,⟨⟨Z387,(R (R Z4899 u76 76) u117 117),Z387,Z387⟩,⟨Z1554,(R (R Z5397 u26 26) u90 90),Z1554,Z1554⟩,⟨Z2585,(R Z6321 u80 80),Z2585,Z2585⟩,⟨Z3782,(R Z7250 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z657,(R (R Z5032 u109 109) u117 117),Z657,Z657⟩,⟨(R Z1764 u102 102),(R (R Z5551 u107 107) u109 109),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6556 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R Z4050 u84 84),(R (R Z7447 u28 28) u80 80),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u120 Z2064 120),Z5687,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6955,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4332,Z7606,Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4797 u26 26) u76 76) u90 90),Z7826,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1372,(R (R Z5328 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2348,Z6104,Z2348,Z2348⟩,⟨Z3596,(R Z7142 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4937 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1595,(R Z5423 u109 109),Z1595,Z1595⟩,⟨(R u116 Z2645 116),Z6368,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3840,Z7279,Z3840,Z3840⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5064 u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u4 Z1822 4),(R Z5583 u117 117),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2953 121),Z6652,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4124 u84 84),(R Z7479 u80 80),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z1077,(R (R Z5198 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2161,(R Z5760 u107 107),Z2161,Z2161⟩,⟨(R u126 Z3209 126),Z7009,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4486,Z7661,Z4486,Z4486⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u8 8),(R Z4837 u76 76),(R (R u4 (R Z162 u3 3) 4) u8 8),(R (R u4 (R Z162 u3 3) 4) u8 8)⟩,⟨Z1392,(R (R Z5350 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2404,Z6188,Z2404,Z2404⟩,⟨Z3675,(R Z7188 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4967,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1654 u128 128),Z5468,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6434,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3877,(R Z7322 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1856 116),(R Z5618 u107 107),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6892,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4220 u107 107),(R Z7524 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩,⟨⟨Z1116,Z5230,Z1116,Z1116⟩,⟨Z2194,(R Z5800 u107 107),Z2194,Z2194⟩,⟨Z3323,Z7057,Z3323,Z3323⟩,⟨(R (R Z4608 u107 107) u117 117),Z7712,(R (R Z4608 u107 107) u117 117),(R (R Z4608 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z4869 u76 76) u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1481,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1481,Z1481⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z6248,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3733,Z7219,Z3733,Z3733⟩⟩,⟨⟨Z609,Z5001,Z609,Z609⟩,⟨(R u65 Z1704 65),Z5501,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6500,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R Z7408 u80 80) u111 111),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5132 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1936 38),(R Z5663 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z3055 121),(R Z6922 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R (R Z4280 u26 26) u90 90) u107 107),Z7572,(R (R (R Z4280 u26 26) u90 90) u107 107),(R (R (R Z4280 u26 26) u90 90) u107 107)⟩⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),Z5275,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2249,(R Z5830 u109 109),Z2249,Z2249⟩,⟨Z3413,(R Z7078 u80 80),Z3413,Z3413⟩,⟨(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z7745 u28 28) u111 111),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4782 u76 76),Z7798,(R u65 Z27 65)⟩,⟨(R u121 Z1280 121),(R (R Z5314 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2289 u107 107),(R Z6044 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3512,Z7119,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1560,(R (R Z5402 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u116 Z2598 116),(R Z6334 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3787,(R (R Z7254 u28 28) u111 111),Z3787,Z3787⟩⟩,⟨⟨Z684,Z5037,Z684,Z684⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5558 u107 107),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u57 Z2938 57),Z6580,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4060 u26 26) u90 90),(R (R Z7452 u28 28) u80 80),(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨Z1023,(R Z5173 u84 84),Z1023,Z1023⟩,⟨(R Z2078 u102 102),Z5692,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4356 u117 117),Z7622,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4801 u76 76),Z7833,(R u1 Z44 1)⟩,⟨Z1376,(R (R Z5334 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u62 Z2358 62),Z6114,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3616,(R Z7149 u111 111),Z3616,Z3616⟩⟩,⟨⟨Z484,(R (R Z4942 u26 26) u90 90),Z484,Z484⟩,⟨(R Z1603 u87 87),Z5438,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u116 Z2649 116),(R Z6392 u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3859,(R Z7293 u80 80),Z3859,Z3859⟩⟩,⟨⟨Z770,(R Z5072 u84 84),Z770,Z770⟩,⟨Z1829,(R Z5590 u109 109),Z1829,Z1829⟩,⟨(R u121 Z2957 121),(R Z6680 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4138 u84 84),(R Z7491 u28 28),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z1088,(R (R Z5202 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2167,(R Z5767 u109 109),Z2167,Z2167⟩,⟨(R Z3232 u64 64),(R Z7038 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩,⟨Z4508,(R Z7675 u111 111),Z4508,Z4508⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4842 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5355 u26 26) u90 90) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,Z6200,Z2454,Z2454⟩,⟨Z3696,(R (R Z7192 u28 28) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4986,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5474 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2740,Z6452,Z2740,Z2740⟩,⟨Z3881,(R Z7354 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z851 65),(R Z5090 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5624 u107 107),Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4240 u117 117),(R (R Z7528 u28 28) u111 111),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z1123,Z5241,Z1123,Z1123⟩,⟨Z2207,(R Z5810 u107 107),Z2207,Z2207⟩,⟨Z3341,Z7061,Z3341,Z3341⟩,⟨(R Z4620 u107 107),(R Z7727 u111 111),(R Z4620 u107 107),(R Z4620 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4875 u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1496,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1496,Z1496⟩,⟨(R u57 Z2512 57),Z6268,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3739,Z7223,Z3739,Z3739⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5016,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u38 Z1723 38),Z5516,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u23 Z2840 23),Z6512,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨(R Z4004 u76 76),(R Z7417 u80 80),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z917,(R Z5151 u84 84),Z917,Z917⟩,⟨(R u38 Z1950 38),Z5670,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z3071,Z6927,Z3071,Z3071⟩,⟨(R (R Z4288 u26 26) u90 90),Z7582,(R (R Z4288 u26 26) u90 90),(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨Z1182,(R Z5280 u107 107),Z1182,Z1182⟩,⟨Z2253,Z5838,Z2253,Z2253⟩,⟨Z3424,(R Z7085 u28 28),Z3424,Z3424⟩,⟨(R (R Z4743 u76 76) u109 109),(R Z7750 u28 28),(R (R Z4743 u76 76) u109 109),(R (R Z4743 u76 76) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4749 u76 76),(R Z7758 u28 28),(R u1 Z7 1)⟩,⟨Z1222,(R (R Z5288 u109 109) u117 117),Z1222,Z1222⟩,⟨Z2258,(R Z5849 u117 117),Z2258,Z2258⟩,⟨Z3441,(R Z7097 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z329 71),(R Z4884 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1535 126),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),(R Z6294 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3760,(R Z7235 u111 111),Z3760,Z3760⟩⟩,⟨⟨(R Z647 u109 109),(R Z5022 u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1752,(R Z5528 u117 117),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6532,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨(R Z4022 u76 76),(R Z7428 u80 80),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z5159 u84 84) u107 107),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u71 Z2019 71),(R Z5678 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3105 116),(R Z6937 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7591 u28 28),(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4789 u26 26) u76 76) u90 90),Z7811,(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),(R (R Z5320 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u76 76),Z6068,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3574,(R Z7128 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z424 65),(R Z4914 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1580,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1580,Z1580⟩,⟨Z2632,Z6354,Z2632,Z2632⟩,⟨Z3806,Z7268,Z3806,Z3806⟩⟩,⟨⟨Z696,(R Z5043 u117 117),Z696,Z696⟩,⟨Z1814,(R Z5564 u109 109),Z1814,Z1814⟩,⟨(R u57 Z2943 57),Z6602,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4088 u107 107),(R Z7468 u80 80),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z1054,(R (R Z5188 u84 84) u117 117),Z1054,Z1054⟩,⟨(R u57 Z2099 57),(R Z5703 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3198 126),Z6988,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4416,Z7637,Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4825 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1385,(R (R Z5342 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u62 Z2367 62),Z6154,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3645,Z7157,Z3645,Z3645⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4947 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5447,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6410 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3864,(R Z7300 u80 80),Z3864,Z3864⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1845,Z5596,Z1845,Z1845⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7506,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨Z1105,Z5210,Z1105,Z1105⟩,⟨Z2177,(R Z5785 u117 117),Z2177,Z2177⟩,⟨(R (R Z3260 u111 111) u128 128),Z7047,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,⟨(R Z4560 u109 109),(R Z7693 u28 28),(R Z4560 u109 109),(R Z4560 u109 109)⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z4859 u76 76) u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1447,(R (R Z5361 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2472,Z6218,Z2472,Z2472⟩,⟨Z3713,Z7204,Z3713,Z3713⟩⟩,⟨⟨(R u4 Z551 4),(R Z4993 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1692 65),(R Z5486 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2777 62),Z6469,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3886,Z7378,Z3886,Z3886⟩⟩,⟨⟨Z864,(R Z5120 u84 84),Z864,Z864⟩,⟨(R (R Z1923 u109 109) u117 117),Z5636,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3031 57),Z6909,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4258 u26 26) u90 90),Z7547,(R (R Z4258 u26 26) u90 90),(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨Z1128,Z5251,Z1128,Z1128⟩,⟨Z2242,(R (R Z5819 u109 109) u117 117),Z2242,Z2242⟩,⟨Z3357,(R Z7069 u80 80),Z3357,Z3357⟩,⟨(R Z4644 u109 109),(R Z7737 u28 28),(R Z4644 u109 109),(R Z4644 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7765 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5299 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2262,(R Z5859 u117 117),Z2262,Z2262⟩,⟨Z3469,Z7101,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4894 u76 76) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u52 52),(R (R Z6310 u28 28) u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3776,Z7244,Z3776,Z3776⟩⟩,⟨⟨Z652,(R Z5029 u109 109),Z652,Z652⟩,⟨(R Z1761 u102 102),Z5545,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6548 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4042 u76 76),(R (R Z7444 u28 28) u80 80),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5164 u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2041 38),(R (R Z5683 u109 109) u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z3120 u128 128),(R Z6942 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R Z4310 u26 26) u90 90),(R Z7596 u28 28),(R (R Z4310 u26 26) u90 90),(R (R Z4310 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z7820 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1368,(R (R Z5325 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2318,Z6100,Z2318,Z2318⟩,⟨Z3591,(R Z7133 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z431 65),Z4925,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1589,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1589,Z1589⟩,⟨(R Z2638 u52 52),(R Z6362 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3835,Z7274,Z3835,Z3835⟩⟩,⟨⟨(R Z702 u80 80),(R Z5053 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1818,Z5571,Z1818,Z1818⟩,⟨(R u57 Z2948 57),Z6636,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4108 u117 117),(R Z7473 u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R Z1074 u117 117),(R (R Z5194 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2136,(R Z5754 u107 107),Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R Z6995 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4466,(R Z7648 u28 28),Z4466,Z4466⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4831 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1389,(R (R Z5346 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6178,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3656,Z7169,Z3656,Z3656⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4954,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1634,Z5453,Z1634,Z1634⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6424,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3874,Z7309,Z3874,Z3874⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1850 116),(R Z5613 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6889,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4192 u26 26) u90 90),Z7518,(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨Z1112,(R Z5226 u107 107),Z1112,Z1112⟩,⟨Z2186,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2186,Z2186⟩,⟨Z3319,Z7054,Z3319,Z3319⟩,⟨(R (R Z4592 u107 107) u109 109),Z7701,(R (R Z4592 u107 107) u109 109),(R (R Z4592 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨Z294,(R Z4866 u76 76),Z294,Z294⟩,⟨(R Z1472 u30 30),(R (R Z5375 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2491,(R Z6236 u80 80),Z2491,Z2491⟩,⟨Z3722,Z7211,Z3722,Z3722⟩⟩,⟨⟨(R u4 Z561 4),Z4997,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1700 65),Z5492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2790 62),(R Z6484 u111 111),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z3982 u76 76),(R Z7404 u80 80),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨Z909,(R (R Z5129 u84 84) u107 107),Z909,Z909⟩,⟨(R u38 Z1930 38),(R Z5648 u117 117),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z3045 121),Z6919,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4268 u26 26) u90 90),(R Z7561 u111 111),(R (R Z4268 u26 26) u90 90),(R (R Z4268 u26 26) u90 90)⟩⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),(R Z5268 u107 107),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2246,(R (R Z5824 u109 109) u117 117),Z2246,Z2246⟩,⟨Z3375,(R Z7074 u80 80),Z3375,Z3375⟩,⟨Z4704,(R Z7742 u28 28),Z4704,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4770 u76 76),Z7777,(R u65 Z24 65)⟩,⟨(R u121 Z1276 121),(R Z5309 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,(R Z5871 u117 117),Z2280,Z2280⟩,⟨Z3489,Z7109,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4900 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u23 Z1555 23),(R (R Z5398 u26 26) u90 90),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R Z2586 u52 52),(R Z6322 u80 80),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3783,(R Z7251 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z663,(R Z5034 u109 109),Z663,Z663⟩,⟨Z1765,(R Z5552 u107 107),Z1765,Z1765⟩,⟨(R u120 Z2920 120),(R (R Z6560 u28 28) u111 111),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z4054,(R (R Z7448 u28 28) u80 80),Z4054,Z4054⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5170 u84 84) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u120 Z2073 120),Z5688,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6958,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4334 u107 107),Z7608,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z7827 u111 111),(R u1 Z40 1)⟩,⟨Z1373,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1373,Z1373⟩,⟨(R u62 Z2351 62),Z6107,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3613,Z7145,Z3613,Z3613⟩⟩,⟨⟨Z462,(R (R Z4938 u26 26) u90 90),Z462,Z462⟩,⟨Z1598,Z5426,Z1598,Z1598⟩,⟨(R u116 Z2646 116),Z6374,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3841,Z7283,Z3841,Z3841⟩⟩,⟨⟨(R u71 Z745 71),(R Z5066 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,Z5586,Z1823,Z1823⟩,⟨(R u121 Z2954 121),Z6656,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7483 u80 80) u111 111),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨Z1079,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1079,Z1079⟩,⟨Z2163,(R Z5761 u109 109),Z2163,Z2163⟩,⟨(R (R u126 Z3210 126) u128 128),Z7017,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨Z4494,Z7668,Z4494,Z4494⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u8 8),(R Z4839 u76 76),(R (R u4 (R Z163 u3 3) 4) u8 8),(R (R u4 (R Z163 u3 3) 4) u8 8)⟩,⟨Z1393,(R (R Z5351 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2407,Z6192,Z2407,Z2407⟩,⟨Z3677,(R Z7189 u80 80),Z3677,Z3677⟩⟩,⟨⟨Z531,Z4979,Z531,Z531⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5469 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2731,(R Z6438 u111 111),Z2731,Z2731⟩,⟨Z3878,(R Z7333 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1858 116),(R Z5619 u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6893,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4224 u109 109),(R Z7525 u28 28),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨Z1118,(R Z5231 u117 117),Z1118,Z1118⟩,⟨Z2196,(R Z5801 u107 107),Z2196,Z2196⟩,⟨Z3333,(R Z7058 u28 28),Z3333,Z3333⟩,⟨(R Z4614 u107 107),Z7713,(R Z4614 u107 107),(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4870 u76 76) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1485,(R (R Z5380 u26 26) u90 90),Z1485,Z1485⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z6252,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3735,Z7220,Z3735,Z3735⟩⟩,⟨⟨Z618,(R Z5012 u107 107),Z618,Z618⟩,⟨Z1706,Z5502,Z1706,Z1706⟩,⟨(R u126 Z2816 126),Z6502,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3990 u76 76),(R Z7412 u80 80),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5136 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),Z5665,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z3057 121),Z6923,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R (R Z4282 u26 26) u90 90) u109 109),Z7574,(R (R (R Z4282 u26 26) u90 90) u109 109),(R (R (R Z4282 u26 26) u90 90) u109 109)⟩⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),Z5276,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2250,(R (R Z5833 u109 109) u117 117),Z2250,Z2250⟩,⟨Z3415,(R (R Z7079 u80 80) u111 111),Z3415,Z3415⟩,⟨(R Z4736 u76 76),(R Z7747 u28 28),(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4784 u26 26) u76 76) u90 90),Z7799,(R u65 Z28 65)⟩,⟨(R Z1282 u90 90),(R (R Z5315 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6052,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3528,Z7120,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z415 65),(R Z4907 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u23 Z1562 23),(R (R Z5403 u26 26) u90 90),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u116 Z2599 116),(R (R Z6340 u80 80) u111 111),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3789,(R Z7256 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z685,(R Z5038 u117 117),Z685,Z685⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5559 u109 109),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u57 Z2939 57),Z6584,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4064,(R Z7454 u80 80),Z4064,Z4064⟩⟩,⟨⟨(R u23 Z1025 23),(R Z5176 u84 84),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z2083,(R Z5694 u117 117),Z2083,Z2083⟩,⟨(R u62 Z3181 62),Z6976,(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨Z4366,Z7623,Z4366,Z4366⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4803 u76 76),(R Z7837 u111 111),(R u65 Z66 65)⟩,⟨Z1378,(R (R Z5335 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u62 Z2360 62),Z6120,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3618,Z7152,Z3618,Z3618⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4943 u26 26) u90 90) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1604 u87 87),Z5441,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2658,Z6400,Z2658,Z2658⟩,⟨Z3860,(R Z7294 u80 80),Z3860,Z3860⟩⟩,⟨⟨Z771,(R (R (R Z5073 u26 26) u84 84) u90 90),Z771,Z771⟩,⟨(R u4 Z1831 4),Z5591,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2958 121),Z6688,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4142 u84 84),Z7494,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R Z1098 u30 30),(R (R Z5203 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2169,Z5772,Z2169,Z2169⟩,⟨(R Z3233 u64 64),Z7042,(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨Z4510,(R Z7688 u28 28),Z4510,Z4510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4843 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5356 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2458,Z6202,Z2458,Z2458⟩,⟨Z3707,(R Z7195 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4987 u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1659,(R Z5475 u107 107),Z1659,Z1659⟩,⟨Z2741,(R Z6456 u28 28),Z2741,Z2741⟩,⟨Z3882,(R Z7355 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5093 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1879 38),(R Z5625 u109 109),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4248,(R Z7530 u28 28),Z4248,Z4248⟩⟩,⟨⟨Z1124,Z5242,Z1124,Z1124⟩,⟨Z2208,(R (R Z5812 u107 107) u117 117),Z2208,Z2208⟩,⟨Z3351,Z7063,Z3351,Z3351⟩,⟨(R Z4624 u109 109),(R Z7733 u28 28),(R Z4624 u109 109),(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4876 u76 76) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1497,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1497,Z1497⟩,⟨(R u57 Z2518 57),Z6272,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3750,(R Z7224 u111 111),Z3750,Z3750⟩⟩,⟨⟨Z628,(R Z5017 u117 117),Z628,Z628⟩,⟨(R u38 Z1724 38),Z5522,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 Z2856 120),Z6516,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z4012 u76 76),(R Z7419 u80 80),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u23 Z922 23),(R Z5152 u84 84),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u71 Z2007 71),Z5671,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6928,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R (R Z4290 u26 26) u90 90),Z7584,(R (R Z4290 u26 26) u90 90),(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨(R u23 Z1183 23),(R Z5283 u107 107),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2254,(R Z5839 u117 117),Z2254,Z2254⟩,⟨Z3425,Z7087,Z3425,Z3425⟩,⟨(R Z4744 u76 76),(R (R Z7751 u28 28) u111 111),(R Z4744 u76 76),(R Z4744 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4750 u76 76),(R Z7759 u28 28),(R u1 Z16 1)⟩,⟨(R u120 Z1223 120),(R Z5290 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2259,Z5852,Z2259,Z2259⟩,⟨Z3443,Z7098,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4885 u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1536 126),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R Z6300 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3762,Z7240,Z3762,Z3762⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5025 u107 107) u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1758,Z5530,Z1758,Z1758⟩,⟨(R u120 Z2907 120),(R Z6536 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨(R Z4024 u76 76),(R Z7430 u80 80),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨Z958,(R (R Z5160 u84 84) u107 107),Z958,Z958⟩,⟨(R u71 Z2022 71),(R Z5679 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3106 116),(R Z6938 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7592 u28 28),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R Z7812 u111 111),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),(R (R Z5321 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2297,Z6074,Z2297,Z2297⟩,⟨Z3575,(R Z7129 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z427 65),(R Z4919 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,(R (R Z5410 u26 26) u90 90),Z1583,Z1583⟩,⟨(R Z2634 u52 52),Z6356,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3823,(R Z7269 u111 111),Z3823,Z3823⟩⟩,⟨⟨(R Z699 u80 80),Z5046,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1815 u107 107),(R Z5565 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2945 57),Z6614,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4092 u109 109),(R Z7469 u80 80),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R Z1070 u87 87),(R (R Z5189 u84 84) u117 117),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2117 121),(R Z5704 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),(R Z6992 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4420,Z7639,Z4420,Z4420⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4826 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1386,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1386,Z1386⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6155,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3647,Z7159,Z3647,Z3647⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4948 u26 26) u90 90) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5448,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6412 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3866,(R Z7302 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1846,Z5597,Z1846,Z1846⟩,⟨(R u121 Z2963 121),(R Z6886 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4182 u84 84),Z7508,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨Z1106,Z5212,Z1106,Z1106⟩,⟨Z2180,Z5788,Z2180,Z2180⟩,⟨(R (R Z3261 u111 111) u128 128),Z7048,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,⟨Z4564,(R (R Z7694 u28 28) u111 111),Z4564,Z4564⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4861 u76 76),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1461,(R (R Z5362 u26 26) u90 90),Z1461,Z1461⟩,⟨(R Z2475 u64 64),Z6220,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3716,(R Z7205 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z553,(R Z4994 u109 109),Z553,Z553⟩,⟨(R u65 Z1694 65),(R Z5487 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6471,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨(R Z3974 u76 76),(R Z7398 u80 80),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z877,(R Z5121 u84 84),Z877,Z877⟩,⟨(R u38 Z1925 38),(R Z5639 u117 117),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3032 57),Z6910,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4260 u26 26) u90 90),Z7548,(R (R Z4260 u26 26) u90 90),(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),(R Z5254 u117 117),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2243,(R Z5821 u109 109),Z2243,Z2243⟩,⟨Z3359,(R Z7071 u80 80),Z3359,Z3359⟩,⟨(R Z4648 u109 109),(R (R Z7738 u28 28) u111 111),(R Z4648 u109 109),(R Z4648 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4761 u76 76) u84 84),(R (R Z7767 u28 28) u111 111),(R u65 Z21 65)⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨Z2264,Z5862,Z2264,Z2264⟩,⟨Z3470,Z7103,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z370 71),(R Z4896 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1547 u90 90),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2582 u52 52),(R (R Z6311 u28 28) u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3778,(R Z7248 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z653,(R Z5030 u109 109),Z653,Z653⟩,⟨Z1762,Z5546,Z1762,Z1762⟩,⟨(R u120 Z2914 120),(R Z6552 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R Z4046 u76 76),(R (R Z7445 u28 28) u80 80),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5165 u84 84) u109 109),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5685 u109 109),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z3124,(R Z6949 u28 28),Z3124,Z3124⟩,⟨Z4316,Z7599,Z4316,Z4316⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4794 u26 26) u76 76) u90 90),Z7822,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1369,(R (R Z5326 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2319,Z6102,Z2319,Z2319⟩,⟨Z3593,(R (R Z7134 u28 28) u111 111),Z3593,Z3593⟩⟩,⟨⟨Z440,(R Z4929 u109 109),Z440,Z440⟩,⟨Z1591,(R (R Z5417 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u116 Z2642 116),(R Z6363 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3837,(R Z7275 u111 111),Z3837,Z3837⟩⟩,⟨⟨Z703,Z5056,Z703,Z703⟩,⟨Z1819,(R Z5573 u117 117),Z1819,Z1819⟩,⟨(R u121 Z2949 121),Z6638,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4116,(R Z7475 u80 80),Z4116,Z4116⟩⟩,⟨⟨(R (R Z1075 u87 87) u117 117),(R (R Z5195 u26 26) u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2157,(R (R Z5757 u107 107) u117 117),Z2157,Z2157⟩,⟨(R u126 Z3207 126),(R Z6996 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4478 u107 107),Z7654,(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4834 u76 76) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1390,(R (R Z5347 u26 26) u90 90),Z1390,Z1390⟩,⟨(R (R Z2396 u102 102) u109 109),Z6180,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3658,Z7175,Z3658,Z3658⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4961,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1637,Z5466,Z1637,Z1637⟩,⟨(R u116 Z2706 116),Z6428,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3875,(R Z7310 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1852 116),Z5615,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6890,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4200,(R Z7522 u28 28),Z4200,Z4200⟩⟩,⟨⟨Z1113,(R Z5227 u109 109),Z1113,Z1113⟩,⟨Z2187,(R (R Z5794 u107 107) u109 109),Z2187,Z2187⟩,⟨Z3320,Z7055,Z3320,Z3320⟩,⟨(R Z4594 u107 107),Z7705,(R Z4594 u107 107),(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4867 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1475,(R (R Z5376 u26 26) u90 90),Z1475,Z1475⟩,⟨(R (R Z2501 u111 111) u128 128),Z6240,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3725,Z7216,Z3725,Z3725⟩⟩,⟨⟨(R u4 Z564 4),(R Z4998 u117 117),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1701 65),Z5494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6492,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨(R Z3984 u76 76),(R Z7405 u80 80),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5130 u84 84) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1931 38),(R Z5649 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4274 u26 26) u90 90),(R Z7568 u28 28),(R (R Z4274 u26 26) u90 90),(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),(R Z5269 u109 109),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2247,(R Z5827 u109 109),Z2247,Z2247⟩,⟨Z3376,(R Z7075 u80 80),Z3376,Z3376⟩,⟨(R Z4716 u117 117),(R Z7743 u28 28),(R Z4716 u117 117),(R Z4716 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4772 u76 76),(R Z7791 u111 111),(R u65 Z25 65)⟩,⟨(R u121 Z1277 121),Z5312,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2282,Z6030,Z2282,Z2282⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z392 1),(R Z4903 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1557,Z1557⟩,⟨(R u116 Z2589 116),(R Z6328 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3784,(R Z7252 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z667,(R Z5035 u109 109),Z667,Z667⟩,⟨Z1767,(R (R Z5555 u107 107) u117 117),Z1767,Z1767⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6568 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z4056,(R (R Z7449 u28 28) u80 80),Z4056,Z4056⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5171 u84 84) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u120 Z2075 120),(R Z5689 u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4336 u107 107),Z7613,(R Z4336 u107 107),(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4799 u76 76),Z7829,(R u1 Z41 1)⟩,⟨Z1374,(R (R (R Z5332 u26 26) u90 90) u109 109),Z1374,Z1374⟩,⟨(R u62 Z2354 62),Z6108,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3614,Z7147,Z3614,Z3614⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4939 u26 26) u90 90),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1600 u87 87),Z5429,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u116 Z2647 116),Z6380,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3854,(R Z7287 u111 111),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z748 71),(R Z5067 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u4 Z1825 4),Z5588,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2955 121),(R Z6664 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7485 u80 80),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨Z1082,(R (R (R Z5200 u26 26) u90 90) u109 109),Z1082,Z1082⟩,⟨Z2164,(R (R Z5764 u109 109) u117 117),Z2164,Z2164⟩,⟨Z3211,Z7018,Z3211,Z3211⟩,⟨(R Z4500 u117 117),Z7673,(R Z4500 u117 117),(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u8 8),(R (R Z4840 u76 76) u107 107),(R (R u4 (R Z164 u3 3) 4) u8 8),(R (R u4 (R Z164 u3 3) 4) u8 8)⟩,⟨Z1427,(R (R Z5353 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2413,(R Z6194 u28 28),Z2413,Z2413⟩,⟨Z3691,(R Z7190 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R Z540 u76 76),(R Z4982 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5471,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2735,(R Z6440 u111 111),Z2735,Z2735⟩,⟨Z3879,Z7337,Z3879,Z3879⟩⟩,⟨⟨(R u65 Z847 65),(R Z5088 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1861 116),(R (R Z5621 u107 107) u117 117),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩,⟨Z4226,(R Z7526 u28 28),Z4226,Z4226⟩⟩,⟨⟨Z1119,(R Z5239 u109 109),Z1119,Z1119⟩,⟨Z2198,(R Z5806 u107 107),Z2198,Z2198⟩,⟨Z3337,Z7059,Z3337,Z3337⟩,⟨(R Z4616 u107 107),Z7714,(R Z4616 u107 107),(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1487,(R (R Z5381 u26 26) u90 90),Z1487,Z1487⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6256 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3737,Z7221,Z3737,Z3737⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5013 u109 109),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1712,(R Z5504 u117 117),Z1712,Z1712⟩,⟨Z2825,Z6506,Z2825,Z2825⟩,⟨(R Z3998 u76 76),(R (R Z7413 u28 28) u80 80),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5148 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1945 38),Z5666,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z3059 121),Z6924,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z7578 u28 28),(R (R (R Z4284 u26 26) u90 90) u109 109),(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5277 u107 107) u109 109),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2251,(R (R Z5834 u109 109) u117 117),Z2251,Z2251⟩,⟨Z3417,Z7082,Z3417,Z3417⟩,⟨(R Z4739 u76 76),(R Z7748 u28 28),(R Z4739 u76 76),(R Z4739 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R Z7800 u111 111),(R u65 Z29 65)⟩,⟨Z1341,(R (R Z5317 u26 26) u90 90),Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u107 107),Z6056,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3534,Z7121,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z418 65),(R Z4908 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u23 Z1564 23),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u116 Z2602 116),(R Z6348 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3801,Z7261,Z3801,Z3801⟩⟩,⟨⟨Z686,Z5040,Z686,Z686⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5560 u109 109),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u57 Z2940 57),Z6586,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4074,(R Z7461 u80 80),Z4074,Z4074⟩⟩,⟨⟨(R u23 Z1027 23),(R Z5177 u84 84),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u57 Z2086 57),(R Z5698 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3191 62),Z6978,(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R Z4392 u109 109),(R Z7627 u111 111),(R Z4392 u109 109),(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4812 u76 76),(R Z7843 u111 111),(R u65 Z67 65)⟩,⟨Z1379,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1379,Z1379⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6130 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3619,Z7153,Z3619,Z3619⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4944 u26 26) u90 90) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1605 u87 87),Z5444,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2665,Z6404,Z2665,Z2665⟩,⟨Z3861,(R (R Z7297 u28 28) u80 80),Z3861,Z3861⟩⟩,⟨⟨Z774,(R (R (R Z5074 u26 26) u84 84) u90 90),Z774,Z774⟩,⟨(R u4 Z1833 4),Z5592,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2959 121),Z6698,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7497,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R Z1101 u30 30),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2171,Z5773,Z2171,Z2171⟩,⟨(R Z3234 u64 64),(R Z7043 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,⟨(R Z4554 u107 107),(R Z7689 u28 28),(R Z4554 u107 107),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4845 u76 76) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5357 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2459,Z6206,Z2459,Z2459⟩,⟨Z3708,(R Z7197 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R Z545 u107 107),Z4989,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1663 1),(R Z5476 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2744,Z6460,Z2744,Z2744⟩,⟨Z3883,(R Z7357 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u65 Z854 65),(R Z5097 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5626 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3022 57),(R Z6898 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4252,Z7532,Z4252,Z4252⟩⟩,⟨⟨Z1125,(R Z5243 u117 117),Z1125,Z1125⟩,⟨Z2210,(R Z5816 u107 107),Z2210,Z2210⟩,⟨Z3352,Z7064,Z3352,Z3352⟩,⟨(R (R Z4634 u109 109) u117 117),(R Z7734 u28 28),(R (R Z4634 u109 109) u117 117),(R (R Z4634 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1498,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1498,Z1498⟩,⟨(R u121 Z2535 121),Z6276,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R Z7228 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z631,Z5019,Z631,Z631⟩,⟨Z1726,(R Z5523 u107 107),Z1726,Z1726⟩,⟨(R u120 Z2857 120),Z6518,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R Z7420 u80 80) u111 111),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R u23 Z924 23),(R Z5155 u84 84),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u71 Z2010 71),(R Z5673 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6932 u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4292 u26 26) u90 90),(R Z7588 u28 28),(R (R Z4292 u26 26) u90 90),(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨(R u23 Z1187 23),(R Z5285 u109 109),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨Z2255,Z5845,Z2255,Z2255⟩,⟨Z3427,Z7088,Z3427,Z3427⟩,⟨(R Z4745 u76 76),(R Z7753 u28 28),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31766 ok31766)
