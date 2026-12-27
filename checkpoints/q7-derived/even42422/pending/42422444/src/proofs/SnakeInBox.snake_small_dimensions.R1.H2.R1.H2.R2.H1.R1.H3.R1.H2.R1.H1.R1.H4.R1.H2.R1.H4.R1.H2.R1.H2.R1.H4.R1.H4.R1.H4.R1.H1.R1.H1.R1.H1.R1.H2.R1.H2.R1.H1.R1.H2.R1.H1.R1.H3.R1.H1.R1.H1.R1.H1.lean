import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34651 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618266635) (lf 7010456383720266088468) (lf 90117)) (node (lf 59926403964941) (lf 14227767354) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231113) (lf 126450682773556) (lf 5302231113) (lf 5302231113)) (node (lf 2023651) (lf 1130494776001740822) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 136347495137291) (lf 8560262110191096102934) (lf 80999653353768227677749252)) (node (lf 1387172460461588500) (lf 94565113888796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564368585) (lf 8486457137089800208438) (lf 14564368585) (lf 14564368585)) (node (lf 17249018081) (lf 1130525563669954602) (lf 17249018081) (lf 17249018081))) (node (node (lf 14228299922) (lf 116557561364538) (lf 8781442903887011250214) (lf 14228299922)) (node (lf 106115691421881) (lf 136347898544156) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564909216) (lf 8265096213702441074752) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309863) (lf 792716001010696200) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 136348771008632) (lf 8781623067663315697738) (lf 2886000675)) (node (lf 5973286981) (lf 123152416636968) (lf 5973286981) (lf 5973286981)) (node (lf 59930564976683) (lf 1035951068054077536) (lf 59930564976683) (lf 59930564976683)) (node (lf 3227993) (lf 122052099489800) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1204359) (lf 475147) (lf 6493992585651732906004) (lf 1204359)) (node (lf 130304007577765) (lf 112163608428616) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 954875276826345524) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 1130500273828397082) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 126453166161960) (lf 7969849208440028119066) (lf 1187975)) (node (lf 100617327796375) (lf 1008906378532012060) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844702937114) (lf 954868679756480570) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3547567) (lf 138004682702958) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1035933476740448320) (lf 8781559997477323096102) (lf 50031738724379)) (node (lf 9445602264933595480224) (lf 123151745187880) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906709669) (lf 9150503904843137646664) (lf 15906709669) (lf 15906709669)) (node (lf 3424565) (lf 972865486348091400) (lf 3424565) (lf 3424565))) (node (node (lf 29139809902597) (lf 11543085096) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829979607107) (lf 819749697295401004) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941709) (lf 81371712356360) (lf 1941709) (lf 1941709)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 15436144742) (lf 7969786154746709934100) (lf 4630618117)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 1117015860944044084) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303956054201) (lf 1130511269347491872) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 139273) (lf 105557411659787) (lf 1044923081460072480) (lf 139273)) (node (lf 32439015923739) (lf 981890277923356700) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1035940071326974010) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 1130534362850115672) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635340) (lf 1117004865827602443) (lf 1044936280431722544) (lf 1279039888305635340)) (node (lf 42336097181763) (lf 119852807700520) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407277777123) (lf 981896876067078220) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309887) (lf 882796790993436680) (lf 3309887) (lf 3309887))) (node (node (lf 1035927981061849222) (lf 105564659515436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8486421102795223040044) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902862) (lf 138004279394312) (lf 16040902862) (lf 16040902862)) (node (lf 3457393) (lf 7969687071156861091852) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188989886728896521) (lf 3892543499) (lf 1044916484390305812) (lf 1188989886728896521)) (node (lf 12886352044) (lf 16643981418) (lf 12886352044) (lf 12886352044)) (node (lf 14967005335) (lf 8043645207327418089526) (lf 14967005335) (lf 14967005335)) (node (lf 2056381) (lf 101166210785318) (lf 2056381) (lf 2056381))) (node (node (lf 14161191059) (lf 900819990092513334) (lf 8781442902787499622436) (lf 14161191059)) (node (lf 11732417495893935570990) (lf 981901273039798300) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 6510338137) (lf 123152416636986) (lf 6510338137) (lf 6510338137)) (node (lf 3375389) (lf 693635708220506120) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293661) (lf 119855223881739) (lf 118759604551750) (lf 53330676293661)) (node (lf 13758931077) (lf 954875276826345512) (lf 13758931077) (lf 13758931077)) (node (lf 66527500755017) (lf 1008922871877861460) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162443) (lf 107764488110088) (lf 3162443) (lf 3162443))) (node (node (lf 58827831877675) (lf 15435874356) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097415308) (lf 100059450884148) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657385143260479536) (lf 1130525561656688652) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3219847) (lf 8560054939110678544396) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 229387) (lf 7969687075554907602964) (lf 155659)) (node (lf 11068532859376786292748) (lf 868410) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 630857) (lf 900825483422728244) (lf 630857) (lf 630857)) (node (lf 2056403) (lf 138001058545686) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017453136196747268) (lf 9329164316) (lf 7010483408616565243930) (lf 81000834017453136196747268)) (node (lf 34638307581975) (lf 112155286732828) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 8265123229802647207990) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 138000521019440) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 7114014731) (lf 909828290939273254) (lf 1237015)) (node (lf 141300197744825) (lf 981879282806915112) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024067) (lf 954868682575216704) (lf 6913024067) (lf 6913024067)) (node (lf 3244331) (lf 82468069883912) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 12214255644) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 136347495776296) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133265261609034) (lf 1117019159881777254) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 999917870841004040) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 13422878792) (lf 6494001592850987663380) (lf 1335435)) (node (lf 130303739076749) (lf 13422641224) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 1117004865827602484) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 1130511268944838682) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 8456044555) (lf 8781695098869074690074) (lf 1695883)) (node (lf 9076653869361651925142) (lf 100064014286876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 105560230330426) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 1130525565012131902) (lf 3227913) (lf 3227913))) (node (node (lf 10404369013426366930954) (lf 1116998270033264704) (lf 8560081977201117233194) (lf 10404369013426366930954)) (node (lf 5033730115) (lf 100059450884136) (lf 5033730115) (lf 5033730115)) (node (lf 129757943185572) (lf 8265123239698251857992) (lf 129757943185572) (lf 129757943185572)) (node (lf 3359031) (lf 765702099425329160) (lf 3359031) (lf 3359031))) (node (node (lf 94569074278532) (lf 12885426216) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 94565114003500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 137999044263944) (lf 7449960551) (lf 7449960551)) (node (lf 3457383) (lf 7969660049559096819724) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 1138794) (lf 101165002440724) (lf 11074117765)) (node (lf 7449600047) (lf 123159932829786) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 136347898544180) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315055288) (lf 1130534359092019232) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805715085) (lf 119856096297012) (lf 7969741127546529169444) (lf 10805715085)) (node (lf 11585104749883086422042) (lf 1116998268757737500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576312652513886286) (lf 981901273039798330) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3178773) (lf 693631310173929480) (lf 3178773) (lf 3178773))) (node (node (lf 10805829783) (lf 116555346771979) (lf 8560145030894435418160) (lf 10805829783)) (node (lf 11953832472922519257092) (lf 136347495383080) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143526567) (lf 9150593979034708475980) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440961) (lf 1044926379994693640) (lf 3440961) (lf 3440961))) (node (node (lf 22542605918217) (lf 119858310889516) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315496973) (lf 954857686116761644) (lf 7315496973) (lf 7315496973)) (node (lf 16040902862) (lf 1130484879725854732) (lf 16040902862) (lf 16040902862)) (node (lf 3424627) (lf 7010483400919983849484) (lf 3424627) (lf 3424627)))) (node (node (node (lf 352267) (lf 109960491499548) (lf 8781695095570539806740) (lf 352267)) (node (lf 3691421747) (lf 3892641820) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621060246) (lf 864791192469504054) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1941725) (lf 137999849930790) (lf 1941725) (lf 1941725))) (node (node (lf 12013756563) (lf 1008906381418037302) (lf 972867685371658276) (lf 12013756563)) (node (lf 105565935550622) (lf 116556688949276) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457315872) (lf 126452293746746) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490077) (lf 792714901499052040) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207516209168) (lf 123152416636939) (lf 1044946176573243466) (lf 10625756967207516209168)) (node (lf 1468216364308684866) (lf 1117004865827602472) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8121032745) (lf 1035944470984310868) (lf 8121032745) (lf 8121032745)) (node (lf 3375437) (lf 127555697704968) (lf 3375437) (lf 3375437))) (node (node (lf 90068884478223274941366282) (lf 12214288438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 778319) (lf 954863182198259764) (lf 778319) (lf 778319)) (node (lf 958515) (lf 1130493676355878932) (lf 958515) (lf 958515)) (node (lf 3441021) (lf 101164465569804) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 1138728) (lf 828750302298767380) (lf 548899)) (node (lf 97318390292621) (lf 112163071557696) (lf 97318390292621) (lf 97318390292621)) (node (lf 598033) (lf 1008911876090232884) (lf 598033) (lf 598033)) (node (lf 1728691) (lf 1130514567211335702) (lf 1728691) (lf 1728691))) (node (node (lf 918813498284261508) (lf 9328558120) (lf 7969714100451206758426) (lf 918813498284261508)) (node (lf 11437512784544503578662) (lf 136347495333916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 8486511180285328752694) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 1130531061630828592) (lf 3252619) (lf 3252619))) (node (node (lf 152835740327954) (lf 8456192011) (lf 1071957877524906022) (lf 152835740327954)) (node (lf 106115557171361) (lf 1116987273641295912) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859747) (lf 981890280339488832) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 855768595756695560) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 13690830876) (lf 12013854883) (lf 12013854883)) (node (lf 15570903236) (lf 900814488306352172) (lf 15570903236) (lf 15570903236)) (node (lf 109412288176132714901618730) (lf 137998776573974) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3162463) (lf 5534689831825006821388) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7158066364012550996100) (lf 14227767307) (lf 8560036929110215540756) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 119860458373196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 1035944469373550644) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1130531060154433562) (lf 16577781943) (lf 16577781943))) (node (node (lf 927828394321723526) (lf 94567328596012) (lf 828755800662294560) (lf 927828394321723526)) (node (lf 136902151184567) (lf 123151745237020) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224362949183415074970) (lf 954873077803057210) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 1130534361507938372) (lf 3178765) (lf 3178765))) (node (node (lf 119857371897994) (lf 918844284475113544) (lf 1071957877793341482) (lf 119857371897994)) (node (lf 6644359235) (lf 1008906378532012072) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1008916276150272072) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 90164651393032) (lf 3359035) (lf 3359035))) (node (node (lf 10846928735012546469922) (lf 14630469672) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8043708269824413548682) (lf 8265042159511796252716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 138000118136840) (lf 8523735143) (lf 8523735143)) (node (lf 3441003) (lf 6051225687487578062860) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 1032203) (lf 1044936278552674324) (lf 13221798021)) (node (lf 35737416605737) (lf 14630764634) (lf 35737416605737) (lf 35737416605737)) (node (lf 972894631594852500) (lf 981884780365168694) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007723) (lf 138001058660388) (lf 1007723) (lf 1007723))) (node (node (lf 1543675923) (lf 136348502523956) (lf 7969759141945038684196) (lf 1543675923)) (node (lf 35738356244535) (lf 1008916274136809500) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 1117009263874179130) (lf 15101321435) (lf 15101321435)) (node (lf 3227927) (lf 765688905285599240) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1117009265149542484) (lf 8781695110963702595632) (lf 12819095707)) (node (lf 13758931139) (lf 1035933474257109032) (lf 13758931139) (lf 13758931139)) (node (lf 1071984270166999206) (lf 1117004865827848268) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178821) (lf 93463186325512) (lf 3178821) (lf 3178821))) (node (node (lf 57727112241161) (lf 12214255668) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 9150566939844758159404) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976881) (lf 1130493675819008012) (lf 7449976881) (lf 7449976881)) (node (lf 3375481) (lf 7969714092754625363980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1400971) (lf 116557561364508) (lf 747680006213517334) (lf 1400971)) (node (lf 3959840787) (lf 123151745089564) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 900819989488533558) (lf 1777753) (lf 1777753)) (node (lf 69826975227999) (lf 1130534359494672422) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 46731190509587) (lf 1116992772475125814) (lf 828755801064947750) (lf 46731190509587)) (node (lf 12819284126) (lf 119855223881756) (lf 12819284126) (lf 12819284126)) (node (lf 123710025179297) (lf 8265042170506912530496) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 81368558239752) (lf 3277089) (lf 3277089))) (node (node (lf 123158188531870) (lf 126453166194790) (lf 1044939574134489150) (lf 123158188531870)) (node (lf 1646665) (lf 116555346772008) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1008926170412744794) (lf 15638257865) (lf 15638257865)) (node (lf 3244369) (lf 972881979022753800) (lf 3244369) (lf 3244369))) (node (node (lf 11544125578) (lf 116560447045686) (lf 11544125578) (lf 11544125578)) (node (lf 7449731147) (lf 1116992771199516724) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 101165002874900) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 972854491232124940) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 425995) (lf 7453205263087864905748) (lf 1204357)) (node (lf 103915460059277) (lf 126456722931776) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933395) (lf 918844280247222324) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 1130493676758532122) (lf 958517) (lf 958517))) (node (node (lf 385041) (lf 105562176487464) (lf 792718201510559770) (lf 385041)) (node (lf 105015777091751) (lf 900819985864507420) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 100064014712886) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 138001461477438) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 981890281211904064) (lf 909818389160575014) (lf 819742003734659206)) (node (lf 141300197695649) (lf 109955995041832) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638225093) (lf 1116998268758081600) (lf 15638225093) (lf 15638225093)) (node (lf 3260721) (lf 792721498568917000) (lf 3260721) (lf 3260721))) (node (node (lf 8338730055520019054755) (lf 15435874332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829174317131) (lf 94566456131628) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742765) (lf 16845283398) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 14630871130) (lf 8560054943508725055508) (lf 2483101701)) (node (lf 3288719399) (lf 136353133035596) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 119853881704500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988264583272) (lf 1130496975696117792) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 94566456066059) (lf 882806692772347936) (lf 3288473613)) (node (lf 16644513974) (lf 8456192028) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 109959619084346) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 138004279394374) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236557) (lf 109960223506504) (lf 855785096081817648) (lf 18143888236557)) (node (lf 14161584323) (lf 105557411708968) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 1117002667207360584) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506491) (lf 765703198936973320) (lf 3506491) (lf 3506491))) (node (node (lf 10847144912193109418018) (lf 16643981352) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 981897982089117834) (lf 900814491930394668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523735087) (lf 16844898312) (lf 8523735087) (lf 8523735087)) (node (lf 3285391) (lf 7010456379322219577356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188972292932182020) (lf 94567328481308) (lf 882786895523250196) (lf 1188972292932182020)) (node (lf 4362477585) (lf 15033417824) (lf 4362477585) (lf 4362477585)) (node (lf 14564352151) (lf 1116992771199549494) (lf 14564352151) (lf 14564352151)) (node (lf 208915397509228) (lf 1130525563267301412) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 5570256915) (lf 9329164340) (lf 792723699068698660) (lf 5570256915)) (node (lf 69823350956079) (lf 1035940071326973980) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967070927) (lf 119853881704506) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 76970511663112) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 119853881704459) (lf 1071961177267748926) (lf 14966841503)) (node (lf 14295834821) (lf 954873077803057192) (lf 14295834821) (lf 14295834821)) (node (lf 1908841) (lf 981901274113589332) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 972874282441244680) (lf 3227975) (lf 3227975))) (node (node (lf 57727649128457) (lf 13690830900) (lf 57727649128457) (lf 57727649128457)) (node (lf 990904631520952460) (lf 1035922479409578028) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 893033) (lf 138001058463756) (lf 893033) (lf 893033)) (node (lf 3473785) (lf 828753600296828940) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42333143965709) (lf 123154631229468) (lf 101165136658454) (lf 42333143965709)) (node (lf 29140480991253) (lf 8456044572) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 918834386655871030) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 1130507971483648042) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801122309) (lf 105562444922938) (lf 792724798580326438) (lf 46732801122309)) (node (lf 175926223028256) (lf 123153758814236) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564942040) (lf 8265060184905422045248) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227941) (lf 1044916484389896200) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 136347495776267) (lf 1071967769371164742) (lf 1335331)) (node (lf 7047028807) (lf 119853881704488) (lf 7047028807) (lf 7047028807)) (node (lf 61030211084387) (lf 1117012562409242714) (lf 61030211084387) (lf 61030211084387)) (node (lf 3424597) (lf 999906875724562440) (lf 3424597) (lf 3424597))) (node (node (lf 26941055131685) (lf 12214845494) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 112155286782004) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 1130534358286712852) (lf 811059) (lf 811059)) (node (lf 3506559) (lf 6051225691885624573972) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 112159246352395) (lf 7231817312605183361044) (lf 155653)) (node (lf 26941055082509) (lf 14630469690) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510207049) (lf 7114014772) (lf 6510207049) (lf 6510207049)) (node (lf 2023635) (lf 1130496975025029142) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 136348770959388) (lf 6051252716781923729434) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 100059182432284) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 954863183674900534) (lf 16711885013) (lf 16711885013)) (node (lf 17249018049) (lf 1130534359763107882) (lf 17249018049) (lf 17249018049))) (node (node (lf 116558232961156) (lf 119852807700491) (lf 855785095410728998) (lf 116558232961156)) (node (lf 106115691421873) (lf 94561490010152) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214430691488) (lf 8486457142587358347328) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3457321) (lf 101165136265224) (lf 3457321) (lf 3457321))) (node (node (lf 3422904355) (lf 327708) (lf 8781695132953935151192) (lf 3422904355)) (node (lf 7047028805) (lf 1117015860944044072) (lf 7047028805) (lf 7047028805)) (node (lf 61030076801067) (lf 123153758896224) (lf 61030076801067) (lf 61030076801067)) (node (lf 3277145) (lf 127550328717320) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335431) (lf 1138746) (lf 738671707447132180) (lf 1335431)) (node (lf 103915728511117) (lf 116561655005256) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 981896874993221684) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 101165405528090) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 9329000488) (lf 882790194058133530) (lf 1302673)) (node (lf 105015642742935) (lf 1035927976698888220) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388194831515674) (lf 981890277923356730) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 1130511271360757822) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 105560230330379) (lf 8560262118987189125158) (lf 50031738707987)) (node (lf 9445602263833815416992) (lf 126450682724392) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15637979301) (lf 918844283602698312) (lf 15637979301) (lf 15637979301)) (node (lf 3473717) (lf 1044923081459761160) (lf 3473717) (lf 3473717))) (node (node (lf 10773096719422698307588) (lf 426024) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99739700883462732043010058) (lf 864785690750566444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 81372115009544) (lf 1941677) (lf 1941677)) (node (lf 3539297) (lf 7231790286609372577804) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 8560081965106489327636) (lf 2483200005)) (node (lf 7449468971) (lf 14227947604) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 123153758814260) (lf 119311307530389) (lf 119311307530389)) (node (lf 136904835801273) (lf 137999447277600) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288604689) (lf 109960223064116) (lf 6494001601647080685604) (lf 3288604689)) (node (lf 11585104751532957909034) (lf 1008911876090232860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701903) (lf 112157300195386) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260687) (lf 1130534363252768862) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 981901276059746388) (lf 1071957878195994672) (lf 1279038238836817932)) (node (lf 46734143692867) (lf 123151745237032) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726957799) (lf 9150566957436944203852) (lf 135805726957799) (lf 135805726957799)) (node (lf 3350935) (lf 91264163037192) (lf 3350935) (lf 3350935))) (node (node (lf 126456052375686) (lf 109962706092076) (lf 126456052375686) (lf 126456052375686)) (node (lf 59928551710733) (lf 918828889097732140) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958118) (lf 138004682096648) (lf 1958118) (lf 1958118)) (node (lf 3482023) (lf 6051252709085342334988) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 105557411463179) (lf 7969903248337021779988) (lf 1138699)) (node (lf 11879678096) (lf 1032298) (lf 11879678096) (lf 11879678096)) (node (lf 16577716375) (lf 8265006136212335362102) (lf 16577716375) (lf 16577716375)) (node (lf 2105581) (lf 101166210834470) (lf 2105581) (lf 2105581))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 855785095276511268) (lf 10403111059)) (node (lf 11732696719620923932718) (lf 1035944469373550620) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 53332690018337) (lf 1117015860944044090) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 720657306387382280) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293649) (lf 119856096591962) (lf 122058139484230) (lf 53330676293649)) (node (lf 14295801989) (lf 981896874993221672) (lf 14295801989) (lf 14295801989)) (node (lf 66527500754985) (lf 9150593983432754987092) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195211) (lf 12348604424) (lf 3195211) (lf 3195211))) (node (node (lf 58827831894059) (lf 868404) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 864791188308672564) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 1130534357749841932) (lf 974965) (lf 974965)) (node (lf 3375485) (lf 7969786150348663422988) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 1138716) (lf 6051252713483388846100) (lf 548875)) (node (lf 11068532857727317475340) (lf 16643981370) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 794701) (lf 918839882200645684) (lf 794701) (lf 794701)) (node (lf 2056371) (lf 1130507970141470742) (lf 2056371) (lf 2056371))) (node (node (lf 112711552868493) (lf 94560953106443) (lf 7231844337501482516506) (lf 112711552868493)) (node (lf 65425170161703) (lf 116553870114844) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493385) (lf 981884781439172662) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 1130514568956166192) (lf 3195139) (lf 3195139))) (node (node (lf 152835740327954) (lf 9329000506) (lf 972878685722574886) (lf 152835740327954)) (node (lf 106115691323553) (lf 1008900880973791272) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 8265123235300205346880) (lf 6913024035) (lf 6913024035)) (node (lf 3260715) (lf 1044917583901540360) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 475164) (lf 12013838499) (lf 12013838499)) (node (lf 5973286921) (lf 8456585256) (lf 5973286921) (lf 5973286921)) (node (lf 109412288176133265261609002) (lf 136347898544234) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473755) (lf 1044953867785797640) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 13422911560) (lf 828753600833699860) (lf 1335443)) (node (lf 6936768500368374268044) (lf 136352864600136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 112158642372660) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 137999044624410) (lf 2040055) (lf 2040055))) (node (node (lf 1302663) (lf 9329164328) (lf 738678304516898848) (lf 1302663)) (node (lf 9076626847213796245654) (lf 112155286781980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675210) (lf 1116998268757737530) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 1130534361105285182) (lf 3260681) (lf 3260681))) (node (node (lf 10404369013426299748362) (lf 105562176995392) (lf 855785095679164458) (lf 10404369013426299748362)) (node (lf 6644342851) (lf 900819985864507432) (lf 6644342851) (lf 6644342851)) (node (lf 127558517031076) (lf 981894678385999944) (lf 127558517031076) (lf 127558517031076)) (node (lf 3408183) (lf 792723697592205320) (lf 3408183) (lf 3408183))) (node (node (lf 30239321546787) (lf 13422362664) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416455883) (lf 94566456180780) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735147) (lf 137999446966280) (lf 8523735147) (lf 8523735147)) (node (lf 3539303) (lf 8191020978444014092300) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221601413) (lf 16644104312) (lf 909828289731313684) (lf 13221601413)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 864791188308705334) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531562716496056) (lf 1130494776941264932) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11879456909) (lf 126453166161972) (lf 8560036937906308562980) (lf 11879456909)) (node (lf 12953559213) (lf 105561572507676) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357932669026382) (lf 1008922871206674490) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3195157) (lf 720652908340805640) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 116557561544788) (lf 972874282441424944) (lf 12819112095)) (node (lf 11953868503918762827780) (lf 8456192040) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 135805726941351) (lf 1008918475173527628) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506497) (lf 1071947978161569800) (lf 3506497) (lf 3506497))) (node (node (lf 57727112241189) (lf 123156845821996) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124496039062568972) (lf 954857687458938924) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040902862) (lf 1130485979237498892) (lf 16040902862) (lf 16040902862)) (node (lf 3473779) (lf 7231844329804901122060) (lf 3473779) (lf 3473779)))) (node (node (node (lf 614411) (lf 112155286536203) (lf 828747003898052630) (lf 614411)) (node (lf 3959857203) (lf 109955994943516) (lf 3959857203) (lf 3959857203)) (node (lf 135254427451542) (lf 7527172402059630149686) (lf 135254427451542) (lf 135254427451542)) (node (lf 1941693) (lf 1130514568285077542) (lf 1941693) (lf 1941693))) (node (node (lf 14161240211) (lf 1035927978913873974) (lf 8560262117887677497380) (lf 14161240211)) (node (lf 12886466742) (lf 1008926169741606940) (lf 12886466742) (lf 12886466742)) (node (lf 123710025212121) (lf 8456585274) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522845) (lf 101165002031112) (lf 3522845) (lf 3522845))) (node (node (lf 1297089473536073744) (lf 123154631311456) (lf 1044953873154637912) (lf 1297089473536073744)) (node (lf 12027736546106405347394) (lf 981901273039798312) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7047028777) (lf 116556689129556) (lf 7047028777) (lf 7047028777)) (node (lf 3457357) (lf 130854232637448) (lf 3457357) (lf 3457357))) (node (node (lf 90068884532267570048622602) (lf 105565330604086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 909391) (lf 981884780365135924) (lf 909391) (lf 909391)) (node (lf 1007735) (lf 1130494775867523092) (lf 1007735) (lf 1007735)) (node (lf 3473789) (lf 909828289194442764) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 9518817198302440800260) (lf 11543085067) (lf 7010483405318030360596) (lf 9518817198302440800260)) (node (lf 130304007577771) (lf 116561118134336) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644405983100600336) (lf 1035933474257109044) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1126035161941164210) (lf 1130525562327777302) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7527046280383705464964) (lf 100064618266664) (lf 828753601236353050) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 8456142876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 1008906379203444790) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260675) (lf 1130534360165761072) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 9329164346) (lf 855775193363628070) (lf 100615985488019)) (node (lf 106115557105825) (lf 94566456066088) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 8486511185782886891584) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 84667093172232) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 14227767324) (lf 15235080355) (lf 15235080355)) (node (lf 127557845983428) (lf 918828887084269612) (lf 127557845983428) (lf 127557845983428)) (node (lf 1941613) (lf 137999045009434) (lf 1941613) (lf 1941613)) (node (lf 3211615) (lf 5682263784414951669772) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1089541) (lf 14228217940) (lf 6494019607249497178132) (lf 1089541)) (node (lf 8707709974640019669132) (lf 123158993305676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369429) (lf 116555346772020) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023607) (lf 1130534358689366042) (lf 2023607) (lf 2023607))) (node (node (lf 1187857) (lf 1035922481624170540) (lf 828759099197227040) (lf 1187857)) (node (lf 12886417590) (lf 126450682773532) (lf 12886417590) (lf 12886417590)) (node (lf 15101305051) (lf 981894675969933370) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 138002265882694) (lf 3195149) (lf 3195149))) (node (node (lf 119857170497674) (lf 1035937874518523976) (lf 8781505956480817807402) (lf 119857170497674)) (node (lf 5570650179) (lf 1035927976698888232) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616135) (lf 1035937872572366920) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391803) (lf 972867685371379720) (lf 3391803) (lf 3391803))) (node (node (lf 10847144907794660253730) (lf 15033172008) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 927853687049044106) (lf 8486403088396713525292) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927759) (lf 138000520839176) (lf 7449927759) (lf 7449927759)) (node (lf 3457387) (lf 6125012663782550487052) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 1138814) (lf 1071957876316946452) (lf 1237127)) (node (lf 3288703017) (lf 126458870415456) (lf 3288703017) (lf 3288703017)) (node (lf 990909030104334484) (lf 1008906378532044854) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007707) (lf 1130507971080994852) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 136347495333899) (lf 8560054952304818077732) (lf 1812111379)) (node (lf 69823350956091) (lf 1035937872303685660) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 116556688949306) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 792710503452475400) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 116556688949259) (lf 104465953243198) (lf 14966579355)) (node (lf 14295802051) (lf 105560230330408) (lf 14295802051) (lf 14295802051)) (node (lf 1108013067185963174) (lf 112158642618444) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3195205) (lf 101166881308680) (lf 3195205) (lf 3195205))) (node (node (lf 26940786647049) (lf 475188) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 1008900881645305900) (lf 121509793800333) (lf 121509793800333)) (node (lf 909417) (lf 1130494775330652172) (lf 909417) (lf 909417)) (node (lf 3408249) (lf 6493992581253686394892) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1663115) (lf 119852807454731) (lf 828755799991205910) (lf 1663115)) (node (lf 12282388643) (lf 126450682626076) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 7822338321638029361206) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975227967) (lf 1130500274902138922) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 46732801122323) (lf 100064618856502) (lf 765703200816054310) (lf 46732801122323)) (node (lf 1581121) (lf 1035951066443415580) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 9150485886046581620800) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326241) (lf 909808493555515400) (lf 3326241) (lf 3326241))) (node (node (lf 1008911880453079184) (lf 1117019160754192486) (lf 8560262132181328658494) (lf 1008911880453079184)) (node (lf 4899528773) (lf 1117009263874179112) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 1008926171754922074) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342673) (lf 1071961172301299720) (lf 3342673) (lf 3342673))) (node (node (lf 94569476931722) (lf 119858981978166) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 100064014286900) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 1130507970007253012) (lf 1007699) (lf 1007699)) (node (lf 3383707) (lf 8560262104693537964044) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 1138740) (lf 7969714097152671875092) (lf 1335429)) (node (lf 130303739125901) (lf 12885770304) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107586627) (lf 1008916274136809524) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 1130494776270176282) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 105562444922920) (lf 101165405093914) (lf 647215)) (node (lf 105015777091735) (lf 918834384642424860) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1116992771602710582) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 16845832262) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 1008911878707740736) (lf 972868784883286054) (lf 1269787)) (node (lf 141300197630113) (lf 112155286732840) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638225061) (lf 105561572851776) (lf 15638225061) (lf 15638225061)) (node (lf 3309873) (lf 101165807435784) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 868380) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 7379517379178834346028) (lf 50032947060803) (lf 50032947060803)) (node (lf 893005) (lf 138002266234954) (lf 893005) (lf 893005)) (node (lf 3342687) (lf 6272559594774731063308) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630585349) (lf 15033491552) (lf 828759098391920660) (lf 4630585349)) (node (lf 4228259887) (lf 13691240524) (lf 4228259887) (lf 4228259887)) (node (lf 102762974708232082422267924) (lf 1117012562409111604) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264583256) (lf 1130500274231050272) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 139277) (lf 100064886702132) (lf 101165807747104) (lf 139277)) (node (lf 136352328261814) (lf 900825483422728220) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 954875276826345530) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 138004682096710) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 1035940073810214988) (lf 882806693846089776) (lf 15944730714125)) (node (lf 15235326147) (lf 109955995090984) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 954875278302806092) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522875) (lf 792724797103849480) (lf 3522875) (lf 3522875))) (node (node (lf 127005875298467) (lf 1032232) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 138002265882632) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375473) (lf 7231817308207136849932) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188989885118226436) (lf 9328558108) (lf 7453367392674450538516) (lf 1188989885118226436)) (node (lf 91880723694654925561987088) (lf 15435907174) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577716441) (lf 100064014319670) (lf 16577716441) (lf 16577716441)) (node (lf 2105595) (lf 1130534359360454692) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 100064886734902) (lf 7453277329477995986980) (lf 10134659219)) (node (lf 34638576148527) (lf 112157300195356) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070879) (lf 1117012562409111610) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 972854491231649800) (lf 3195163) (lf 3195163))) (node (node (lf 8191210140627843104918) (lf 119856096428122) (lf 107764488126532) (lf 8191210140627843104918)) (node (lf 13490495621) (lf 1035937872303685672) (lf 13490495621) (lf 13490495621)) (node (lf 8121032807) (lf 9150566961834990714964) (lf 8121032807) (lf 8121032807)) (node (lf 3260743) (lf 1044931877552914440) (lf 3260743) (lf 3260743))) (node (node (lf 10920940892388331929636) (lf 14227767348) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062962225558880396) (lf 9150620983040286703660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315726385) (lf 1130507969470382092) (lf 7315726385) (lf 7315726385)) (node (lf 3506553) (lf 747674508655378444) (lf 3506553) (lf 3506553)))) (node (node (node (lf 24740957888517) (lf 7113768971) (lf 1044936278686892054) (lf 24740957888517)) (node (lf 1387172460461703204) (lf 819749693805658140) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549291054346960968) (lf 918834387998048310) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 14093884496544902529086) (lf 1130511270018580522) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981046450943836164) (lf 112155286781963) (lf 7453277330577507614758) (lf 10182981046450943836164)) (node (lf 1441187619047604256) (lf 126450951569436) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714764448) (lf 918839884214009920) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162407) (lf 1071938082556772360) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 136348770959466) (lf 1044953867785797702) (lf 2617548835)) (node (lf 4899528713) (lf 1117012562409111592) (lf 4899528713) (lf 4899528713)) (node (lf 61030211084363) (lf 119855224012890) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490133) (lf 1044942872669356040) (lf 3490133) (lf 3490133))) (node (node (lf 26941055131661) (lf 12885426234) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 116553870164020) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 1130488178931875862) (lf 679987) (lf 679987)) (node (lf 3539327) (lf 6125012668180596998164) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 123154362793995) (lf 693635711173345300) (lf 286725)) (node (lf 11068262641749675245580) (lf 15033172026) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647241) (lf 136347495383092) (lf 647241) (lf 647241)) (node (lf 2023603) (lf 1130500273559961622) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 9060728860) (lf 6125039693076896153626) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 3892740124) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272265) (lf 9150539923744552026166) (lf 15101272265) (lf 15101272265)) (node (lf 17248821441) (lf 138001058758704) (lf 17248821441) (lf 17248821441))) (node (node (lf 116558232961156) (lf 119856096297018) (lf 882806693175001126) (lf 116558232961156)) (node (lf 106115691389105) (lf 819749693805658152) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 954868681233039424) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 855766396733407240) (lf 3162411) (lf 3162411))) (node (node (lf 6644129827) (lf 11543085084) (lf 6644129827) (lf 6644129827)) (node (lf 4899512329) (lf 123153758814248) (lf 4899512329) (lf 4899512329)) (node (lf 61030076604459) (lf 1117015861346893920) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 130849266253832) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 12885426187) (lf 7453223277486374420500) (lf 1597575)) (node (lf 130304007577741) (lf 123158724870216) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1008918473160097844) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 138001058578458) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695889) (lf 136348770959400) (lf 909811792090808346) (lf 1695889)) (node (lf 7010591510958326464662) (lf 100062672109596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 1008911876090232890) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 138001460543550) (lf 3178761) (lf 3178761))) (node (node (lf 10404224881745549475850) (lf 105562445267008) (lf 8781695105466144456742) (lf 10404224881745549475850)) (node (lf 1597507) (lf 136347495333928) (lf 1597507) (lf 1597507)) (node (lf 15906414757) (lf 8486457146985404858440) (lf 15906414757) (lf 15906414757)) (node (lf 3506485) (lf 1071944679626637320) (lf 3506485) (lf 3506485))) (node (node (lf 11611185315) (lf 12214255656) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 918828887084318764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 137998641561608) (lf 15906480301) (lf 15906480301)) (node (lf 3359079) (lf 666609715362562060) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630683653) (lf 1106026) (lf 8781442893991406600212) (lf 4630683653)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (node (lf 121510330785989) (lf 126452293746740) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315186392) (lf 1130514567882424352) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 270353) (lf 112159514787892) (lf 828753601907441700) (lf 270353)) (node (lf 11585104751532957909018) (lf 1035933474257109020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451407) (lf 1117004865827602490) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 1130534363923857512) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 1008922873824018516) (lf 855780690921766960) (lf 1279039888305586188)) (node (lf 46734412161093) (lf 126450682773544) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 981896877409255500) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375425) (lf 909818389160312840) (lf 3375425) (lf 3375425))) (node (node (lf 1035927981061849222) (lf 112161729380396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315497029) (lf 9150503889449974857772) (lf 7315497029) (lf 7315497029)) (node (lf 16040902862) (lf 666609718516678668) (lf 16040902862) (lf 16040902862)) (node (lf 3359091) (lf 6125039685380314759180) (lf 3359091) (lf 3359091)))) (node (node (node (lf 106507) (lf 105562444922908) (lf 8560262109091584475156) (lf 106507)) (node (lf 12886352016) (lf 16644030584) (lf 12886352016) (lf 12886352016)) (node (lf 135254830153938) (lf 864791191127326774) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105565) (lf 138001058676774) (lf 2105565) (lf 2105565))) (node (node (lf 12013723795) (lf 981884783653765174) (lf 101166076182564) (lf 12013723795)) (node (lf 11732696719620923899950) (lf 116555346771996) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 6510338081) (lf 123153758814266) (lf 6510338081) (lf 6510338081)) (node (lf 3440925) (lf 738671705165299720) (lf 3440925) (lf 3440925))) (node (node (lf 1297071879269613584) (lf 1035951068658057312) (lf 127555697705030) (lf 1297071879269613584)) (node (lf 7822338331541218279556) (lf 1008918473160097832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273269289) (lf 1008922873220038740) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293515) (lf 111063023042568) (lf 3293515) (lf 3293515))) (node (node (lf 58827831861283) (lf 16643981364) (lf 58827831861283) (lf 58827831861283)) (node (lf 647243) (lf 900819985864507444) (lf 647243) (lf 647243)) (node (lf 958563) (lf 1130485979774369812) (lf 958563) (lf 958563)) (node (lf 3391869) (lf 8560081960708442816524) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 1105960) (lf 6125039689778361270292) (lf 286739)) (node (lf 97318390292645) (lf 1032250) (lf 97318390292645) (lf 97318390292645)) (node (lf 794697) (lf 954868679756480564) (lf 794697) (lf 794697)) (node (lf 1859795) (lf 1130511268676403222) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 94567328481320) (lf 720660607472500762) (lf 112711552835717)) (node (lf 65425170161687) (lf 119852807651356) (lf 65425170161687) (lf 65425170161687)) (node (lf 136904298930389) (lf 9150566945342316298294) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 1130525564072607792) (lf 3219847) (lf 3219847))) (node (node (lf 18656452626) (lf 136347495383051) (lf 999900283486847014) (lf 18656452626)) (node (lf 141300197744817) (lf 1035922479140667432) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892579) (lf 981890278997311552) (lf 1892579) (lf 1892579)) (node (lf 3309867) (lf 720660604922314760) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 12885426204) (lf 15235063971) (lf 15235063971)) (node (lf 7047028745) (lf 136347898544168) (lf 7047028745) (lf 7047028745)) (node (lf 109412288176133265261412394) (lf 16845283336) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490139) (lf 1071975465952673800) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 13691314252) (lf 747678906701889556) (lf 1597587)) (node (lf 8707709976289488486564) (lf 13422805064) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 981901273039798324) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 1130514567479771162) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 94561490010123) (lf 828753601639006240) (lf 1695879)) (node (lf 9076653869361651826838) (lf 116553870163996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 105561572507706) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 138001863196740) (lf 3293449) (lf 3293449))) (node (node (lf 86871821664394) (lf 105561572507659) (lf 909828291207708714) (lf 86871821664394)) (node (lf 5033746499) (lf 918834384642424872) (lf 5033746499) (lf 5033746499)) (node (lf 129757540286628) (lf 1008916274808094792) (lf 129757540286628) (lf 129757540286628)) (node (lf 3424567) (lf 101166075904008) (lf 3424567) (lf 3424567))) (node (node (lf 30239724216359) (lf 13690830888) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221763) (lf 7527172396562072010796) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960527) (lf 137999715434504) (lf 7449960527) (lf 7449960527)) (node (lf 3359083) (lf 8559955859918876213260) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 16644137080) (lf 972878684514615316) (lf 11074183301)) (node (lf 35737416622121) (lf 14630600794) (lf 35737416622121) (lf 35737416622121)) (node (lf 990910679573217476) (lf 900819985864540214) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056315) (lf 1130496975964553252) (lf 2056315) (lf 2056315))) (node (node (lf 11879587985) (lf 7113965579) (lf 8781397866791225835556) (lf 11879587985)) (node (lf 12886450348) (lf 918844280247222300) (lf 12886450348) (lf 12886450348)) (node (lf 1576329145255452750) (lf 1035944469373550650) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3162391) (lf 738667307118723080) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 1117009264881107028) (lf 1044931877553094704) (lf 14966595743)) (node (lf 13490495683) (lf 954868679756480552) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365787996386) (lf 1035940071595622476) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3522881) (lf 792726996127137800) (lf 3522881) (lf 3522881))) (node (node (lf 26940786663433) (lf 136350985551916) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849541) (lf 8486484153190006341676) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449976937) (lf 1130488178260787212) (lf 7449976937) (lf 7449976937)) (node (lf 3506547) (lf 720652910891106316) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1155211) (lf 112159514787868) (lf 720658408449245206) (lf 1155211)) (node (lf 3959873587) (lf 112155286634524) (lf 3959873587) (lf 3959873587)) (node (lf 135254830153878) (lf 8265042165009354391606) (lf 135254830153878) (lf 135254830153878)) (node (lf 1810621) (lf 1130525563401519142) (lf 1810621) (lf 1810621))) (node (node (lf 7748434236364146507923) (lf 1035927979182309430) (lf 8781695104366632828964) (lf 7748434236364146507923)) (node (lf 12886466718) (lf 119853881704476) (lf 12886466718) (lf 12886466718)) (node (lf 123710025212065) (lf 136347898544186) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178785) (lf 855765297221763080) (lf 3178785) (lf 3178785))) (node (node (lf 105563922088080) (lf 1117015861950873696) (lf 1071975470918910040) (lf 105563922088080)) (node (lf 1468229558850879559) (lf 1008922871206674472) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 66527500509225) (lf 1117009264277127252) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490125) (lf 104458302767112) (lf 3490125) (lf 3490125))) (node (node (lf 90068884532267569981440010) (lf 109963377180726) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1008906378532012084) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 792714906532446228) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 1044936278015803404) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 11543863340) (lf 7231844334202947633172) (lf 1106053)) (node (lf 103915460059301) (lf 119859653066816) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 1116998268757737524) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 1130534358420930582) (lf 991349) (lf 991349))) (node (node (lf 918828891648401546) (lf 100064886702120) (lf 747682205236772890) (lf 918828891648401546)) (node (lf 11437512780695877238806) (lf 100059450884124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1008906380545622070) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 104465953628222) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 900825487650652224) (lf 7969849215037097885734) (lf 12282159251)) (node (lf 106115288670369) (lf 100059182432296) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 9150593972437638709312) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 738678302235164680) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 14630469660) (lf 12013887651) (lf 12013887651)) (node (lf 15571026121) (lf 1008900880973856812) (lf 15571026121) (lf 15571026121)) (node (lf 893035) (lf 137999716098084) (lf 893035) (lf 893035)) (node (lf 3244383) (lf 5903624713299868942348) (lf 3244383) (lf 3244383)))) (node (node (node (lf 872488965) (lf 14630838362) (lf 828755799856988180) (lf 872488965)) (node (lf 8707709976289488437388) (lf 126457528238156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 1117009263874179124) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 1130493677161185312) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 1116987273641295883) (lf 792721500045443104) (lf 1140957193)) (node (lf 136352328261814) (lf 7114014748) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 1008916274136809530) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 138003205521478) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 1035937874786959432) (lf 1071950177185087530) (lf 981871590588432522)) (node (lf 6644392003) (lf 100062672109608) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616103) (lf 1035937873914544200) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440955) (lf 1044925280483049480) (lf 3440955) (lf 3440955))) (node (node (lf 10847144912192706764834) (lf 15435874344) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 981897982156300426) (lf 900814490588217388) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449927727) (lf 16845832200) (lf 7449927727) (lf 7449927727)) (node (lf 3506539) (lf 6272586616372495335436) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 9328459804) (lf 7969849205141493235732) (lf 1368199)) (node (lf 4362477613) (lf 15033253984) (lf 4362477613) (lf 4362477613)) (node (lf 990910679573102740) (lf 1035927976698921014) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007675) (lf 137999715713060) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 136348770959412) (lf 828759099465662500) (lf 1812127763)) (node (lf 35738356211759) (lf 954875276826345500) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321423) (lf 1008926169741606970) (lf 15101321423) (lf 15101321423)) (node (lf 3293463) (lf 101164465094664) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 1008926172627337306) (lf 972881985465417790) (lf 12819095703)) (node (lf 117111747322053) (lf 105561572507688) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365787996326) (lf 1117004866230616140) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3162439) (lf 855780690384781320) (lf 3162439) (lf 3162439))) (node (node (lf 57727649128485) (lf 12885426228) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886822541) (lf 9150593961442522431532) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944113) (lf 1130496974353940492) (lf 7449944113) (lf 7449944113)) (node (lf 3424633) (lf 7969732107153134878732) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1155085) (lf 119856096296988) (lf 828759098526138390) (lf 1155085)) (node (lf 12282388627) (lf 7113867292) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 8043699250522946633782) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975096895) (lf 101166479269930) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 46731190509573) (lf 100064014286859) (lf 8781415882289246978086) (lf 46731190509573)) (node (lf 35738356162593) (lf 123152416636956) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961569) (lf 900825487046672448) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178789) (lf 972858889278226440) (lf 3178789) (lf 3178789))) (node (node (lf 1008911880453079184) (lf 126452293746699) (lf 972885277557702724) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 116556688949288) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 1035947768177016922) (lf 16712016073) (lf 16712016073)) (node (lf 3375445) (lf 107756837699592) (lf 3375445) (lf 3375445))) (node (node (lf 11476942986) (lf 123157516910646) (lf 11476942986) (lf 11476942986)) (node (lf 7449731143) (lf 105557411708980) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 137998641971220) (lf 1007667) (lf 1007667)) (node (lf 3408255) (lf 5682272796012252938260) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 12214919222) (lf 8560009907512451268628) (lf 1597573)) (node (lf 103915728511141) (lf 136352327729216) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586579) (lf 1035937872303685684) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 765696606900404250) (lf 8523817079) (lf 8523817079))) (node (node (lf 1216014783430656010) (lf 123154362794024) (lf 972878684917268506) (lf 1216014783430656010)) (node (lf 101717107859607) (lf 954863182198259740) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844703002698) (lf 900825483422728250) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3482023) (lf 138002266783818) (lf 3482023) (lf 3482023))) (node (node (lf 32437539397651) (lf 1008911878976176192) (lf 1044926379994955814) (lf 32437539397651)) (node (lf 9445602264933595545776) (lf 116553870114856) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15235326117) (lf 1116998269160849472) (lf 15235326117) (lf 15235326117)) (node (lf 3375413) (lf 87965628104712) (lf 3375413) (lf 3375413))) (node (node (lf 29139809902627) (lf 16643981340) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829979623499) (lf 7527091331768779194412) (lf 58829979623499) (lf 58829979623499)) (node (lf 892973) (lf 138003608412254) (lf 892973) (lf 892973)) (node (lf 3408225) (lf 6493920523659648335884) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 15033171979) (lf 7010555462912068419604) (lf 1409392645)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 119855223881780) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988130267224) (lf 138001058627616) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2214731785) (lf 3892740107) (lf 972878685319921696) (lf 2214731785)) (node (lf 16644571321) (lf 918839882200645660) (lf 16644571321) (lf 16644571321)) (node (lf 14832804045) (lf 981896874993221690) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 1130525565817438282) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 112157300195339) (lf 101166881488944) (lf 18143888187405)) (node (lf 15235375299) (lf 112155286781992) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 9150539935839179931724) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 101166210138120) (lf 3244351) (lf 3244351))) (node (node (lf 100066766635142) (lf 11543150636) (lf 100066766635142) (lf 100066766635142)) (node (lf 5167996997) (lf 8043699245025388494892) (lf 5167996997) (lf 5167996997)) (node (lf 69826438324303) (lf 138003205521416) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408241) (lf 693631313126834188) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205152083120300036) (lf 100059182235659) (lf 7969876226739257507860) (lf 9740205152083120300036)) (node (lf 106114751766673) (lf 136354877866086) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054487) (lf 7379562420672666271798) (lf 14967054487) (lf 14967054487)) (node (lf 2056429) (lf 1130496976098770982) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 864791193073483830) (lf 7969786163542802956324) (lf 10403094675)) (node (lf 69823216705591) (lf 1117004865827602460) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 119855223881786) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 1044912086343319560) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 1117012562409111563) (lf 909834889216999492) (lf 1318945)) (node (lf 14295867589) (lf 109958276907048) (lf 14295867589) (lf 14295867589)) (node (lf 7047274569) (lf 981901275455766612) (lf 7047274569) (lf 7047274569)) (node (lf 3293511) (lf 1071953475719790600) (lf 3293511) (lf 3293511))) (node (node (lf 10920940892388331913224) (lf 14630469684) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1062970472097464460) (lf 1116987273641803820) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 892977) (lf 137998105100300) (lf 892977) (lf 892977)) (node (lf 3539321) (lf 828755799320117260) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42333143932933) (lf 9329000476) (lf 882787995034877974) (lf 42333143932933)) (node (lf 1387172460461703188) (lf 918828887084204060) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248956297288) (lf 8043735279319965663286) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 14093884496544902398014) (lf 138000118366250) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10000416900) (lf 116557292929082) (lf 7969786164642314584102) (lf 10000416900)) (node (lf 1441187619047604256) (lf 126452293746716) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005191840) (lf 9150503900445091135552) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227943) (lf 738672804676943880) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 9329164394) (lf 1044957166320730182) (lf 2885984291)) (node (lf 48933166964745) (lf 119855223881768) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084331) (lf 1117012562812010586) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539285) (lf 111055641034760) (lf 3539285) (lf 3539285))) (node (node (lf 59926672416811) (lf 13422362682) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040845519) (lf 119852807700532) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 1130491477466808342) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1105931) (lf 6493947549655459119124) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 548869) (lf 1105948) (lf 7453178241490100633620) (lf 548869)) (node (lf 11068532859376786292772) (lf 15435874362) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510190665) (lf 8456192052) (lf 6510190665) (lf 6510190665)) (node (lf 2056419) (lf 101165137092630) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136398098442) (lf 8455946251) (lf 828750302701420570) (lf 81000834017453136398098442)) (node (lf 30239992635415) (lf 109955995041820) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950553) (lf 954863185017077814) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 1130507971886301232) (lf 3162371) (lf 3162371))) (node (node (lf 14228299908) (lf 126453166161978) (lf 101166210400294) (lf 14228299908)) (node (lf 106115691389089) (lf 918828887084204072) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 9150539929242110165056) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 882787994900283400) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 426012) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 126450951569448) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830516477995) (lf 1117019159479009382) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391835) (lf 972888576092618760) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 12886040640) (lf 8560027921910960783380) (lf 1204363)) (node (lf 103915460010125) (lf 126457259802696) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794259) (lf 112157300195380) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 1130507970409906202) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 9060728872) (lf 8560262112390119358490) (lf 1302667)) (node (lf 9076653869361651925158) (lf 1116992771199516700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 1035933474257109050) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 1130514569895690302) (lf 3211529) (lf 3211529))) (node (node (lf 10404368996933625331722) (lf 1116998269764829248) (lf 7969786166841337839658) (lf 10404368996933625331722)) (node (lf 4765294659) (lf 8456142888) (lf 4765294659) (lf 4765294659)) (node (lf 129757943185604) (lf 954873080621727816) (lf 129757943185604) (lf 129757943185604)) (node (lf 3522869) (lf 747687700647411720) (lf 3522869) (lf 3522869))) (node (node (lf 11611185285) (lf 475176) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 981879282807029804) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 137998775795720) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 7453151215494289850380) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 868363) (lf 855785094202769428) (lf 10000375941)) (node (lf 7449468967) (lf 14228111444) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 8456585268) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315186360) (lf 1130525562998865952) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 401425) (lf 116553870114827) (lf 747687702794911780) (lf 401425)) (node (lf 11585104751532957843482) (lf 105560230330396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913288357932669026382) (lf 112158642372666) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326223) (lf 666609712007053320) (lf 3326223) (lf 3326223))) (node (node (lf 10805829787) (lf 1008922874092453972) (lf 8191210149419573297200) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 7114014760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288167) (lf 1008918473831350348) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408193) (lf 972868784883023880) (lf 3408193) (lf 3408193))) (node (node (lf 26940786663461) (lf 116559775957036) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167947789) (lf 918828890439909420) (lf 5167947789) (lf 5167947789)) (node (lf 1958094) (lf 666609718919331852) (lf 1958094) (lf 1958094)) (node (lf 3391859) (lf 828750301761896460) (lf 3391859) (lf 3391859)))) (node (node (node (lf 221195) (lf 109960223064092) (lf 8781623037976501747732) (lf 221195)) (node (lf 1466419) (lf 100059182333980) (lf 1466419) (lf 1466419)) (node (lf 122060287918230) (lf 9150449851752004452406) (lf 122060287918230) (lf 122060287918230)) (node (lf 2105533) (lf 1130507971215212582) (lf 2105533) (lf 2105533))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 1044936279626416164) (lf 14161207443)) (node (lf 11732696719070832541742) (lf 1117009263874179100) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6510288929) (lf 126450951569466) (lf 6510288929) (lf 6510288929)) (node (lf 3473693) (lf 747678904554258440) (lf 3473693) (lf 3473693))) (node (node (lf 1297089471455658000) (lf 1035951068926492768) (lf 130854232637510) (lf 1297089471455658000)) (node (lf 56630151028807) (lf 112157300195368) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032777) (lf 1035944469642133588) (lf 8121032777) (lf 8121032777)) (node (lf 3342667) (lf 118759604551688) (lf 3342667) (lf 3342667))) (node (node (lf 90067113590792198824411146) (lf 1032244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 647239) (lf 918834384642424884) (lf 647239) (lf 647239)) (node (lf 958547) (lf 1130488178797658132) (lf 958547) (lf 958547)) (node (lf 3416479) (lf 882806691430170636) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 327691) (lf 6493974571253223391252) (lf 548883)) (node (lf 103915728511147) (lf 109964048269376) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510157841) (lf 981890277923356724) (lf 6510157841) (lf 6510157841)) (node (lf 1859763) (lf 137998776188950) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 3489988619) (lf 7453205266386399789082) (lf 774698310208405636)) (node (lf 65424633159703) (lf 126450682724380) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762026697) (lf 981884782781349942) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 1044931878425788464) (lf 3227907) (lf 3227907))) (node (node (lf 18656706583) (lf 136348770959418) (lf 1044936279760633894) (lf 18656706583)) (node (lf 106115557171377) (lf 94565113888808) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 9150566950839874437184) (lf 1859779) (lf 1859779)) (node (lf 3375405) (lf 101165404733448) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 13422362652) (lf 11476983971) (lf 11476983971)) (node (lf 14497161412) (lf 819749693805723692) (lf 14497161412) (lf 14497161412)) (node (lf 109412288167125515646877738) (lf 137998105485324) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539291) (lf 1071984262045827080) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 14228185172) (lf 7969741118750436147220) (lf 1597603)) (node (lf 8707655931444491223180) (lf 116561923440716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1008922871206674484) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 1130525562596212762) (lf 2023655) (lf 2023655))) (node (node (lf 1695903) (lf 94561892663307) (lf 747685503771656224) (lf 1695903)) (node (lf 9076653868811560468630) (lf 119852807700508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 918844280247222330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 1130525565414785092) (lf 3326217) (lf 3326217))) (node (node (lf 981871590588432522) (lf 105562445430848) (lf 1044936280029069354) (lf 981871590588432522)) (node (lf 5570617411) (lf 954863182198259752) (lf 5570617411) (lf 5570617411)) (node (lf 129757942939812) (lf 9150593976835685220424) (lf 129757942939812) (lf 129757942939812)) (node (lf 3522871) (lf 855774093314916360) (lf 3522871) (lf 3522871))) (node (node (lf 56628540153895) (lf 14227767336) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982156300482) (lf 8043681230626878980140) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449960495) (lf 137999849668616) (lf 7449960495) (lf 7449960495)) (node (lf 3391851) (lf 8781316788803793485836) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 1106046) (lf 999900282278887444) (lf 13221666949)) (node (lf 4362477615) (lf 136354072559706) (lf 4362477615) (lf 4362477615)) (node (lf 990910679573217428) (lf 954863182198292534) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1040507) (lf 1130500274499485732) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 9329000500) (lf 6494019616045590200356) (lf 1204243)) (node (lf 1564735) (lf 954873077803057180) (lf 1564735) (lf 1564735)) (node (lf 1576329145188302926) (lf 116555346772026) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3211543) (lf 747674506507681800) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 1117009263874179083) (lf 7969903263730184568880) (lf 10671579287)) (node (lf 117111747289283) (lf 1008911876090232872) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 1035940072937799756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 855777391849848840) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128487) (lf 11543756844) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871749) (lf 981879283881033772) (lf 130305886871749) (lf 130305886871749)) (node (lf 909421) (lf 1130491476795719692) (lf 909421) (lf 909421)) (node (lf 3252619) (lf 7453205258689818394636) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1269899) (lf 116557292929052) (lf 828753600967917590) (lf 1269899)) (node (lf 3959840803) (lf 116553870016540) (lf 3959840803) (lf 3959840803)) (node (lf 135254830104726) (lf 900819988146356278) (lf 135254830104726) (lf 135254830104726)) (node (lf 1153058959399813308) (lf 1071947978631921702) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 1220629) (lf 100064887128118) (lf 6494019617145101828134) (lf 1220629)) (node (lf 105565935550622) (lf 1117012562409111580) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345490649) (lf 7822320312737077985344) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244321) (lf 882786895388639240) (lf 3244321) (lf 3244321))) (node (node (lf 123156108132496) (lf 123153758814219) (lf 1071984267011932264) (lf 123156108132496)) (node (lf 1468229558850871362) (lf 1035944469373550632) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 16712016103) (lf 8486511200076538052698) (lf 16712016103) (lf 16712016103)) (node (lf 3178833) (lf 909831583300042760) (lf 3178833) (lf 3178833))) (node (node (lf 94569476931722) (lf 112162400469046) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 1035927976698888244) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1130500273425743892) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 7969849200743446724620) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 1105972) (lf 720657308937617428) (lf 1138821)) (node (lf 95119232770189) (lf 123158187999296) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 105561572507700) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 1130491477735243802) (lf 958549) (lf 958549))) (node (node (lf 918828891447050372) (lf 9328607272) (lf 828755800259641370) (lf 918828891447050372)) (node (lf 101717107957911) (lf 864791188308672540) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905947) (lf 1035927978309894198) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 104465953677374) (lf 3326211) (lf 3326211))) (node (node (lf 12282224791) (lf 981890277923356683) (lf 7969876236634862157862) (lf 12282224791)) (node (lf 141300197695665) (lf 3892740136) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709731) (lf 1035933474525855808) (lf 15906709731) (lf 15906709731)) (node (lf 3244337) (lf 747685501624123400) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 15033171996) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 94565113954348) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 138001460928574) (lf 7315742797) (lf 7315742797)) (node (lf 3277151) (lf 6051198665889813790732) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 14630469643) (lf 7453250299084138692628) (lf 1409359877)) (node (lf 3288719403) (lf 13691076684) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 116556688949300) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164312) (lf 1130494776672829472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 855785095008075808) (lf 2214731789)) (node (lf 136352328261814) (lf 136347495383068) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 1035937872303685690) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 138003608223814) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 109960491778120) (lf 8560262121186212380714) (lf 18143888236565)) (node (lf 13624713411) (lf 100064014286888) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 109959619362888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 1071946878649925640) (lf 3473723) (lf 3473723))) (node (node (lf 10847144912193109426215) (lf 868392) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 981896882577490058) (lf 9150485875051465343020) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735119) (lf 138001460477960) (lf 8523735119) (lf 8523735119)) (node (lf 3539307) (lf 828747003226963980) (lf 3539307) (lf 3539307)))) (node (node (node (lf 40134926016521) (lf 94560953008139) (lf 8560145015501272629268) (lf 40134926016521)) (node (lf 4362477609) (lf 136354475212896) (lf 4362477609) (lf 4362477609)) (node (lf 14967054547) (lf 100062672142390) (lf 14967054547) (lf 14967054547)) (node (lf 2056411) (lf 1130514568150859812) (lf 2056411) (lf 2056411))) (node (node (lf 3422773267) (lf 8456142859) (lf 7010555471708161441828) (lf 3422773267)) (node (lf 69823350956087) (lf 1008918473160097820) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321375) (lf 1035947767908483130) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 855760899175186440) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 1035947770391609434) (lf 1044939579503476798) (lf 14966579351)) (node (lf 13758963909) (lf 918844280247222312) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365720846502) (lf 8486484175180238897236) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211591) (lf 96761721257992) (lf 3211591) (lf 3211591))) (node (node (lf 57727112224777) (lf 13422362676) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464516) (lf 1008900882987483180) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909361) (lf 1130500272888872972) (lf 909361) (lf 909361)) (node (lf 3449251) (lf 8560027917512914272268) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 123151744991243) (lf 792716002487304214) (lf 24740957921293)) (node (lf 100067571941522) (lf 136347495235612) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 8265060179407863906358) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826438225983) (lf 138001058709546) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801187861) (lf 105557411708939) (lf 828759099599880230) (lf 46732801187861)) (node (lf 175926223028272) (lf 1117015860944044060) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441441) (lf 7822338327135587500096) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195173) (lf 999880487445102600) (lf 3195173) (lf 3195173))) (node (node (lf 123158188531856) (lf 126453166358630) (lf 1044942872669372484) (lf 123158188531856)) (node (lf 5973286983) (lf 1008926169741606952) (lf 5973286983) (lf 5973286983)) (node (lf 136355080093896) (lf 1035947769519194202) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391829) (lf 972885277557686280) (lf 3391829) (lf 3391829))) (node (node (lf 1417261) (lf 12214681654) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 109955995090996) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1130514567077117972) (lf 811091) (lf 811091)) (node (lf 3441023) (lf 828744804740546580) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 12214951990) (lf 6125057704176870785044) (lf 1138823)) (node (lf 97318390243469) (lf 12885934144) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 109959619084340) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 1130496975293464602) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 126450682626059) (lf 1044936278955327514) (lf 1187979)) (node (lf 105015642841239) (lf 981884780365135900) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002650) (lf 918839882200645690) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3514795) (lf 138003608961118) (lf 3514795) (lf 3514795))) (node (node (lf 50029725442067) (lf 1035933476472012864) (lf 1071947978161831974) (lf 50029725442067)) (node (lf 9445602264933595545760) (lf 119852807651368) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906709701) (lf 918844282260521032) (lf 15906709701) (lf 15906709701)) (node (lf 3391797) (lf 909815090625380360) (lf 3391797) (lf 3391797))) (node (node (lf 29140078370853) (lf 1032220) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 7822239236948668891180) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 137998104625160) (lf 7315497005) (lf 7315497005)) (node (lf 3490145) (lf 828743704692031500) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 15033524320) (lf 7453277320681902964756) (lf 2483134469)) (node (lf 3154468903) (lf 123159530176596) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 1035951066443415604) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141303956185273) (lf 1130507970812559392) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473609) (lf 105562176487476) (lf 882793492593016864) (lf 3288473609)) (node (lf 34638576050203) (lf 954868679756480540) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1008918473160097850) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 1130534361910591562) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635348) (lf 112159515033676) (lf 972878686393663536) (lf 1279039888305635348)) (node (lf 1613893) (lf 116553870164008) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 954875279644983372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277119) (lf 855775192826560520) (lf 3277119) (lf 3277119))) (node (node (lf 126455045701766) (lf 11543199788) (lf 126455045701766) (lf 126455045701766)) (node (lf 5167996941) (lf 8265060173910305767468) (lf 5167996941) (lf 5167996941)) (node (lf 69826438291535) (lf 138003608223752) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441009) (lf 7453178237092054122508) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188989886728839172) (lf 100064886702108) (lf 972858889278636052) (lf 1188989886728839172)) (node (lf 105564995944592) (lf 15436071014) (lf 105564995944592) (lf 105564995944592)) (node (lf 16577667223) (lf 7822284278442500816950) (lf 16577667223) (lf 16577667223)) (node (lf 2056413) (lf 1130500274633703462) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 864791188308672523) (lf 8560081973902582349860) (lf 12013707411)) (node (lf 69823216705583) (lf 112158642372636) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1035951066443415610) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 675621309442588680) (lf 3277083) (lf 3277083))) (node (node (lf 35736342732817) (lf 1117012563684425818) (lf 1044942878038360132) (lf 35736342732817)) (node (lf 117111747289221) (lf 109959619084328) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274537) (lf 8486511196778003169364) (lf 7047274537) (lf 7047274537)) (node (lf 3342663) (lf 104465953177608) (lf 3342663) (lf 3342663))) (node (node (lf 1400875) (lf 15033172020) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 94566456573996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860209) (lf 1130514566540247052) (lf 860209) (lf 860209)) (node (lf 3187075) (lf 7969759128750899150860) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217805837) (lf 136348502523932) (lf 1044917583901933590) (lf 42334217805837)) (node (lf 11363716796102272647188) (lf 981879282806915100) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272277) (lf 8265096208204882935862) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 1130514568553513002) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 116558232961156) (lf 116553870163979) (lf 8560081975002093977638) (lf 116558232961156)) (node (lf 175926222913568) (lf 8456585244) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564941984) (lf 8043735284817523802176) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260711) (lf 747680004065902600) (lf 3260711) (lf 3260711))) (node (node (lf 6644080675) (lf 136347898544139) (lf 8560262138778398425162) (lf 6644080675)) (node (lf 57729259986953) (lf 1035951066443415592) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930565173291) (lf 1035951066711900256) (lf 59930565173291) (lf 59930565173291)) (node (lf 3178841) (lf 118753161953288) (lf 3178841) (lf 3178841))) (node (node (lf 24741897609229) (lf 13690830906) (lf 24741897609229) (lf 24741897609229)) (node (lf 130856783569098) (lf 123151745237044) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056439) (lf 1130493676490096662) (lf 2056439) (lf 2056439)) (node (lf 9060024331) (lf 828747003763834900) (lf 9060024331) (lf 9060024331)))))))
set_option maxRecDepth 524288 in
private def p34651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e406183f7242d1b66330865d17661b6403691ff0646497c1169263831e07d292fc323240e3a82913c53106dd481e182829905d50c8e8ff8e5b1ce20c8c0e48dc2864747fc72d8e7102f61b6403683231766497c74982111d0601a411f9263244e0bc41768283060a06c437e87cf240e1b0405883e30139489e5d986d904223a0c11f806902b23b0c906809d0d821a4437e91fd0506489a931d25f1d26490c72480bd1b85489e91382eaa4bf47fc72d8e7102f61b640368bb303ee198432e824b045a07d401592371c66019c92f925d018639249008ea0a4bf1b6403681f500460c8c1f1920d01620564761525d8472027490b86c105e61a4417586fd050606c28ffc6d9176607dc10b821f1d063a4c034823724be05640a58ec31c924834061809d0d821a4437e91ff1ce2497490b91fd24c30bcc14182eaa4bf1b645d9821f1d26085c741823700d207dc92f82ed05e6484a914d2290df5497e36c8bb3043e3a4c8ff8e7124bb07346e151ff80aa061c8ff81bca4b71a24366810ca48f1f7c37d46d98db2029c92d46d99bc62ecc92c92431c9202dc03286d91d06491c92d80ab02b205540a88ec31c2a38cc09c80d5241a48ec04e823f1ce206f4141810b0d9a1b3c344868d0dda1b6c0b38127024a13040f18afea4b72ecc92d9258a48f2ecc92c924724b7489c17652479bc62ecc92c92431c9200ac91b8e3302721b6474186610cba08cc0c38e71047e00bc05b80650cae02bc0ac815507723b0c70a8ebf241a035424c92468db3378c5d992592486392405b806503ee195c10681f51cb600ac017803f246e38cc09c80810d621a2436c925b05da02bc0ac815507723b0c70a8ebf01aa1264093525b9766489c92cc6610cba495e118823524ab01c492a43239766198432e809f01460bb412e8323046208d492ac18903e90c8e5d980a305da097474982f31d8a029404f81f70cc2196c32b808b01920ed41918dc31d7e0a640358e7104720734909525387a23aec758832706e6493a928c7df0ea9493e1f3924d813a1b04925c6910eb20da2924c7e10d7d491e09386db0d1a491635f809ca487052c18582ec97672ecc750523b81aa48ea920c657246701bc0985211a42204e40368de2a40f182c2ff805300aa0aac9034bb397663a4c18282ed0146097a900c14b24012ece9128e83176607e472d81fb1bc6012403682370cae370c04780a31d8a04c4141829b053238cc70a8e7101aa0604919523f81aa48f604e923b8d8248e634886d1021948de0a89204a46b036c08c5233839a48c608581b1245f1b4c3dc86fea45b042c02c922b8d9a48a63ef86a48d971f843655227860a3a82912c07103e146e603991b8a4471a5438052218fea1ebe3f387aea43f0a6c08c521d8e02027434a86c4a433195c90c521b80de48628fec18103612ece5d9920723f948660718134a42f096c04e8715242b1f7c35e5213818e096c38a86890d7a02741f38ebaa42304dc09c8df91bc6483e023808ea41b0fcc75d520781560bc28fecbb305d6370c4d08ea1060a3a4c0e681d31ce247ee5ed8e5a9d8b028c1784bdd80aa2f6e0c381bc978307344d04bb39b862ecc32d85ff17823b1432382991ce207444d04bd98896040a5e0cbb323f6190c75047c18bc21a7634e87c097672ecc4e6855923f611c432682cf1782273a5e6c32305d92f0630e867b176f464431b4bb3976e2f6c762865d0c0e149c2ff855b0a9a195c5d988b317b22f341ab834d23fa2f025edc5671d892ede303865d0a4e3b142ff8bdd176e2c442b28bdb23fe153a5eec8b70cae2f445ee8357069a481a905c01d005e06a2904c7f10d461f8e3f18658a40f2f148fec3b7073a3afa8fdd1fd23f5481632b920380de04d2900c30705d9464e30e9192a3ff0a6475051fd85363a828fdc6090bfe11aa8fcc3550e5f12f422646a18d421cba8f1d1e30e61064e2418648832306440c986128d3f1a7c3ed51f78c3e158431b51f5824204fa8f9c61d23cd47c63e991ef8fce1c7a34dc7d50d361d2417b51ed8c5a1a0c1588648a37746ec01851eb8c4a19f28f4c2f905261d14394c7f30e51479e327867c8e431c8417c869b0e9147963f891e38fe61c728f0c27d237b19648de8720a3bf185431d47c98f9217f23bcc7d70ef147763c687a10e71476e3ba87858fe61e128ecc7850fe61f428ebc69b0e5a0a4a8eac6e523a71f5c39051d18a4e473e334844c83df01c40c481eea39b037c07e51cb81b603f28e4d1c506f23dfa8e3c2cb0cdd47161c483771f05470e3ad91c18f721b4a8dfc14d09b946f63eb87e8a377062c0c68612a3730fe41dc51b78c5619128dac643092546ce1fe80b0a36312ec1ee51af829205ba3c8c7df0f2146b625d83e082ef0284055817282e305dc0518170a35703348d4c31504c911b620987550fbe1dba233c46d0c06119a8d3cdbb093236fa276c14d02da05bc34284ed0cdd469632c82f70fca1f9c3a351a3893a19643c291a18fe61f8a8cfc6530b2e0e742c6519d840e466e32c87110f861faa8ccc6090b4a465e25d866e894b194c26284a507e219e28cac653073a128a8c9c6390cf646463e8812f8fe61fc2075c0eb025d463e30a856d08f218f28c6c6150c4218ea212c423084a00c28c5c5ad0b5e02728c4c65504da0b441615187835e076a31bc6150c6d4616204840d1a91) (ReplayFast.packedGroup 6 0x1c7e6d4930b1c4a0ac40778d93136e298c504884713c6298438f87e70fa649962b4931c8e3f09ac6c9930b050626dc326871f0e6609ec16282c9033a067c0e482df03d2386c384829d0f9e37ec3689264a66f278c99aca4301ee266a999c3751c514cc610f8262a65f18e4996c6590fa61f9c3f2532b8e461c0e3e18702a42b027490a805aa617282498589f705ba298a994c5c71c654c9e32f865b09fd4c962e38e148d3f1a7c3bd532383a63862990c30505d54c7630e8638a6174c2c74c82f102a23892985d30b263a0bc298fd2390e114c76985815102aa0564717931305714c2e9858e2724820ae4084815326263aa298dc14724814c669398e5e8f0f1f9c3c353178ade14a298ac6210c720a440e782f6a62712fc32b85ff0c12298c52684c114aa121c234531184ae0bda987c7d70fa94c36362809ca617389c7428e0aa6133a1471247778fce1dda983c61904d609f2982c3b91d4d4be60fa8e78a5ef0bcc97c92f719d54c0e71985d71c414c0623f844ea5ff4be465452fda3fa06c494c8e1ea5f70c1471252f9a5f20b4416e8d1aa5f332641698c64a5ef0b5c62b52f5a52e170629885c0a5e709ac13d52f180de07c2742c14f1d094bb6037865725d94bbe0378657006e37cc976c0dd02654b9613682dd05891fc63f987f123e549ee70f85851c59222e939888b25da49ec73281cd1b69469e8d38da8a4f7489497285ff0c160bc444592ed05563a145e68b1305da0bcc93d85c6a5db4b9417882a30bfe1824975c46f25d30ff42e352e58bfe18240aa92e4962708dc11c8e5c96130ff426e49bf865a004a445c88b16122c4c9748299137e386a974d27325be0bc2973c3f31cd14b960ac846ea5c7055491bc29b05e12c4e0a8923705e200ac00c82991b5e06a40e98e4a9613222c93992e10cae2c2458992010cbe196c05783fd05e213fc14c8b0b098239b2970c5c724e5497606e9236a41f028c053920ea3c718648f14bc1814a171a445d27324024894961888b003248dc5e68bc124ba07349688dab009201346cf8da5027a261290fc05302aa487a445d225111648dc5e6927324024b0c5e0925d039a36a44dfc657139226fc090898497832f046d8525d83024b7492e488ba4e6222c96fc0af0b8d222e015927324024b0c11c82ed05e606a4968888b242e4b761f185c6a3c709ac8f15283a50616fa932c10b01aa03446f345bf8d861bfc04e85bf0371497e0f4809d24921c1a382c7df0e091a4611e809d0d821a4437e8181252e4974298925f24c94b6e03881f103ea07dc0bc925ca5b3060429e81b8a5af027496ad28523f94b4e3e786fca5a3071c0e68daca59f1bbc966c7cf0d514af60e692bca51f018c03380691c3639740a8928ea5970a0c93f52c98b0a39aa963c3f51cd14b1606780d52589478e13d91e305891cc63f98730a58b48dc70d52c3818602fc6d552c18b62346a95fc61904f647c431c52bd806e016295dc60b0bfe052c90082ab05e14ae6735853d1d651ace3f086b2a56f0a0c8fe52b59c364ace29e8e2aa34317f432c91a10f894ac6904867ca55f185490491f28d471a8c3f891e6a55b16a46bd52ab8092023a954c7e10e0d4a1694286fca54f04e404e8083254b1af43ef86b0a54733a42d58ce68d1300d434a805d03661a9400886890eaa0daa936c3f107ea3aca34cc75f013a1a6436346958df61c0434486950d4a1d7493652a18d82027294fc09d0d7a1b0434486910d4a1d64936d26d00b94a7604e836b0d824a6e3e78758a53305e40fa5297830206ca94ac53d25270cb41b752918a7a0daa947d205250300ac0fa526f836247f40bc81f51ce549a61fa8e88a4331614196849907513a160379218976701a40fd80b924cd2c3606a927e8d1b49cc3464a7f80b2000c085468d8db22c347429259244a015432b829924020bac17881bd05e6029c057815902a200bc0bc818707721a3471d8e211bae393c7398e8d1d1604e424c81ff14fd1a369378bb30d1a07e40fd8dd09767395c9348bb2a4df195c6ea8e4d1c3e38e473f8e81040604e424c8a7e961b0154586818724de4a02943d28701394a363e786d0a5172d4c2d58b54a51316ac4dd52878da24a163e786c0a507470408552818db2175c742527f813a1b0493ec6910da2044238dc6950e3549b6003836aa4cf08f490b4bcd80ce01a470f4b0d80da498c02a86d9161a0bb417882f305322f34058924124ce49b473b8e851c4a090c033927b87c6031c90b526d9d0a39440fc8e76a3ff1f7c3664b0d961a01b493180550db205640aa8151029649b4034824324fa49ec0de829923fd49f67278dff1c3238d472c80c307ee48fa93dc6d900da498c586926d048601a40a5815924e638ec74683f71b6649e601c80bd24ef016493ac09d242b485435252738bae1b62938c05524df0a640de526d80aa06f414c8e76961b198432e806d24c608b400d8b0d24ce028c047526b8f721b7a934c1d303f236ec346c24300d2195c1f88585179e07a4383868d0d7e02740618e170932391a933c2f1053239448ffce8503a636d2586c6610cba01b4931822d0db247fc14c81bb161a499c92f8e76979b198432d80a301922f32933cb8724cb16c45c5525f83c22d2c2dd8b44961b2c3c58985bb161947fe00d86610cba01b4931822d1d8a023a5d9c24300d23a2c72b8e451d7a)) (q (ReplayFast.packedGroup 6 0x4dc20dad39b27521c647108e25060a06d238cd3a9017a019c06a93390e161b3436981390fbe1ee40da86a50d861bfc6f593a5060a1c626f5c1c90072016238ccdd92686394235bd2c7017a4e6c38c86b7275237ac7138e8701aa4ce438586cd02721f7c9d78ddb0d4a016c9a180391ca537ae35b87190212182c2ff82af258e4e6c05786071bd618ec2e38e33256a155c2d58c969bd702f4122922d0392057405786610cae196c03380d526721c2c36986d10f721f3c0da86c30e7a0c8404e82e10b8e0afc09093470b5a322a35bc71927364b1c05e8e1b1cce035499c86b70e161b446e981370f9e37ac39e920f276a3974120931f857e0b8238cc15d02124e6c30585ff055e4b1c05e93ad1c36399c03380d50d6e374c38c81371bd6483c0fb93b51cba090415f93b72686392c0be931f03cd4ede9cd8e1b1cce397415f86610cb60c8497f8cad25be16ac73853b583ee4d7c10b8e5f1c9608ec9d9c1d30072096c02c92cd0e2d1c6635b8dd32736386c96380bd014e05949d386f105b60afc3dc8e5d0e3207d40f8935f031207dc72f8e4b03a6096a35bd39b1c36019c96380bd014e04e40b293a70de20afc3dc8e5d0d6e07c40fb803501014e9e06a8067274d4eb69cd82891c4e019c05e81090146029c9d793b3006600d401c803b1bb6394c751808f01224d0c0fb83d126de3a9c0e6823907ca485a963c0bd02124e6c05180a705e64b1c14182eb275a0a247138067275e4ecc0198035007200ec6ed8e531d4602449a183d126de3a9c0e6823907ca49d403053b3a736389c06a80bd00b64ec692d86a4a5f3029c0bc818125f14ebe1bd8ea4a75b0bcc963828305d6399c16882d714194e9e0929363a4721b72963c2f3017a4e6c05181b51c36019c99c86cd0da61f7c3dc86b10d4a1b0c963809d275a392c01c805903a6397c732825f26c607dc9d38dd2a75b02f405180a7275a016401980351ba64d0c0478e5f042e2c4a9d6d39b1c36019c17980bd0146093472f934304be374c0fb93ab806a4e9a0dad39b01464ea40da82651c4106d69d481b5017a019c99c86cd0da61f7c3dc86a50d861bfc7188dd7274a00d40e48058a75302f40e6823924594e9e09c8080a68f3a0c9a88e5a836b02f4051934700ce4ce436686d30fbe1ee435286c30dfe06d40e681c904ca4e960578e4f030208fc04e81b924d214c49d1c5cb1d2506d605e80af245a016411c823f048e001401c8e4f036a4d7c29885cb1d054d1e05e939b268e48b411c823f1c424d7c70f5347a73607340e493471c414e8601d805aa73f090411b8e86a73b09247415227a6ae4e5472641c5815e02ac05386571d4e0ee4752802f064a489c0e2539b82a64e6674293978bfe1824237539581562f6a8fdc283015647ea75cd3891caa075c75c539386ea0daa9c8c531037d4e3e0518677271b0b949c5c2f304c94e2605785450b954e063dc9380a533029c8fe81b1253238e2916ca7f0f321c040d8800d000a48b253fc6ad0daa29fa9c3d22f02154e161fb920ca50b4a140db53838cae323c1698c50a7031b4c087537f813a0b9436187b90e7d4cc671c93511c69373e05180bd016a38d49988dcea6fb171c724537b85e64de60fb825ea6ef4d7c6e5537587e6383a9b9c0d102194dc61f4809ca6df3a1c1448e04843f02cc05e80b51c2e373418a821ea4ab4a3436e524980260274924868a8e1b1e643864e4f9c9e4954739536d83024db417082e5057e4ca633b9328a6db1cf43a087cf0f321bf436281b9013a14c41fb85c924194da69b48e32a6a306249a8536b8772395a9b4c2bf1d054d9e1dc8e8aa6cb1d0c3af536381964d7c72e82411cce4d861828264a6bf01b410881f0a58f0f8c963935d8b8e39c2952d2a501394d6e0248217031206a29acce73057e3a1a9abc07124c54d5699e82fea6a704e49a18dd8a6a301c410681f2a4e3061c938534d857e049299fc0b5267d37a601a80371bd237249a18deea67f020402d933ba59a1ad299cc0d502154c9e15f81e6a63b01a40f353138c2a4c72098c06f0cae097c0518130a4cb0b4c17b463b8e3e4c6c38f926502a60544057863b05e63a1432b8a63149a4c9c99c93131c254ce638f806f0cae4ce40678132a67302f432b8a4d108e2824531871f00de4c2c141810b0d9a1b4c3ef87b90dda1b0c0b584c102663aa401682df077202741f28ebca64f195c5268a631c8e4c4e260932714a94996920871e8fab1fd4399c7e70e651c2e05e816502164a34377467d8f721c2a31dc9b72672286c31d82f703a64cfc4f1463b8cae29345048a630e3e3a1432f864d0cb61d1c3a4874d0fce1f5c3a787330faa1fec16285e90be219f425f93130982298452a863b08e213f2718c0a304c91c7e6d489b70e3e38840e68e1b03b238c49818d938a8a170a38fcda926764bec99d871f1b264c2c4db860b0bfe4d3415482b114c6282453089e304d609f4393874f0fba49929a6c71f1bce036c4db934d1c36072470c934f809a03f29a6d30b053a38929a5c7430d754d2635287df0d9a043a99dd33b05da05540ac8e2f1c4a4c4c15e53479c324d16065821f843e097a9a1c06d0196087c9555341a486388299ed30f0e911c7e4f1933d0e3e4cfe3268a631412286c16991e2a67b1c7c4db8e251b52074c0e48e211c36481c99dce272673298c50482d31435) (ReplayFast.packedGroup 6 0x30410f45b38a7a4e4a10fc0a7015e195c019815502920fdc033809d0d7e1f8438387630d861ee439f821f07720c9436087cf0eb216cc71b8e4306f64a422d9c1ab0066052432d865f09fe029c32b80af02aa0fdc033809d0d7e1f8438387630d861ee439f821f076a0eec35e87df0ede16cc33b82bf0b7f139467245b39d4a13941bd8412843f019c1fb86570c9a087c73392f91b2e3a9c24c858519b207a46bd83a707520b0433885be843f195c3268677057e33741738ceb0932125c2c1857d1cd6366c0d6c28b050a4682019c1ab00664e6c0538dfb1c02384c03381ad26ea16cc70181f5031237fc0e492df1c2a091c10f86b7017e02d49bb8e048d6f48740d945b3806602bc99280331c0208fc0d58e1326ea06b49cd8dfb00ce364432b864d0b66384424c85851af6336433886770582382c95d8dfd017a027435f87e10e0e1d8c0f483a7075216fe2cf8333066a46822d9c1ad273637ec03380af014e195c1da83b91c1e0eec016801d064a0cdc29e8e0d00760dd41b587550eae1f7c3f087510d160d1c009843101a603fc6f241ab80664e6c30585ff02b2055c1578e0b1bf638040d581cd039238146ff93511c060afc96f8e150b6606bc62d85bb18ad16ce01981571c0206ac0e68e0525be4e6c6fd81591c1607246ff93511c060afc35b85b30b7e33a235bc6070bfe155c67345bf82ae00cc96f85ab1c2916ce30385ff0aad06ae01981571c020564705814d1bfa02bc0d59325035a4e6c6fd8067048a02f42d987010f321b141f5809c8b6709140d882d105ae2d2a0d5c03302ae38040d681591c16091405781ab036614c42e58e15043f14f470741ad814e05e40c081f51c0506ae019815702b2382c9cd8dfb029a37f405e80670c1617fc15780af0cc2196c38087990d8a06ac19092ff23164c920d5c157006605346fe80bd273637ec0338e0102b2382c12287010f321b1404e86fd0f9e1cf438486b9015e06ac7018181057e0b8c0f685bd264906ae9cd81571bf6019c0a68dfd017a029c0f8935f03ee4eac6e540338c1617fc0848033035616cc35b82cf055e1b34144821f0b7e035412282cf02124e6c46f815b035a05ec91848df8512091410f85bf01aa0534947475d87ea390a366c033035616cc35b82890212182c2ff82cf055e087c2df824b017e4b7c3ae86cd11be3b0a366c289043e16fc16786610cb6053419086cc91bf019c12288df1d020afc59448df815e029c32b81f503e200bc0fb83b9242e0fc475e475d848a0a2410f80bf25be16fc033939b014e27a43ae867707ee4dfa3aed21326d207dc0f845bf848a4e6c05780a70d1e4bf437e87cf0e7a4ca4172421f851209149cd80af039a07242df8e170d1e38947108e19062a4d4410f88df26da387a2dfc1c9039a0a2412280af00ce1d7471d8dcf2662060415f8c5b05c21cf439f87cf0f721bf42df81b90b8239223aec1c9039a0a240d6c9e9057e393c3ae8315035a048454b475d9cee4d4472846b7835600cc35b8e3f0eba073474c8e87062a4c823aed39b0d6e389c0198e3f035604249628c610b664b1c74c8bb30eba4b7c755475da736389c03392f90212195c12383f725324dbc97381b30e021e64362875d013a4b8405a8ea71bb612649af8d0d0b0a39e294cc247017e027436087cf0dfa06cc2d492c097674e6c71380670146029c18a936f017e08e496f8eab07ee485c0fb81f11cf22ecc0fc8ddb2556394a35bc10900664b1463081ab27364aec70b86b725324e6c70b8067015e38f41828e3b017e4df471d83f725b61a4471c46b78146073471e93611c7516ce0198109273616cc96286b71c4e4aec70b52c5829a056471f46b78b660bcc0d580330212028c96281cd26424aec35b53218146099474352c5821200cc2d98c6105e606ac0579299258a4be403380af01820fa404e86c10f9e1bf40d985310b963aac973c53d1d494b8605780a70cae0ee4752832507e60dba3e3c7e70f8e17f2963d2f901aa48c405792c5848e171c7555299835600cc08480af25760bac1419299048e4df294cc0d5251f4e1c94c4c619d524aec72345b38356042430585ff059e0abc2d946cd85120914366471983020afc37fc1f703cd1b360a680d50146044436987b90dfe4a640e686b784ca38ea347ce2f029a385a2d9c28913d20b4c4fc41b58cae4e0c16882d719b906b632b8c611a220b7465141ab806638dc0a68109272d00ce96386b7006606ac0d68283264239920d6c1ab258e1adc01981591cda4b9c962928f2736386c05e80af26721c2c36981390f72374c361935f013a3974121935c83571adc9638033015e4b8472f403382b202f49cd80af014e195c0da871900661bbc37887cf0f721a3c35486d10d8616cc02c81cd035a06ac7108e8d00ce035404e801307de0c949b345b380060432019c71902b202f40b593a50d9a1b4c3ef87b90d4a1c5436186ff275a01640198001000a00d49d480af0146029c11c825b013a06cc0fb85b3011e171c6f153ad82b207349d4c4e51d194e969d2939b26e2386408680cf01a24d3c6f353a58e3202f49cd80a7039237ac35286a90fbe1f3c366871726e2388411c825b03ee07e40f88e1ea6e30354086523b83ee483a38cc1b50506056405e939b2642389474f80d50e3239449d88dea8e334e6c7128067017a4d4473b923b047e))) (q (q (ReplayFast.packedGroup 6 0x195c2db8e9106fe1a3c1b58325065a4d9a347c0af0a6214cc9d145b78d861ee439f86c10f9e1b449cd81291c4200cc9ab8e73057e02bc05580a70cc219749c48e9303fa38ec2db8e8d02ae381406a810b274e0a0c09b81391bde375c9ca822d241d16de9ab8e7304820afc32b867719ba0b9c24c82831d160ee4199c02f037907f62ff86090ce104a605785c70251071634c836c825316dc9cd803326ae2f3432b864d0d1a1c0409481c500664d5c34687010b6e4e6c5e686610cb61d74199809d03fa1b0470b8e3906421f3c15f8cad19521d642c286b883fb05342db80330d1a4d5c38081c50eba4e6c5e6809d0d7a1b0c3ef87b90e2a1cfc46f86770d1e3a0415f82e105064e540fe8e5891bf4e6c0199357179a1a34380809d0d861ee439f81c505ca0a0c17186bd0fbe1a942db875d11be489c01c81d300b1237e9cd803326ae2f3415f863b03c24e5499192668ebb4e6c0199357179a39247419369029a3b0c906809d0d7a1b0c3ef87b90e2a1cfc17091fb03fb074c0fc825a838b00cc9ab868d0e0216dc9cd8bcd015e029c32b81c503fa38cc72493690292053470a8ec301aa483404e86bf0d821f843e786db0eb204ac24c8ebf07723aec192833706d20dd475841fda73600cc2db868d26ae1c040e28bcd015e029c32b81fd11be1614199809d0d821f3c3ac86b9161e38b41dc8e2b064a0cdc99983688d730ccc05780a70cae19dc2dd86b9029a39141dc8e43064a0cdc1b583751c811ae605780a70cae3af41dc8eb7064a0cdc35c43338eba0fdc1994b0f857e16dc9cd803326ae2f342ff8609013a1b0c3dc873f05ce0a0c33893570cc219749ca8e35045a07e45d548df8bfe182471c86718292053423741fd979a1c7c97b828303fa38e41f58149161a380a0fec2bf19d619dc0fe87070fc21afc04e875d06670fd40a68eb683fb07ac1288b46838b4d5c5e686570c9a04a69628e3f1c4e365c7558e791d5205240948e0b013a035435f87e10db61c1c3b181c50b0a12641d483331af6004409583350ce207a416081fd23410716094809d0d821f3c3ac92cb03891cf601993571cf24e6c5e680af014e195c01c817d002607a41928585260916de0199357015e029c33086570cb619740ae85c70d1a0c843808b390b6e0bd412b8eab1cf23a6439e802f030e0ee41168ea70b0a2c3a39ec0332736389c9ab8bcd015606f4141829d1d4a382c1fa8b0c8b6f00cc05785c70d1a196c330815d06422ce49ab87012736197446f85b71c663a0c5d1822d030e00cc9ab939b26d238cc05581bd1d420a0c14e82e11c2a1cf406a927c8b6f4e6c0199357179a02bc05580a70cae16dc90b81d31a1a06f491392ff005e061c2c2936a9a1b4e6c0199357179a16dc04e86c30f721cfc35e87df0dda195c14182e505c216ac38f8d0d0242059246fd39b00664d5c5e68e271d5616dc04e88df242d16de2d685b71a352ce605785c704aa094c59c928b1d552ce612982551672094c12a80af0b8e4e6c019935725164da246fc1d30d82394c46f87cf272a382c3688283267136469368ebb07da3afa630cea902ae382a5d9c6bd01392e8e17a82bf1745237e7298e99053a4e52380d39f047639e2019c0af0b8e00ca366cbcd1c3e1b160c086b6843f0afc66a412987e63a92019c03302aa04a40d5c1ab048e092473341ab9ce209147554129818200cc0a4815503564e6c053821f1ce238cc7248eab1d864834033809d0d7a1f7c37a81291d0607d40f88179031207dc72d81c90b6700e40d14129a73638cc033920d013a1afc3f087070db602bc05180a70cae0afc0c081e703ee48440928129001e126475f83b91d760cdc7588375249d087e060803302aa06ac9cd821f1cda3aa471785b31d020afc36283f51d6d1b162d98e8103024e6c7178067015e029c32b809d0d7e1b043f087cf0e0e1d640f685851d7a0ee475b8325066e14f435cd3931d5d16ce9cd8e2f00ce02bc053865703ea00bc0bc81890772396475e81c907e21adc29e8eb6843f0304019814902aa198432b865b07ee1ae4190821f0d8a019c04e86c10f9e1d642d986cd1c6e399c7358e5f0cee1c02366c8df0d9a07340e48e4e91bf196c330815502920c84053865702f205ec97c81f51c9e19dc71c8e7f0e030bd424c8d108d9b0fdc033809d0d861ee43cb86c10f9e1bf432d866102aa052419086b703620a0c46f86770d9a1c0472284990369237e1fb8ea7093216c426746cd8cee1c0417a86cd03691c0603383f70cae344494c86cd89323a2a362c65b0cc200cc0aa814906420fdc9cd80a71c36389c70b8e211c3e19dc0e682f503ea24b40bc9298843f196c330803302aa052435c832107ee4e6c034821f1c36389c70b8e210302073417a92988d730fdc060939b015e029c32b86b90c76386c3628bcd24f602741dc86c1256a38ac19283370f9e38a43ac93928d8b4e6c05381f526be4d440bc8dcd1c3201940e492b30d6d1ae61fb80c1006605240aa8067013a1b0436187cf0f721d643cb821f0b661b1471f86b91c891b161fb80c100ce027436087cf0eb2087c2d986c30f721e5c35e87df0d6200cc0aa80a70d8a19dc26784991cfe07c49af81f72756377a362c067014e39e40f8935f03ee4eac6ed46b98cee126426745b3815e029c32b83b9005e0c9419b81f51cf639742d98e7c843f) (ReplayFast.packedGroup 6 0x19c32f865d25b63a349af8de107ba0efc53649bf80ce0afc740807124c631840fa8e6d1d7a05e40c482451cb200e406083e5013a1afc3f0868b137e3ada705c0530d8e12646fa8dfd87f6171a6facea725c63a72363c499057e1b1c73e8eb318c301c40fa802f0cae0fec1dc46c7857e133e1f9849900ce00cc32f86570cba133c0fece7f00e2498c06081fc899f01cc1fd83b5077200bc192833707c2133c2dbc06701820dec92744cf847602c40fa80cb1ce507f60fa837b1cd606241228e57025302740e48039023b1b04966805c806703049cd811d1c5604749cd803326ae2f340fe81290292052c0a68dcb099e027435f87e10db6383c73e8ea501aa056e15f812a8253056c63092df023a1cf42db8033023a056c0ac8dcb02524e6c9ab8bcd013a1afc3f087070d8d37ce003805a9b3b481c73b46ffa6ae39da363cea5057e1bfa199c6c7013907f608e939b00664d5c5e680af0156029c0fe814b029a3a946e584cf013a1b0c3dc873f25be0cca35cc2bf0c9a161424c849b0d1e33ac0f581ed074a367433986b89bcb384c24c8e1086674d5c73e82bf0cae3aec75b84990cee3acc17383b905060cca0fec15b03fa31860ab8159023a4e6c0199357179a383c63080d526c5372e6e582411d49372e9ab8e7c98c3383c73e8ea501aa4d320fec1fd25be047439ec3eb1d7507f60ad815900664d5c0fe873d1747343471b473d82420474094939b00664d5c5e6809d0d7e1f8438385b70dff390c09b81391bea37749a1920f0dfe39522dbc03326ae047473e41fd823a04a49cd803326ae2f347218e7d1d4a04e41208ddd26863ae493c8e5482b707f409480332736056c903811d1d35133e05785c7270a3ada0fec03326ae047473e815525be3adc75282bf1d7619dc506411da73600cc9ab8bcd25be0f9c08e8e331c3e372c121809c823b07f496f803326ae195c2db811d099e336439e81591cf23aac6f985851d4d1cf66fe9396899f16dc08e8dfd03fa133c39e8159274e382a39ec5b71bfa0f9c96f939b00664d5c5e6815b0db21cf404e82431c1a0354701473d899e16dc5d144cf8b6e37f41f392df023e133c0ac8e0d0e7916de6fe8de4823b04746fe81fd07ce4b7c9cd803326ae2f3463085b7013a38ec9cb45b79bfa07f4094939b00664d5c5e686bf0fc21b6c09380d50b6e382a630c11d1bfa07f41f392df273600cc9ab8bcd0246318404e8e0d1c77056471bce7904863aaa706c03326ae4e6c05780a70cae056c36c82431c063a0424c810d1cfe1b4c1dc87b9064a0cdc3ad836906ea39ea630c1fd0d821f3c3688ba3097e05640868c6097471b043e786d10d7a1f7c3768dfd025200cc9cd815b240e38f45d1816524c24ce25d1cdfd07ce00cc05780ab014e195c70984991c220ee45d183371c1937f60fe83e725be4e6c0199357179a04240aa8c611cf23aac121809d0d7e1f843b18df324323a9a6f9d39b00664d5c5e683e703fa4b7c7558e790486027405780ab014e195c338c3b917460cdc751411d8bfe182408e8671099e05642678155272d1cf62678155025200cc90383e727364d5c5e6809d0d821f3c368810d1c11133e0fe83e725be04a49cd803326ae2f3473c8eab1c7e090c09b8139013a37cc6ed86bf2686483c3f08e5303ee1a2c383873c85c319dc26741fd80664b7c9cd9357179a0f9c686809d1b9607f41704de5829a4e5a6e5c3e725be00cc9cd80af0156029c32b8de507722e8c19b8e2885c34e6c0199357179a0f9c96f8d0d013a1b0c3dc87970d821f3c36886bd0fbe1bb41708e371d0638e46fe8dcb1d0219dc27284ca9c6f0b849cd803326ae2f341f392df1a1a027435f87e10e0e1b6c09480a3057e049400681e71c6b07dc1314e018896124a6fec2e1273600cc9ab8bcd07ce4b7c686809d0d821f3c36886bd0fbe1dbc37680af014e195c71c837b1b963a0424c84e51cfe104c1dd83b485c30b849cd803326ae2f341f392df1a1a027435f87e10e0e1b6c70082bf0256003c00681e703ee0dec6fe4e01a73600cc9ab8bcd07ce4b7c686809d0d7a1f7c35281291c720dec09c8dd5268639346f4c03900b50b869cd803326ae2f341f392df1a1a027436187b90e7e1afc3f087070252092c09082e11c0238d400280391bd239346e8923b03cd38d69cd803326ae2f341f392df1a1a381604e86bd0fbe1a941bd805a8dff05f437f4e01827238e471a817d03fe079a170c03326ae343405180ab030e06f4141938b05c137fe05182629bfb4e6c0199357179a0f9c96f8d0d013a1b0c3dc873f0d821f3c3ac8129014602ac1b585311bf7070c12f828305e60b826f7c09d0d861ee439f86c10f9e1d6435f87e10e0e0dd4193836b0a6206fc0e181790506079c9bd82e09bcb00cc9ab939b1baf18ec6e7d27b1c650ea62c283a89b974e6c01993571c3e055c7019339274e0b440b24d0d84824e725d5c4bf272d2e8e36087cf0eb20c94017837527220daa59cc28303792c3e1dc8e7e91bf481c74f45b7a40e3822094c033273602bc0948e210b6e3a1c0aa81590d1a381474685cb271203542988e911d120dfc1f9875d821a470c1b645b7825202bc2db92690b8e3a4a2dbc1290b6e3a2235cc1850306167c8d0468f84820afc007801102560e840f645b7a73600cc9ab8bcd025239cc120809d0d821f3c3ac80af014e)) (q (ReplayFast.packedGroup 6 0x3a32673c37b1d6d04a675b807306f604a21cdc0c10735160e29e8ce68737133c0d68ec31d7a0fc41cd8ea90b06237e73688df0d19160e26781ad1d8616dc74080670d72160c74646b98066383417645b780ce00cc03892631cda07d4178824702f206241418e59039248740d8439b899e06b476183f100ce092404e86bf0fc21b6c383876307364d5c35c8e808737133c0d68ec307e2019c124809d0d7e1f843838e6d07363a042c282bf030207b21cdc1ad099e3b0c1f88067049202741cd85398bae3a321cdc0710d7e1f8434586bd0fbe1ac40d6806726be07c40fa8de103ee05e401a82e39cb602041cd811f823e004a0d6c0c10b6e133c0d68ce905c63a4429c85bf8d1a175c7434539899e4e1403385b7035a33a41718e910486027436087cf0eb21af43ef876f0a72197c32d920f19d616fc5edc5a91c7514e60338243092e0484160809d0d7a1f7c37680331d72027435e87df0ede1b043e78759241e0dec6f2853b0a7217fc326865b0b52173c69b91a10c2a185c6cb8d8b1ad6481c247864885c7019c15f80c10482077c9c2809d0d821f3c3ac8bdb05c619dc67593850b52175c71d8e8885c74e14120809d0d861ee439f86c10f9e1d6435e87df0ede3aec7498e3705c6095c5a54bdba70a027436187b90e7e390433b82e705c60a0c17980550cc2197413280cb17b608cc1304e41a70a027436187b90e7e1b043e787590d7a1f7c3b780551d7638dc17382831bca14c40e14de5813a1b043e787591c8133a606085b7099e33a49c280671bca390c9c280671d22090c04e86c10f9e1d6473d853d1c8139ee98c8e669c873a447528e690b063a226f2c4cf270a019c2db8ce91d22090c04e86c10f9e1d6435e87df0ede17fc0d686070aae483c6f28e7a8b7f3a949218e4309fe16fa6f2c067048602740908de51d45483e0198e37241b3a948fdc2ed060a3a6a6f2c6bd0fbe1bb40198de51d733a9475c924309ca390a751c0331cce3a8c1764de58d821f3c3ac8de4a3170a0c1784eb99d4a0bb492182f302d2390a674c4cf0bfe06b430385570b6e019c15f8ce90cee39ea757c33701960f82674c0c11ce209042ff86070aae4e1404e86bd0d821b0c3ef87cf0f721dbc3ac873f1d764e146748e3786f638da674cce905ce06bc5a54e3780e6195c260836908260c941dd83b68b6f00cc2ff86090b6e38dc9ab8e791d570bc4151846e9c6f133c2db8e371d213a8e1828e649c6f17fc30385571c6e16ac2d892a302422bea748c6d91d5539363ef87518ea20d2271bce911c6d378e7388ebb1d263ac40e6803b06ea01722dbc1ad099e03046f193571cfa4d5c68680730cae393405285b69d434d5c686938b05c539369ab938500ce343404e86c30f721cfc36087cf0eb23a0c33b8e3b0a62393474fc5d71ce5393602a81c305064e326f1c4cf059e06ac2ff81ad0c0e155c9c28067013a1af43ef86b11bc619dc7268e91824239ee67585a919d1396e01a80849c9b17fc30385571c6f2bfc2d48afc9c170dec29e81c9253d379629e8e3a9bc701cc03386571d0607c40fa81f7005e06241db8e5b0776494c01c80851bc51a4605282648b07073434841ad893203042678ebf092e4e1403380331c1638dc73f8243013a1afc36086c30fc21f3c3dc87070da21bf439f81ad00aa160c75382f1050637922c1cebf057e19dc48980b10b060334723c5d71d15160e32f865b09fe16fc72241ad848600cc73581ad1d4e0bc417682831be906b673581810486366c033864d057e19dc0f381ed05ce16642c181ac9c6f01c493181f51cd605e40c482471cae072495c86b69c17133c1ff4df5a3fa073474e83051d15133e6fe84cf0b8d377e1f2832d137f0dec1b544cf899e3af40548eb7065a0dec6ef8ea91bea3a0401982f106f6133c75e832d07ca382c4df4e0d860a3a7a705c2831d7a0f9406080670eb21d6c3e787b90d821b4c04e823f1cda379615193391bc937d601982f105060304033926303ea39b40bc81891cb2072401c805d0d4a1f7c3438013023e38326efc4cf1d6e0dec19680a907ca030403381291d02090404e86c10f9e1d644dfc36b0d8f14c42e14129a4c607d47368189048a04a472c45b787720c942db411d823a0272267c5c7099e12642ff860907f637d423744cf9bfa133c1208e3709321b1c0338de501aa03041f4809d0d7a1afc36087df0fc21f3c3b786db0e0e1d640928e4707d2030405480ad014a3acc1bd8e0b1bbe079a267c49900ce195c4df84cf00e60fec01283b89c6f014c36384cf048237f424c806701820fa404e86c10f9e1d6471b8e478b9614c47598e4187d238ee1bd836c9c6f019c24c80c107d2027436087cf0eb21afc3f087070db61af43ef876f00a602a40528eb306f6382c0f38ddf024a384e00783689c1705e4008818106d64e447354ddf8cbe19740fb8ddf011e025402583d69bbf0fa432f865d07ba377c03f8cc70982104a267c49900ce26fc63084cf1cf926fe1f481fd1d651b1e09081231c161b1c7098033137e3aa417882ed05060bcc3858e4724023a7a363cdfd0d8d2c3e0fc888a8d8f1b1c24c8e0b024604840198de51d4e0bc4176828305e61c2c72292011d391b1e24c8657057e1b1c011801f004a02b40fa8b0e9c17048c70589bf1d524b8c74f4e0d80ce0f947068e81047e4b5a706c3e5072e) (q (ReplayFast.packedGroup 6 0x3a440d5853d03891d7e1f3811f00ce0fec753832d0ebe2c363638dde8ebf1d5c3ac87e10f9e1d8c36083a3013a0efc11f8ddb26be39e20fec3e700ce07f40d5809d0d821f3c3ac86bd0fbe1a941bd83e70e1507f61fd80a906f60f9c03383af013a090412281fd1cba0cb49af81f106d2374c0fb875f077e4d2c72d43af8d7e1b043f087cf0db61d641b4839f823e019c007832d02560afc0fe411f8182047a094c5c71d21047e1cf811f00660ebc09485c71d220fac9ab80671c8a0bc414182a31cfa383c1218b0c82530ebc0948033023e0e7c6ea8e911c8a3a34750c65709ba197c30585ff0cb6490c17682f10a060c1422e82aa9c8b0ebc1cf8ea49bab047c2e3497d813a1af436087df0f9e1a943ac870b80b616fe0038368875f1c2c08f839f075e171c2df8e90875f0dec1f3870b0cae04a4019811f09ba137c1cf80670b8e3a44267809d05c60eba385c70b0066195c094811f09ba19cc9ab839f00ce0f9c2e38e9112fa3a9c73f82f104860a0c1518b0d1c2125f61cf811f0252195c01984dd09be1c2c1bd85c71d220f9c033832d06d21d543ac87df0f9e1dbc3608413077e0e7404e9357048616e46ea897d019616ca720c6571b3b01cc1dc470b823e04a432b803309ba137c1cf85c71d220dec6ce83af07ea019c38543af87ea195c35e86c10fbe1f3c3b7875908260da41b683bb064a0ebc95c4d9d86f60e7c08f85c71d220fd4033832d06d21d643e786c10e1702741238ea2823f0e7c09483fd1d22047c7468033073e483408fc39f02520ff4748811f0b7e04a41fe8d9d023f0e7c09483f91c82047c75392071d39047e3858e41073e04a41fe8e91023e090c1bd83e3014a02b4033832d0b0a39140df817903da492c3844e458a62377c3ab82630fc207dc38381ea8e17390409483f9073e00cc09081231d423a9c17882ed24860a0c15182f31c8a1c2c7084ea187c6019c1cf812907fa3a4408f82431ba1391e19683689c830e7c09483fd1d22047c12183f907c6019c019809d0d821f3c3ac86fd1d46060429e8ddf0372462c753411f82520ff41cf811f1c824d5c3468e789c8304a41fe811f1b3b0e7c74883f907c633062678e591c8d133e11e82471cbd047e1cf811f26ae367473c411f873e04a41fe8e9107f20f8c03386070bfe155c2678e7b1982047c9af8e5d048e1a6494a4cc18cbe197403a83bf07ba330c66385bb1981133e1cf83e300ce00cc0908e41099e047c9af8e7905da0c1473b411f873e04a41fe8e9107f20f8c6ea811f1ba539061cf812907fa3a441fc83e31cfe39ac08fc247023d133e01a832d077e020c35a87cf0eb2133a1cfc0c1073d16ce02a80b0830b1b6c383876303090e7e1cf85b31c8204a41fc873d8b8e1cf21a4c6a70fc21d4c1a44e4187ce16ce32b812900660e7c1fc84dd09be01cc1dc8337064a0ed41dd85b30482019c04e86bd0d821f7c3e7876f0eb2133c7568d9b870a104a339c0730cae0ee419b8025076a197405880cb23590e7e33983e71d6616cc33982bf073e28226cac061259e05aa339c5b30482019c04e86bf0fc21b6c38387630ce636540c28eb29b2b19cc0948d8f0b8e3aea1cdc0670735363e1fe8eba8ce716cc1208067013a1b043e787590d7e1f843b187070db60afc09484bf0c9a39040c28d9b06f60da4383806700220cbc0f6857d2345126e0528262830b0afc12080670c9a126c3478585074a07b448581eb19d60eec2cf800d02fa06140c181f70ce6049403f91a11b1e365402480969cf74ae49514e41825239049748ebe9c8316cc1208067013a1b043e787590d7e1f8438386db0d1e133a2d9c12900ce16cc7208e7b18c20f9c39e4e7b87ce39f2720c65707f201cc1dc802f03ea195c1fc807307720c9473e84cf0eb21f3c360809d1bfa34322d9ce4107d639041248067013a1b043e787590b664d5c73f8ce71cf916ce72082491c86047c73d80671cd209242d9809c9d1b175c74445b380e207c40fa81f702f2062435e87df0dea3a2472a81cd0b6539ee1248067013a1b043e786fd0eb2396473592b91d1607340d9801106dd39660338dd1813a0b8e36087cf0eb2339a08fc07100ce02749a8935f03e207d40fb8179023e3acc35f87e10d161af43ef86b100ce39546ee803905c5047e033809d0d7e1f8434586bd0fbe1ac46e880391cb239ac6e9832d023d396629e81c90d6d374635f87e10d161af43ef86b100ce395c6e8832d006a047e08f80809c870924033809d0d821f3c3ac8e7f1cba4a5473e4e4182524ba475f83e51d0601c493182cf0356019c04e86c10f9e1d646738eba9c6f1b043e786fd1d0601c49318e71059e06ac0199347039205ec0fa81b1004600ac141828902323852706c1cd1bcb0a249164de187ce0f947594d978476091472f4ce99cd239f4744807103ea07340bc81b299cf0cb4267c37b06d10e6e06a81ad851249fa094c4cf035a0e6c75b8129018214e475488df9d86237c12183f500ce060435c853d19d21ada29cc0c100ce0afc761853919ce3b0c75b83f50486027436087cf0eb2365c02a86c30f721cfc35f87e10e0e37844df8531037e070c0bc828303da16ec1734de1848601cc32b832500220ee40f680a50b563a826cbcec31d6e0fd473685b78a7a0db2094c4cf035a3b0c1cd8eb707ea019c74080c10b6e04a47544ce9839a) (ReplayFast.packedGroup 6 0xdec01982ed05e6087c0f881f707f6027436087cf0eb21bf41aa85c3242e14c40e68ddf1cd50d5601982f1050602a472f8e4f039249ba10fce731cba08e40e686c71c8907161fd80a906f6044403381c506aa07d40c4821f1cce3a1c7298239039a00e408e421f86f604440338d97043d07161fd811100ce4e7c0e2809c86ab0fec170c11100ce39cc73c823b043f0ebc04e4111806604441f1865707ce0f9472484dd0ce63aca0b2c657057e19dc66e415b813a1cf435f40d7857e035a088c15b02ca00cc17882a30506481c167811126ae0e7c094415b822205940ad821f0b8e3a949ab811f0066195c75b84dd1d7619cc73e82bf19b21614759421f80ce05940ad8dcb013a0b8410f8ea482b704440b29357023e019c019865706f6132c2e38ba3013a1afc3f0876302b639e47488ea9075213743398ea682b71b043e787590d7e1f843b186db02ca4d5c08f80670066195c29c84dd0ce60da41aa800f02b514e608f80671d863a0429c83a91d79132e088816526ae015408f80670cae0b845d1809d0d7e1f843b1821f1cf23a441d48ea700e619c210fc11102ca4d5c02a811f023600cc32b821f019a02c448289630cee4da210fc6c30f721e5c25f816526ae047c32b821f0cee337426582bf09ca38e2170c5c702230594170920702223a6a1cfc0671cee090c04e86c10f9e1b4499c8e0882230b840b2803305e20a8c141935700ce0dec1cf86d91756161c1fc86750486027436087cf0eb21b4408843a9865a0ea2088c369001e0cb40888e108ceb059490386fe8b0f237c740439f8c120b840b2803305e20a8c2ff83fd08dd0b861708ea502ca4d5c1cf82e1023e195c75d8e7d057e0ffe66c85ab19b90b860b29357073e2e8c08f8067013a0b8435f87e10ec60ffc7548e9107f23a9c1968b7c87ff05949ab839f1746019c04e86c30f721cfc36087cf0eb21afc3f087070db60b840528055023e0ffc15f812b001e00344df81e70a6207dc6fd43ffa6ae3a041fc83558d821f3c3ac935719ce39fa170c37b073e0594033809d0d821f3c3ac82e11756161c74c42e180ce027435f87e10db612fc1ff837b014a02a40b28055023e195c17082bf19ba37bc659812b0cee3ac406780d3066e37e41db804f06aa03fa170c6c30f721e5c08f82e11c6d161e02a829d038614c41b6439f82ca4d5c08f80670cae19341fe83fb073e3a946cc8e7d1d6e3acc15f824101af336466e809d0b02161c33a86bf0fc21b6c06b812a873f019c35c809d073e35cc1208e989ae705949ab839f1ced1ae61cf83fb06f60ebc74c439f87f60ff4052816526ae019c1cf81c5013a46a471f82411c710e7e0b29357023e019c32f865b02ba13fc0e2809d073e139475482411d010e7e32b8cd51ae635c40f182df1cf1071636386c10f9e1d6435f87e10db6377c4df839f1d4d059601981c502ca0f8c1f38ea11c9105960b281c500663a8416786b9025105960b281c5006647ea35ccdd52486197c32d84ff1aea1ae26eac03305da0c149218e3c9aeb047c32b84e51ba905966ba81c50db200cc17683051cca00cc0e282f105060bb418282f32486019c123853d013a374c35e81c90fbe38f472886ed26a605926e9d285013935d60e2803305da0c1474d81c500660bb41828d751cc935de11f91fc9aeb07141fd803305da0c140338d75047e1b1c74e832d1bbe00cc1768305023e019c3ab87e10ec60e8c1df8e7726be37626bac03305e20a0c04e86c10f9e1d6437e86c7137e00440dc468f8a7a35d206cccdd025616042c3867501af036406b91a0838b1c643478e67038a047c6e985c71d223a9432b86070bfe14f42ab8d759aee16ac6ba4dd3823e019c1fe83f91d4a3a44753853d065a377c5be87570e7b1f843b1468f8d1e1c661f183e70e791a3e0e2868f0b8e06ac38c4d8f80e202c238cc6570066171c033809d0d821f3c3ac81fd0d7e1f843b187070db61af43ef876f0d4a137426f8e691d760e6c707845d1d6a0e2c20983bb0e323acc3afc07307691c6608f80670ebe0efc1d48ddd26be39f20fec37b03f91a3e0e2806707fa0fe40d5809d0d821f3c3ac868f1cd2339c735468f80ce027435f87e10ec61c1c35e87df0d620fe4054811f0d1e0dec6c78eb30e320e9c1d18585000e374a347c067013a1afc3f087630e0e1b6c35e87df0d4a0ff41fc811f0d1e3acc38c875f07451a3e033809d0d821f3c3ac86bf0fc21b6c08f868f057e384c095468f80ce027436087cf0eb238dc721853d26a24a7c6ef81c91cad07160e2868f1d4939261f48eb68d1f1a3c0e2811f0b8e195c30385ff1d6e3aec2ab8677255a35da722c09d0d7a1f7c352805d000a1ada6edc0cd02dd1a3e0e2868f1d492df61d483a31cf20efc9af8dda8d1f071408f868f16f937566b985ab1ae12df608f86571d6e39a475d867719ba0afc73e93511caa07245be468f87c602a403383fb1d6639a4122809d0d7a1afc3ef87e10d621b6c38387630e320e8c003868f1ba739f49af81f11bba07dc0424719848a0294054806707760ef41df8ead1bba4d7c0258e7d0e32024a3afc067000e1a3c02e8e7d03924d4472a41c5838a171c0d5837b07ce019c04e86c10f9e1d640fe421f8cb6197c27f811f0cae3b0c7248e3709ca087a0fec36906da0c941968e4125723afa0e2c37b07ce019c0fe8e670ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x44400686070bfe386c7158e21039a08e40da86d90aae0fd429e86cd113e4b6a094c033248204440948033035b0bc414c800d1c4904a60948355017e02f4088800d2682385a094c03302524904088803305da003470d823925f63882094c35502ca0444167800d1c4238b470d81ad07c60fc409441ad839a0034716806b022200cc04e92db0d82387c3e786fd256e0bc20b2c111001a00cc30585ff05da0bc4182930905550446088800d06aa389a088c11102ca37f432b8073006617fc3048323038a06b2191ce850359071609a802d07720fe423741b5801a00cc1fd8c611c8200b419b92051c5238847158e1b1c3e00ec1ba80bf039a017435287df0df64bd20b2c11102ca0d540d6c00d260505960b285c683574e7c3808e7282cb04441fe9399001a03041f18e211c5a38ac11d806b1ba10446006863b0066195c0b281111c4e3a44037813525de00b40d580690486161475383b91d4a0f8c0608e04835706d4088c1650066197c32b865d022206ac9ab9241035a01cc1da83b91d5e16ca0d5c111001a00cc32b81c5035601cc1dc8e2b005a04d20d5c165035600cc920832286ab00cc9204323801a18ec7198e1b1c5a06b403583f126a24d7c70c8dcd02f6072405a85a90d6d07160b28111001a00cc32b81c500e60ed41dc83bb005a0c9419b92051c5238cc95a803b06ea0fd41b78e4d0ea907160b281ab006649040608d91001a38cc70d8e2d0a7a047a0d6c00d1bad04461f180ad015205940198657018204440d693571a1a071474281350056033c73e8e0f00d20b8e04e81bd0d820a0c93e41ad822205940d580c107c602a40198657038a3a1409a802b019e07d473e8e691c1e01a40d641c5801a38aa088c0ad01520594019865705c604d401580dd03ea343408881bf0a620c8c1fc837b01820f8c054811f038a37dc034803724290c8e0b2939905c504460548657006604d401581f5019e3a1430585ff055e4e641fc8d0d01820f8c006863b06aa0c8c034809d0d821f3c36881110a7a38541d4c28902150d562ff86070aae03041f180a9023e3afc73581c51c22060403482892506325a191ce830a7a3972171c0c107c6003431d8e3304920b8c9ab8bcd013a1b043e7875917b50b8e0068e3304920dec06083e30c76386c29e832324f60fe41714323801a4d449af8e191b9a072434442e3801a38cc70d853d0bfe181c2ab824901820f8c717867712ea07f604e86c10f9e1d6471d4165801a00cc0b292411c4d05962e38165001a0f8c05680a9018200cc32b81fd1c5601a41208e85026a027470780cf0d821f3c368810b06460a247344165801a0ff41fd85ff0c1205947168e8508dd0596171935707c602b405480c10066195c0b28e85026a00ac06781bf0a62377c08f875b04821ee470186d3021905961719357001a0f8c0608e1f04820592171c00d07f60f8c05480c10066195c1aa8e6b038a38b4122806905c50d561f180a90066195c1aa8135005607d41d48241075f091472e43a9865a01ac1bd80c124990d5600683e30182386c12281648647003401986571c563a1409a8e0f0056033c59c810a85c73a1409a8e11019e06b2170c39f00b5087e92886a4836b003401986571c4e39e403781b483fb003401986571c5606d473e41c5801a00cc32b8e2d1cfe06d6940813482cb1b1c08fc06b0d32377a006c0c1001904469648e7081af01c404e86bd0fbe1c546e986b7050605e40da81f303ee096a006c7190222035c00685d71d750446088800d1d11035e006803301ae0bc408f82991d35047e0888e8900660bc414180671cd2073411c92db013a4b5473e40d7801a044408f80670cae19340b281c526ae171c38083fd07f636647598eb71d4a035c73e41c5801a059408880671cd23a9412281cd013a1b043e786fd0d8e39a494b8ce882cb0444744400d8222047c32b86070bfe0714006868d0646155c2eb868f1cbd00360e2816526ae047c088800c82cb07140b280670356027436087cf0eb207f20e2c5c702cb047c088816526ae0714346800d843e2e8c1bd8067013a1af435f87df0fc21a9436d870706aa003415f85d71d21003608f80670256000c006805d04a6079a10fc65726b20ffc74941c587fa059401985ff0c123aac1fd811100ce07149cf809d0d821f3c3ac837b075e391c75341c587f605949ab837b05c1059608881c50752019c019809d043e1b043e786fd02ca0bc4191828325b24c620b2c111038a0ea410f81df00ce02742ff86070aae0dec08f81650996133c7368e671ce20fe415f82e31cf5132e2ff86070aae195c72f93591d2614f466b416583be04441d4811f0996133c73381651ce1133e033809d0d7e1f8436d86bd0fbe1a9408f811b039a391402e853d00063a449b4812a89973a1c0b28e92875306ac2678322843f19743308111015207141aa81f103ea062411a802f00ce027435e86c10fbe1f3c3528759043e0ea46608ce71d7d0ea632b83b707a2175c6f143559d3e3a0a10fce5f1c9e382c74941c58222087c0ef81c5162608fc72f41c5843e00cc0e282f105060bb41fd8067013a1b043e786fd1cb237d4735421f838a0fec054837b0222019c10f81f503120d541d482391cd6392c01c81d300ba1a943ef875516190ea60888e5f1d16393c1968039039201741cfc6a50fbe1d541b443558152) (ReplayFast.packedGroup 6 0x194c24e412580ce0492042c06501090226032808883d301a40f4412780ce049a095c067025502060328080874b01ac1d243a380d60e8a1d3c06b074d020e0328082810f0194043427f8c3209fa13ec61904f90a0630c82808877185c21d443f8c2e10fa21ec617087910e630b843884f7186413d46398c2a18e233cc64f0cf10b0e32a82c28947194c251449f8ca6127a164c65505910b1e32a82c6858b1954162463d8c2a18f221bc617086d19ee327867a8cff193c33f41eb80d207aa3b0c7d70f911d663eb87a68e5b1f5c39646df8fce1b7a371c7e70dc51d5e3e787808df31f3c37c47558fbe2eca343c7df0d0d1d3e3ef87608e9b1d3c3a6473b8e9e1cea393c74f0e4d1c4e3a787128dd71d3c37547538f421e7a3a1c7a10f191d063d0877a8e7f1e843b646e98f421ba239ec7c30f651c7e3e187a88e331f0c3b546978fe61a5a38ac7f30f591c463f987a48e0f1d0c3cd47018e861dca37fc7b90f051bc63dc86f08d171f8434546fd8fc21d4a37bc7e10ded19663f786588df71fb432c46df8fca196236dc7eb0cb11b663f486588bfb1f342fe46d38f9617f234bc7c50bf9004e34b80128d271a4c009468b8d16004a343c68700251b4630c92f2832718ac0c946cd809a47321d8c0730761025e0368096812701b404941bd80aa06f21d9c07307650ede03983b6838301540e041bf80aa06fa0e1c055038507ce03881f2895b195c25644af8cae12ba258c657096112ae32b84aa8233014c08c409180da0242047c06d011d0256036809481d701bc075412d80de04b2099c06f02651b1e1cb813083eb01c40fa46c3801a36fa360c00d1b791afe0068db88d7b00346d746b9801a36b2354c00d1b4d1a3e0068da48d1b00346cf4689801a370233ec14900a648d233ac4e707163652339c7230ce31f0c388464d817e4af231dd3351805161e02981490231160e2d2822c8a7312248db44cf899e04e409b8fa6899f3f3c09d9018899708ec06182f504b507b603482bf03da0492207c5a507ad0c8e033832287730534278816e864704ac0f6c1c503d90b9626e84270961071633e86de835b1f3c354805883571e643a041358e861d9a098c18500660c1471882ec813b008401581bc80670614019931b001a36ec04e813126ae06ac019806b1d0a00346d992c31b4e4bb46d280d12482054c6df83ef247904c60198e850c1617fc157865b0cc2027419082b281af0344085409d81ae01540198e8500de195c30585ff013a051c09a802b037a46ac154409d813a06b2094c2330196099204ec0330236027498580d726ae00cc0068dbb1b6207142c28dc2813b035c019800d1b7607146e1800d26ae36c42c283f1048201ac094809d0d7e1f84383876305ca04c40fb81e9002205f41d28dad077e4d146cf42e58d861ee439f8241001a0a0c17982e50cee36fc0a99240838b01ac9ab805500de195c6c981c50a62172c0df80af005604d206bc0332636035a0c2c00d1b69035e0d680331d0a182c2ff82af02364c2c742806f001a195c6d78dbb1b56369c122806b0512035c6e183f10b0a36c4978935126be07d40fb8dad1b3e00ac05b803f02ca48141ce8153191e19dc6df40d780d6003409483e5013a1b043e786fd0d8e06e40bc818103ea36c2019c1b5035a103c15f818501ae00cc9ab800d0cc2195c32e8db307720c8c2678b41194609445d38db5045a061c26544cf801a4ba48d343238066198432d831d0996006c9ab8323019201b4330865d0996061c116808e899701542ff8609037a0a749754323801a36cc6dd86610cbe195c32e82311b3e07ec5d48ba707ba0c8a207c03326ae04420c2c0d7019a061413243ff829202c20c2c00d062a36d206bc1ad01b200cc06b9357001a195c6e18db107e2161415f8cd9030a1f843ab8db907e20cb467585b106dd035e97480d6838b00346d881291b72370412083e5065a0de494e40d7801a36dc0199357001a36c415f81c4806706d40d6803301ae0ee60f883b58bae0eba0f8c00d1b8505a6272816883cf00346d540d7a5be1974330803303ce01c40f881f5031208d41da80c90046365c03392dd01620ff41d7807103ea06240068daf234e031c96886c701ad0ed601981e700e207c40fa818903ee365c033800d25ba36cc0068daf1b564b0c96882f5242d079e96f800d03ce36ea1d7c00d1b650d56361809c83cf00cc0f34323873a2e920f3cd9700ce00346d78db11b66031c1f282bf0302027435f86c30fc21ee4383873f03ce07dc0fd81f91b3e36b40368049064603240474323857e003432f86570cb636ac0e282f507fa137498f8503051211746d341c58cb6197c27f800d0cae469c6df8dab09ca33520dac00d1b5106b60068db6806700346d4800d1b6e019c019807103e207dc9af93511bc200346dd800d1b5e36b46cf8245007e0efc05d8165a54a0212019c111006605946e7871e82cb003430385ff1b5e36dc6dd8dc3057e16142ab85831b7100ce2e3800d1b520ff400680d9006636fa06cc00d1b7500ce1f1811100662f3406c87e10d7e1d5c3c9809d09320f8c0068db9065a059426440d98e0e1b6c24c800d0cae19346d78db71b1a060415f80d903d905962078368825300340628daa822300346d840338066090411f8e6680670ebc73c400d806649040198111018206b41aa812902ca)) (q (ReplayFast.packedGroup 6 0x3e5a8fec61505ba1e3271bce370cb147ee310861f11d947ae8de86d0a3d31f4c8f786d090ab215442d8621033e1b4439387dd236d214e42982b8a3c718848e6c6152399475e98791b6a3a3029c03982f10065473699691b78ad218e282ad05510f9370e30a84750df61b643a08dc29feb105c21c48539d6e214c241841f0c5611aa756c07300de12d48db48539036214c40f483397b6239240dc80b103603dc41948539016208c013801701fa00a40de8eb710a609b4037881b107209f4090871d1fea3fec39882890589214e75f8027002e03f4053809f096605bc05382f110a60b7475651c98872471613e91c38e4e1df28dbc421096146ce00b80290351469e132822a8a8315043094e1d8caa01c403782c91c3a1f5a8d1c73d0e6d1f063e086daa34308c48c9c09f04c936361f68d8ca317143430951339b6e162a844c5950b3624fa82ac12112b53fbe32a86de9d4319547504ead80da01bc755ceab1d593f463108fd09f93415409d8fee9d573aac809813b1f9140668eb87f69d5b3ab48444eaf8e4e3aba800c06d00de421c7db813d1ffd3f4614991df1f9f1a843ee4fb98b3223ba761c26b23c13afe039806f1d7b109c2584ebb806a016c99d877a8f871884136827d0f860a4a4a5c94b08ea25aa75cc62104da0b448f44eb7804e029c08c469f8d3e10e2324c62b0c913ad604f82629d671a7436d4dcd9b9a1b62758ce21086d3abe3ee86389d5b400409e8fb89d5704dc09c8fa09d5304ec7e84ea7831e06fa752d22b02153a8e02580929d4316640f087e30e620b0a74fc195032e184a74ec187037d3a6e19c841f0ae20d9274cc3f125293a4e0ec910e9d2309149504e8d82a204b2745c6230cf50f3e25d83cf0cdd3a26066814d01610ba685d913d22a6052c18582e88583195416087c68fe31fc43e84e87882e127a742c05308cd3a0e1df83bd1f453a0630a932d231939fe12a91a49cfb36b42c54e7b8bc21a743ec4e798d0218ac24382b30c9135ce1f3837b1ae60db273bc3bf010539ce24c83a29b3f090c05d83bf0106367c3584e718ea61bea736c43508f539ae06880d51f2539a607492029ccf1d1c17c4e5f80a200c272ec17d03fe4c7272dc52d0b42168c04b4e59846e05f40fc81e89caf4a1c08747f98e861fe43c5873d0b5616242f686789cab11fc24283649ca7474c3a44e5183c216ac8994e4f8ea61fe2726c6830cdd392e25c844c820f03740964101820e00640804e498b5619ea722c5750a71390e226860d0a4d38fe39e8dd89c7b10842264e39891a386271bc6eb028538c62d1866e9c5f186436d47698ed20f2a714c04b07a2389e19b83649c4b09a4393827a9c431d0437d4e19896a10842274e17883e4c026ecc5951bb1385621084529c230b4c1634e0f8b361b62705c35d08a516362cc87e30e2a1632704c63308dd0aa631982a89c0b0d64701c41f08a137ee34284f89bf309a416b82929bef1834294852700a20ce41b24df5883e113a6f7c35d0a59378e39a91d3260d378619f852e9bbb12fc2564dd98b5616326ebc6e90df51da638a87689bab0d648e84dd38ba619e26e8c4c10941373e3a087db23bd37363bc84389b9718748ef4dc3a61e10e42f791de9b83370413e4c038a22300a6e0c5f123bd36fe21384ac9b7b4cf417c4dbb84aa08226dcc0f7028536de39e86da9b6b19642f591de9b671f8c1358731059136c699686369b5f09ac1644dada61e1ec26d5d32d23bd36a60338065028305840a04da7a61e477a6d2c4170945367e03583f10ea9366e03680c90161366600c81a89b2f19ac33683d69b2b12dc25846d38a7e1c7c3694d93809602426c8c75f1b3a0cdc8d64d8d865a0dfc6bac36b1ae7087c02e4ce999d23d541248f5c8f371e6c8e1810a9a1b0f04020816499d308f411d8f7299cf00ec1ba836b043e016a66bc4b30976480c00c80909983136421384aa8a03053c071812c89f7140433284fa9947053c08c4c038a1e00c25edc427096613442554bcd81ba051c0964bb3817601041e380849757088c337431386360c4c3374ba3883e11325bec6a516730fa43aa4b138ed62c3601580fc937f0c3c3374975806a0e141e3805b12c74cec041490582ae04621ffc05307fd237e12192a0913f12f433747f382b246ca349c1670de21a4a3f7c481083e47e23f6c32706d11fae1fe85c88fd34b3c0b347e784d60b0a3f2c3c7010508a68e08692844f08a4113866e86130c2415e47e18a6215da3efc3090cdd1f5e39887e28b7f1d5419986a526ca16fc02e47cf821a495409346c9a4b61b22011c02303511ea69148d768e131ea4384422f8e9a1962115c22f0cd608aa3e6d22f26711f2e04081ad835a1ad23e4c6590e9a0be219dc33b0672184a3e2c05924564ce23e1c7290e391ee6904867883db04ec0f647b382f6080c0d147ad81b64d3a3d4d2d31aed0ab631982ae83db034c0f642a5854a181415642e380aa0b8a0b2c06502c91e9e32792b08f4b02dc953411f87da047a0f6c24103d91e8603493268f3f03046cd439b848a0e6a3cdc3ef25251e6632792ae8f2f019499f478d8c9e464a3c1c55923911e061f389be8ef7019472d47738caa478a3b6c65525c91dae02681a88ecf193c8f54763871647122c8c6510b211636328858c8b1f19442c7458b8ca2162a2c4c6510b11128632984a0893b) (q (ReplayFast.packedGroup 6 0x24086524f8a1a14a27a4c60d0c0211aa750cea11e9149062bb850d0a59379605085a304c51e9603387a48aab09146f245518aaa18042a8508d897a37d27decfbd211a04ec7e64fbd827a04dc7de4bab87a62eaa91dc7ff0ea948d620f84bd1c1548c630e8678a45b0724406522b85a647ca914c0ab0042480a913c0ab243b0c0417752198fa647bc13d4f0d9d923b8c76381391dc13b267648ecb02763c32764c13d026e3b22401c06500d6200c76a83d11ec9485e3fe923ca41b456c7b152079ec60de47b451fb9df20de47784d75802200146ba4f0b80a63c2c1bc8f089e473c8c1bc8f1ca0d741ac2448828a0b341ac24491d110513bbe777837b070a4162777cef106e63bba8fcc48920d5456e1bd838522b50c8e31682b1064547ae3158646a3a3103441d51c984ae0bfa673c32719cd471e02a8f43230f431c0e990f8a25b0154880c37707163d0a87dc25711b943be0e381c91eb141ce05680ab00a641ca84bc05320eb107c235507388d6109c26e506b9d0a02b4055805309ba18ac82ac42708d540d63418648a003008400a81029fbb02ac050816e9f7316c433c4fb585ae1d9c7adc2f71d7f1d343fd4ea1838e3d6a73ad1ef04f939c605082649cdf410c77481d12051389e8e193069c4707340e490d49c3b07344064e078b4614ba660c05510bd1c2e355875b06f61c2a34ac695036526061e88973866e0ec24afc0d30276049a4a8c1910379126624c812a929710a419e8612927f08fc0dc43ab896e0eac66047cf81aa04dc3e7493787f60cf41d94907905e03dc40b48ef80aa06fc01480b091d3187c31b48e5883e238e319861291b71a148e348cb8bde17c48e448bb884e11ba448c595098222442fb85ef0b12488433c4891898216543fc88909163187431b48398a1a20e2451c5290a4e014471348958c661192448c4c1093921d62d485070b1121b61a6835b0061208e16b82f884ef012c04b40ff9046214c05480a701fe225445082f10b9622ac16e85b122b103fe07f827700ee23b443688230caa0b2c03680710b4623bc11888bb0b2a092c30c87c084ef01dc4118655059601b403882770b4625c411988cb0b2a066c369c61923d509de411826d10a601dc07f8875005206f432a82cb23a202a4036802700e2189c0d785a30b8a224411982770646148c2ba851b0c26105445185a90a0e39bc36948a3926e3cf48828375220d2246315887581fe208c03b82cb10a602a403680710b46171411882330496066c01481bd10ea25cc47888a512f606bc2d4911090eb47ec31c87d30fb247bc38186d11176232c8c3889090db16a447740ff90a6156407f886d064621d443ec9730abe2292436c0ff10da21d62b4855b114121b607f886d0c562292436c5590ad6157c4b9893510d31a0c29c40ff9046214c05480a701fe18a4178886d11e2260416e886912f521b60548569112a22ac16e88a310d3171c2d5915890bf14342a940ff9046195403b82cb00da01c407f86150ad2168c4518233112216540cd91ea81ff214c2ac83231046195403b82cb00da01c4478826d0b4625ec11988d50b2a066c30c80fe90ab18a4191c6830c8d03fe36c91d304f501de03b80ff121e214c46d86211d6e2154167920d0c421854458920700e201bc3e987d10e521b7c32985f50ca239d47038e23052208fc0c080d50645215603b885311b622c475b809f0052225c12981bd04c620ce83a90f7051244e240fc61508f236aa07fc07711b6214c341881b0c56191c2b78907116202a404f807300e2225c1318253035e43ec877890b0b8a1614880407790a603fc342807b103e01dc05480a700e222dc17889810b8e41cc4bd40ff903e09b403b80ff106625ec45b859903c23ab44af8e1d0242220a419c07701fe22dc40f895112f620cc4c048398ae2149a419c61704da09c616e8ea081ff214c34181930d06214c07f88791066103443440ff90a6029c04f8027002e09c40b780ff2002048441c48338912192240dc02903792056039806d0b420f72138c68310a6029c04f8ebf0cda0bc40b7831e840339c4274407b890e192203bc85300e6205449f820110be23a440d883311c63ee430a86550242105c3f187850e2a369424f83ef02423ee4036806300e201bc47781e107423ed470e807700f617e4138826f0b161a2c2d7924490373ab4472812100e201bc84b81e111dd080675b8853102a24fc42a886d0402167475688c90c2a195432c872710364c1a100c61500da01c4014806f024209b432a90971f6e41ac10086590e760b1414481bd212521b6756887910ea252c429807300e21684436905510f9252e25c885b129609b431086150caa196436f87270fa61b4413e91df0c72066c07784710ab2113c306852890ab20544298855109207842cc826d00da009c00b80711c3a3f7409d80ff206941ce16e8e50a0ab07841ce912c8bfb17f43a08436927f24fc405494b8b3221f249fc81f102a214c75b862109be185432a807300da018c038806f0b3a1b7c3e991df08f224fc13681e11d42425c8398fdd225a0b6c03b83e5247d24fe238806d00de252c49b8ead083e41548fc893f1f6d48568f79306a42709f4908c7270fba477a907c06d00e2168c118520da36e225a904c26904f9481e2cc890a9c2f12e470b493f80fe24fa40dc81b1d5a20e2902d00b0272) (ReplayFast.packedGroup 6 0x3043fe82cd00b21a948ff8805222608ec3aa840107ca20b40d683d122312016029805520e2148629082830215148618382b682ef08943fe8521060e05dc278838d00aa44748a6917d047203045be864c8a43148402a838d223a45348b8823901823832290c053071a41fa1b3c08909de008c05580a102de022401183670d7e02ac05084f509ee148478746c98b3e1b7a290c08900460894406852105991ade12a82fe89df0e141c6917686cf0e2c1c29174844b0c547384023811205d41b390bb09de42d401182250683028400a8090844b418411286bf0d6e0f4c402402380a641b40688055215e00dc1b88025002a3f3403280b50d92250c35a8081010607dc1dd8023215637ac0bd86a70d161b2c1a080fb217e10c41b249439f9a02d402a90af006e4b3402c8deb03a242ac8608523100b0e1485f46c9815600840968fbc89df02241b380551c3a42ba1b3c807004202ac0ba8089070a04b41b3440588920d92201c4b707b90d9e09b80bd0d7e028402a80151f7a425484d90a301220f4c1e883d5214a1adc03583e52132193411c9274859b49a48e380d783924362011c015004502260ba8f6301123dfc1668f1d06ce137c0298f0901a2043494686ef0dae1c1c35f80ab0142008400a80c502ce035c09e81371db23c4c048808f2406335c2d284950cde13bc7c083b987d213221b3c0531e1205d47b182cd1e3a0344086928d0dde03142068167027a3b6406280531e12034408691c100aa3d0c0508015011e0d9c7a88211081a10147ab880504720d521b3c0c500a63c24068810d251a1bbc02a8f4301560084034823f247a100c7838166863304f405b8082859b02247bf80551e86014c78480ab014200841dc816d1f020c541838f571eda031c1f4839b06cd02261b880ab0142009400a84710d9210c423984351eea0d941668089097605ba166c05308e202ac010894d10763c4c8bd846681133bdc35f80890cde0c640bb84f31d090226055802106220d9c0298f0901a2043436786b3004a00541b283bb00aa3d0c050806701123b64714808f1efa086411183e51eae3794063923e811300f409d808903ee0b32364c0ef015600844a286c924063c4a364c0ef128a1b2476c8471014200540489001211a250c09088fca0034234437494d9e3a04dc40346c980a63c2406892291e261b24800494588e2014c70c846709a241644a284791299400601e813b01f53dee012801509724952787d2870cdd035e0298f0901a201547a180ab1e1e059c377928d01ae0ea4141921d1ed93c3e05580211e0f04dc1b34efb8c1a114a20cc493051f12f420f845282eb10641478efb051e10640ba8da11eea0e0c7c14da186f22f661b98f7a82eb05d425f8053051e3bbc93d8da106e2190c8da844317b13bee7b18ef386e63d82746ce8d1e1d3b8602a862f0aa5379611c8de49dbf014c1b98f069b430a3c93d8da11ddd379611f8f4c88330e1420c4da38406021220cc37b051e49ec0ba838d1b460fa4029841920f9368e7ee8ee109ca20ea21dc50d0a4d106623884df090e11fc425882f0c7a1f4c3bb843b0832105c220c10d0823132438386d6851f49ec147841108820dec1b88025002a0d9422591fa888300541b88025082249ec800864306ca11040ba84bf00a62f6623786330571104693d8021002a2f6420849bf9bca1ade7388317862e26fa208c175051e0fcc800927b06e20dec1bc8ef906ba104426f91b48823368c2918ee508221ada6d1c06500d63b1c1e88ef28d6f0154773817b24c2014c76f92a106664b4c38384cd1b461adc0dc81c705123ba49428eec9b4702b429885b10b923bea147cda3051d4a1e188816ca50b0c147384da39b4649ea941c0530c1a1804237527d8e4e0a02800d27b2002112c775837b2091400693e837b20014a0636b8707099949f693d8da3209140068008eeaa4f705d425f8e84a4df18e48f8827ca4db02ac34282eea40302b40128e41240200ca916d22d24cf0dec93350c7847e4a5a0d6d269017e01548638fdb0072080c0d6877aa4d3092c0e691c6a2970e2c8a55267871645820bad25b02e9498e3f89312a4b7008400a80fca4ab12ec1b2522d9ec60ddc7b34367825a3c4a0d9c23902f6080c0b2808506ce1ad496981b2a44f071c4065211883e392a8bdc4d1240544b62ca91bc961f2c3c08850618142098a811d211260d3bde01280150b420d92770c37b217d368e22590009b4311fc80049658be209f244ec055225a446a3f0c38b21d113ae1c5838d22f505d68e881751de20e341c5838520be418482486431096385c417884f26261f4c3bb843e851f3bc41c690611dde01548168523245a408a0bac37b02e90a1e0e6889c82eb05d482c848724a905d677b840d06ee015477380531dbe3bac3478ef508ae116c0ba84d124b613ac2778ee3018a3bbc8fd83e724c2147c914866f1dc2019c06a839b24fe3bb4141922682eb3bac1b8896d23f60f9c1bc81750fc22014143896482eb02ac05080c5018e3b8c774831502e90a1e77592611b46015477380531dbe36843478287051e3bec1338540a4c3015477380a1048a08e477693611dd10a3e950929b06de003c198832f24fe0a3c93042878a7a091c950929b06de003c198832f24fe0a3c14392618c6e1a5c3e8525b89e249561bb8ef4a4a71d6c94d91c12542)))) (q (q (ReplayFast.packedGroup 6 0x4cb431e48918c9e1944623488f88ea279233ac0c10ce91c2e060870a90eb03046b9411f8182047a423c03f1b4520b62d588908ff316543fc45b787ea16da3f2c0bb0fc9203605d89748f4309043d04797806a1e5a3c6c6150f1920160a9830a863300f418c48038b2a21d2400c2d70ecd1ff60718ca28ef702d43bd470f80ce01ac7168e2b00d2387c9ab8e1b18c238cc30385ff0e1d1f8632b8133005a48cc0578d9d02a200ca03dc68100f5148629e85208f9712045d147b380ce01a46d7470f8a7a155c421458d8b1a1c3a3c1c64f0ca625822c6c58d108d1d8e07782808e2f4c3c31c458d8b26163403580690e2e37642d188b88e2f164c32886191b6d1636328861900d601a42c6806500d2466c2eb82088e1f1c3c2d188ad04a6223a33ec8950cf91c3e46685a3115a164c035806500d2082438787151bb2235a37cc97d0002002c17046f7830e070234ac00b06d11a2e6d691de8c9b184415544cb83f2132a2e0c3fb0b9514866ba869489ef0ff40ac84dc89eb060449f44f185a2058480944eba2d245bc2c2912e888316745e444059f924282174c2e91d524242200c4b9089d0f561bd84ee879f0f3c69a85a91a6d0f3e2d885ab1a650f36318850d0a990ea62ad856916b50a1e143878286830a1c3b18f8a850f0dec2754177806a05da12dc421095908960a9810683cf02ec1f581648367145401841b18c3a2edc33c41ad831e07ca0bbc0b50f95035e8c381cd01ad05d6317854c81271804303860d011306440df402382de236c0b64021907611d4835884a80274744009808900a63c2c01180210126148c77e409380a6004c0448371044a1aa401180211ef626fc7808055244e3bfa010c37b1dbd004e011837b0025005625e84528027004c1438225004605d41b88093002a05dc249401581de02ac0508021002a107c22984bd096a05bc403920301223b220bbc6431b41024e1438093090e212a049c0130ace0a1c238817501a2008c0778e17105e18f43e9877706e60f9c02184df106a13442208f788087105c21b40258cf246448ef4013850e009400a840d107639540ba8013081a0314068835d021a4a34377890702cd004e011837b06e20a1c0ba822501de06cc0098fdd03ce3c8c765864302ee26fc2498f19018e48d402a8f170472028400a80930a4607dc78a804302f6071c0d186f50df2491c38b81b104b60a0c17982b6802706cc011828702ea004c14384f7044a0dc47bd802306f20dec0d683411db906b690081ac8683089490083408027009400a8e5506f63b2c1e8805500263c5a0d9c023050e05d411280ef0366385c8e8436781de385a1a0c0ab0142147c78741b3817600f403a837b06e202b402a8025002a0d941dd83411c820f341b383cf0a460ea478b8f15137e3c640e381b2875300940568e41015602841d443cf86e20dec01280ad00ea0d04720801506ca0d9c05580a11e460ea627b9287079d0d9e1b884930c863f74791434186e23bdc012801506ca02ac05091b1092605bc3218f2280270f9c06880ad1e3e3c8c035832d0a463c54021817b00264d9474c836f0b823c92185c4a924050ba609e81371f810a1e044802306ee008c1f38175050e3c8402a8f47044a0ba414182891ee2008c1b88373081a3ddc41d8f7b24da140a17ec0c324790ba63fe80d105d2031493f42e980aa3d1c11c82451eb24a147b84287844a008c0ba837307ce3ddc17e828705d2034493f806500d63b6c7c383d106810ba606382e8850f02ac141822502ea034401183e7050e01547a3828905de3dc217ec0551e8e08e4174d1ab1eb10a1e02a8f47062a0c1c7ac8f710472031c14487fd24fd0896011817501120dcc9038f61044a010c2918f2c844b0c2c1dd82fd01120dc40ba80531e06034401183e706e63d841748f53050e1b3c3598225240e015479e818501420d9c77b85231e5a05ec345832d1eca0f341e883131daa02ec9bc808486cf03bc05580a11c2e05ba185c08906e205d40298f0301a248b401183e706e63d841748f53044a481c0c280ab0142009400a83650892147c189816c85fb022401183731ec201944018ed507760d02174c0531e06015479e8239018e485a143c08902ea014c9b98f02844b022401183e702ea014c78180d11e361ff4062840d2472015479e80210dde4a840b38245026e3a347af4177804a00541e9840481130dec011c08902ee456c044817700460e348b2402382ee022402a91070182008c352830a804705dc044817500a641e40688023044a030414384f122c60fa417e82cf02ba47fc085828305d2015488381cd047248ea185cdeb0a46439217ec05320f2015488382a522a60914144880124fd0a1e0bb802300a641e4112855908e201548839059081a25b414382fd059e0a2415288e685fb44f40ae91530616246c17e82cda67a18f2143c08902ee103402a8287220d0896044926702ef008c044822502ee452c0bb836702ea022401b80a1002a0b34275889d039a193435386f70a461f840bd81a303ee023a166c4eb006e22740e6864d0d4e1bdc29187e10f660e2c7f841ad8156028400a816d02de023c04884f507aa236a0bbc08902ea008c112836702ee148c1668643006e014c06080590d4a47fc0d68e1d20ee03441d48521228906b60bb85230c86089401b805500a641c487c80d100aa) (ReplayFast.packedGroup 6 0x48c2993c9c708ee270a992ca4308ee28a2991c62f0a9d4c86235890508c905de1018176a63f12fc400531b890a0e4a98cc6310a9d4c2e32786511ad54c2616b82f6a60b16ac73d88b0a6070acc3235301897e13e295ad2b50fc54bfe75f867aa5fb107c97d51778dbe45da97dc2691fe24be623892e7089d4bde3f78bbca4d3194493452f58c5e184c0d9c51303654bce1a78452a5e317ec24f4da18c3a3682977c4811be94bb63c28e86a5d74ad438e52ab8b564aaa973c0ef23c14b962418df4a5c715cc29c52e18c2e080296ec5ef093d3b7636c91e10ef23b72325c4890c954b6e36f87470d6d4b6630c87a70be2478296bc6230f4d2f3e3298651179d4b5617c92d19ca609f2965c5070c4e16a4964c1af0a7d46468ef91910cf51ec630f87b110054b1e2b48b2aa58b0e5c1eb48ad8c2a22b2434c57510d14b061fc875ea57b094c2f052bb8852184a95cc5ab24394ade12a87c0a56b1e1424f4d418ca619446a052b3881a347a958c86d0a4d4abe12a85e0a55b0d6c29552ab8b523602953c6df0fea19fa745c3f90765373e32886de986716ac12a921c82eb14340ba475184d24782343c6870ea130b6286852a984f19447f84bbb8c42373c0214b97972e167c2cb8bc8972f34ec2cc8bba97272e4c6138b96984330846168c33073a3a2a952c01b005e0d926bdc6511af536d66da872704f617d42f88daa9cfb39f431c52a38ca619446ac529d8c4a19ea94cc5690ab62dfa94bcd6508f2349a220c59508814a561298206a52709a4310829099df33bc68052918c3e3112677c47919dd4a3e52b8a2b08e62912945d28b08ea11e4511528b944a11dc51f4829802620a264bc61d0c42187c64b4c198816103460c52878c2a1b7a942c5070b52162a61cc6530ca230e293ecc250812306a58cc5670ad22c6244ec6151139309e2cf8c26a4f701b41f051e18c324782936c6530ca235e26dac7dd1b6949a63f187852329499e1ae83370765498630e9212a4ab16ac918523f873a20b291dd23b0b2e16645e3523b97be167c6a952018b2a480291cc5670c7948b62ca859d179d2f0e2ca8bc2a45316745d052279eb619ea910c19f04f5487673d9312a3b3107c8ec4f018b423c0290dcf1f05ae3d6a6dbcdb71005486607b89449af7193c3298d7aa42f067c8514ff18c423fc2903c6df0e8e0bfa900c59d17bd47ee19b83b69787166c2ce8bc29e2f107c78b51f18c3a188464c4c35986a17ac2fa9212a3b7058427446e58c321b9437591d30cb217d413e4f1789063c5a8ecc4830899475e31885150c25474632886d8986b185461a51c78c2a36aa6d8c6151b6136ce0b08db2a38b03bc9044c359fe21b642f88c349a9f187430f8d4ea36b058441151b1896a1084028804d08a5461e2cc86dea2fb186436f5099a13248848b14dc381ee370a8a5c727229545ee0de8552a2ef1fd48b151718c3e3fc28b1c5bb0c4619e28a6d1d3229717c413d514582c23b5288ed1c5087d1c4638887d0a227193c30e8ff0a183109c44a50bf8c66462a758c6171d613f767ee918ca16b121c27c50af8c5e1192855c16113bd429623a8ff0a14709a413d509ba4fa196284cc5070b7616225c9c5990b2e2e4a848c07f079541fe03f86fb0e7e0f2a83ec47520f303dc76f507780262382838c049012141b60b087c8a0d711d476fc8cb1dbd3b5616b8ed4a0c317ec21e504f823636fa809c7250e4e1d0432c85f308794006483843c9fe318646d54fdd84d248627e6c50d1f9318bc309467d8cfa119a7e0d1f10c793ee62f791e69f0f05844cd4f81a3b2128a6d3c7350c3a369a7bec2cb1c992f365e684fc9ef7004c49c4915802624527bcc2d71a693d96920852e91a3185430c88d09ec300ac0fa47b1a3ae1ec2792c15d05f13c8e340866e9e434d548ef47bb8e2a1eea78fc62505ae19ea19ec33d1b393c7631785569e331944283861f0f8e3aa278bc62b08c93c5632a8ec38c323b0a787d30723e24c4a784c3fb1e113c2e19e83370a4d065e0cb81890a513c260fa802f1b393a2e6168e8b18651a2e30f868b10053c1e2ad8e8d18c331843fb48e98ab623a2781c5670c6d3c061ab88389dff0cfc2934efd829e486a77bc19b0a593b7e8ef891b8fa647bc3bb891a9dbb17ec21c4edba43218f276ac72124113b2e3278b7c9d531f4c31c4e8b9d1630da4b2c6df0db21f4c8e989650c713a664a58d9c9cab15bc2868e54929b253421c443b8ade10ea710ce2108793a363118fb89d1720b46174e558c52153268bc5b11a2d38de2d88d669c67474c1404e2d81ee267a1a0c42b0c250a1e14383409c57105c6d291db086d387e07b8aec9c3b10ac08a8e089c3703dc4c64e0d8c1a04540764deba412379672982fe9b670bfc99e863885f708bc17d4dad8b5235a26d1c5dd05fd36863f891de8b23141c2dd85909aeb0d5c2964d738e82165437d4d359b7a4632699c36119af069c2964ca3a08e414c33b904e98c34c3c9894c478e6a30d68e9827c976f185430b8c34974716c47454b7d8dbe1f4c9894b5b81ee265a3b9c2d30ee526fe32786df0fa622c2461c013118525f630e91cc92eb37642ca8db690cf004c433496d9b5a37624a6d1c3050125160b0813e928703dc0b0901a927f337c2dd8ce4923710e4483c5fb04f9239e32a8db2919b185c07b8e36915b193c30e8daa913b)) (q (ReplayFast.packedGroup 6 0x505e3108eaf2145087e10f8e4688db11b4723541581824e826dec6211b79501e23a8a52a7bb09ac0f082c8a593189c9644289a21e41ec14491569cfb141c2d4855b1cf94de699581daa23f19548d24fc181de4c1c2388fc0a1ff089425550f9a80e37d2865c6530db13f6e2d185289f9f12f41ae844c9e6b4de40184ea185ba18842b18ea11f9e4c4a750c1af27b919063208ea11e69190632081cd0392437a320d0cb03a643fa002d11f21f200147ed43098c820c22a09c0bf282308dc1aa540f8cae12d4337540d8cd219b4118540b883e37d4226804f23952eee23a8bbaa813385c25c847f280f013c226540585ba09b416154038c4246da890c6170c32276a7dbd12128063eda96ec5a10a5d45e606e80e10959448609e8fb69f6704f409b8fb2a233454c29b91028a430fd4290432980760ca41e08349211702d402e5017898204bc3c292dd0cf1405625e84549d7f3afc411500d8c2e1b7a7e5cfcb223214cc8904fcb8a6e14d48bc4fbb9f7604ec09b8fca9f773eec09e908aa00b40147d24ffb9ff63e62804cfa9201204e480d5003a00604e480a5005a02e04e48024ffb9ff604e48064fb79f8e04dc7db54038276421a40dc81b016150062d188daa7ff00ac0f953fd87f212a44b9534ba69603f29fdc7e103694fe619683ed06d54fde01a805aa59f4b3c0b553f580fe27329f9c471238d4f5e13682c4a79f054c09652d98c9e4b629ccc05106a600c29b3c6810a054c5e2869316a63b063c0de4f5b9746095c7ad51fd943e29640b0899e8d231a442e44295866e3a2a114c2290529134e26984f8a3bb1a049e7464b8c56192a80cc5130aa50a56086829487630fe41d84ecb8c2218142344e498b62156c8fe4dd39c920b3c9eb4d9f885611aa5b3c6151d951d962d593990642092c90e474f84da050416886e10e620b12386d1b908c912463fa8dd287e31a042488644874f477424f43a5a65a4d9a1d1c53d0a6a45920f5c5950b362d9a09ac62520321d9a043c32d07da01ac1999245026a4aa435983a3263a048404340058b0a08f41f883bf03d607ec0038005074a07a4386876483d70efc0fd8585047a031c1f88d9f010a1ac4382874f03d604841d353f1832207029f7c07100da08ac4464e4787da391a9f6c0d3024d4fae0718804a7c74f8c3a3425b896a096a930c26b24c14fa68f29306a7cf18ac49353e585a24f7a9f1c73327bd4f8607b9208a38b471422853df84d60b129eec26d05214b3e967805aa7b7046c3b648d1815a02ac2408e8509ba0d6471e48458c56212c31788410c5623442ad884f1d96165442253d98c1e1804155469f8d3e18da9a3c50d00aa4d1a9ebc24b06394f562b482530b3a48729e9c35910714f4674f81f48e170f9c38553cf8c564f3a699c5a51a6537be2d08dee908f02e442353ad89664eb29d8c5a327614e3e32793a89c7b12d471e531584924e3a1edc61526290f661ed866907b14e861c293a085c31c2c1bd91c1021a003c00182e09bcb379498353cf890e19129e6c25723494f2e07b9306a793013c1b252d1a3ea47568ea93069b7b36f431c4d51a5a24e12458c5950b3635423f8c7f111614f1e0fa8232a78b01bc03984b0a78704547a453c1822a11aa9dfc11505554de69b69378a77b143c1a98526907f20fc23c882aa777105c21e53b9897e13f29dbc2d313d14ed63188552a76314440d28528832f065c0fa5387a70e347295dc63325754ebe8758f8b0392448a8cfc1e1233d081e0f08206a75b13446df488b875e222c34653ab84d64e929d4c6550ca233aa9d3c6530caa33729cec3530846114a9cbc5f123cd449e0ef87e6868318bc1a050d180e64e5a7efc65727393f567ea91271fc607fc86e4fd59faa07e41018fde9fab3f540fd90d0a74b0b4c1624b0f875e00cc58786b8a7470af4153539f85a22fca9ced36d11c7109c471539b85ca12ba9ccc2cf0f19222e912888b03f604423f2c0410fc936660158d98a72f0cdc0184cb1996232d423b8cca996311d465849bf8c2a26fa9c9c3b70a1e0cdc29647a5877e1e92587d225161d390672080328e431c8413d44978e661f1c24b82c4976f18645db5391a0e63a129c6ce8b08c94e2e3128df8a70f33b41688c9aa70b0b4c17c5383857e269a17ec0d505f94dbe318936d0c254d669ac936ea6bf0b4c6264e23a6be3cb471190c483b7067c0ed4cb188f232c29bfc19f0da14df605182eca6f70a5c23553798c660d026d5c615192e36aa9b6c27326f14cc602a933088bf117c22c86129e33185478c535fa6da4d7a9bcc2750061464630e9190a6ef44dc8b982bf214d009630e8024a6eb0af40c2536f99560b74633493f927e33829b6c1d3038e3cf29b5cf6926cf45040e6910ea52f21b469cc633085609d430944f79a724d9c94b42ad89ee13740ab82ac91cf1864473536988ea313a677ccef19e6341c2398d1499df33bc23b847519e134e669c8d6d08e636129b3c47708ea34c29aacf1f26aa19ea9b1c2d114194d7e87b8e231ea5040e0278102a6bb328416e8c5ea6b30b5c9aac2d318b14d4e08b8e08a69b343c2608d14a697037c0708612a68f15bc3148552a65b4cb487b81d11ea54d16135826918a54d068f49312a67f184c072846aa6670b4c5d1533180a602ac17682a4a52318e49899290a65b073c0ec8f3ca653095c3e04c6198c2) (q (ReplayFast.packedGroup 6 0x55c0ac814d1f2202647ca4f4f9f2e075c79dd3891f593cae98a8f9c9caf0a0c98e8f9b048601a40de81871f2e3b1c93c8de987ea3e9253fc0991f5a3b1c05e8fa114fe0a0c5ee931d03863e5c7cd85451f4a3ebc1fa8ef1259a0dec6f44a7f81323eb476380bd1f424e247d78fa504920fd49298e5700d2002c7cd836f0a623a9a37cc5231f45026604c92df1f5d02667958ec7017a3cec7c981531f5602647d08a7f03ae3e5c37c8fa494ff3eac1fb8a7f05062f747cb9279263a01a47cd4a7f9f423eac05e8a7f03564c5237cc0bd01460dfc1f986f9047609047ce8f9b1e8b08341314f3b81323b1c0338fa50a660fd41bf929f05c6075c0c38f9685c7035403382e281333b1c04c8243049208f47cd8fa11f3a063c0aa81511f223e4c9a88f970072075c3e28283037939fe73f8f9a9c7714c471d4f39a7021d6a796ce9d03863b647cb4f2b8baa3e723e6c7cd037121d676385451f5a075c01c853110ea3e92793cfa51d8e02cc1704f1387ce3e92788cf9f24e23e5a782c23b0ea93bc6034824125413b660e48ed79f3e0a747cc4e5f8676397a769c3051f3d233e120812d248a233c7c94ed18bae3e72767c3151f3d3b362ef8f9c9d93174c7d74ebf86f63b1a75dc29d1f3d3ade1fa836c9cff4c74737c2991f3d1b1603486c49cab031c12381cd1ca30dec2904d518bae3eba2a0c5430a812f662b885a3248126a61b9837b1eed25ee945928e92ef11e451f49719326265c23a899c92d7226c9b18a1e9137226c4fc4967a6b24e1a42ad35912ce0b4c42a82d726d1259e9ae847518c60b74652495b88ea304423a80f7158524ee6838ac901ee305249ac897148d23c64e3898501ee26f2476cfb7202123561e383bd1f4d233e95487a0919302d475d48c5808e0412459c9a3135e03dc4c148ab9d4e3a7411948a5914a439c88781c91ed1229645281d103963cb2452d0c503ae3cf2450d32d26d5226e9db89ea912f38b44f348598396074479b485585a60b5c6294641936626a40b0898284bf137412f80b081ff39bc07f8ef9039a40c20e7c0e9025903fe07f81cf1dcd154632088590aa2215432088590aa23caa446c2d726bd21f66438cd305a2342242dc62b0906191242cc64103aa075c0e58f3a90ab073c793481b86f62f62408c0f720c247823e5c2d3223d1a662cb92688c5b05848fa45c5883e3f2229cc0f723c1122e2d0848a899f232442d88c5119e0e7426742e985d24022267c07300da01bc2678539211e04f47df453980e601b403784cf200d13be1ac88390cd21f2a002c0050ad22042245c4bd06ba49ea200c48b08010fc675f880085cb0d643e5425f8cae02a4053807300de4e6a07fc1d103b240a200fc59d1cfd005e1358d50801b15641bf84ee800b001404f83f101fe0b940068265241d0036408800d01fe027c12f81d703b201cc0368063002e01c401481a9003e435486d90d91fa6433c0df829907da0cb41bf80b50a62435c1b582410d310b9607f8667014e027c0b682e4895f48147fc43a59f86420c09d900a85cb202c00b802701fa1564036806f11e20dfc29c882a801b03fc159800c803f027c00b802904be06a42a8400d803e029c054809f103603fc2ac82ef23d6156400680a9014e027c039806d00e201bc33186650cce1a042e382e504ca12bc11883a5013e099444d88ab112e256c44640ff8ab20c8c429885501fd15460e881d903ae430a1f8c90f114a25ec328800503ae165436988d4810f19540b0920680ef4a6c72340058aa200a40df88ed00ee02a42ac85c510fa18b404383f1000a22842b58934810f156419180a90b8a00a40df80a7013e01b4013801700e224ec40a940d097a05cc0d48105010e2164459493b805206fc0028967081624ea002c00512d63d2a002c07112e201cc7e5806d00de14d42998005212925c64b885350a6643ca4b8d1350a6e43d24b5c5371f0923b62a888ed00ed24a609d8fc491db027c2ac8265064621f22a8c0770ab20f3405485c680ef15642a8807690b301b4038806f11da24a429b8f511e622164778492980da01c40378f391e4e3b9c42cc1ff1d92216203bc0ff232601da478cfbd200923b676c85371d9d01de03b80a705e1021e03680711da2021c76681f91da5021e0fd81ff1e5501de039806d00c601c4037807711da23c44bd89291d6e243c72882d11e223d3c76b8f6f1eaa3c140f181e103ca02e41f6832d01aa021c1aa9249073a49ac03e812691db01dc2ac88ed12e225ac490497180521434314917a91db3954476896b8152172c01481c112d650aa476c0a90b9625dc47689710b560b5c7b94e558152171c72a4e5180e201bc7a88f6d1e2525ae29b8f4492b70b4c03882551ca2451c4b584c112b501de036807100ee168c16582308aa3027c00f80a70152206c2e3855092af259c4b8897712ae48fc49d4f458152172401481c100e63d14038942d1e9614cc4b8542d9e7216147a54f4d883e11fc2354f298272059a768ced11e52080c7a64f6d857e3db2a15cf850a6a3d0a9eac5ab27a950a62d085269df712f41ae8efb1bdd509e32885970dbd4f3e016842d1b2a4f3c2554cd78b460d8c66b54258466508e0658090a84314440d28deea83f19442ca91c6a5ff0b4c97f9384a7c70b4c9f19384a83b295c2058a38a8372744a0cc9f101ee2622154c14b0551) (ReplayFast.packedGroup 6 0x1702008cec71b92015c7cc80e70c5e00447d48459032206f402b8ed68023001c76380571f32039c31786a50166028404f80111b920e2c07193a11f2e3e8c5ee81870542397a02bc6a5000e02cc763805703a207240898fac80af3e941f38057048a3e7c0858fa080af001c0598ec706f6015a004c01100123aec08c40578b7e00040fe400b80760e1402f40079f4a001c02b8f9904723b1c0e6800b0012063c1bd83e700b23e6c03880b10ffe16fa02cc0571f3201a41f38ec706f6001c11c81cd001616fa02bc0070496015c7668fac80af001c02b85451aa1015e7d280070496002476881bf025623ba003cf9d000e3e940dc800901323e9c02b8f9b00e216cc7cc809d1d8e047c122820c80af3e940dc8ec701323e9c02b81471f31015e7d281b91d8e02647d3800700b23eb4004805702923eba0a3c23f023d026604c8264813b00247388d8e8133001c00480730b663e647d2814707ce3b1c1bd80990372091c11081c91f2e3e7c1828fa11e8a3e6c0bc8ef1253637cc1b540079f4a084c132826307c606e476380071f323b3c7ca80bd02aa3ebc1fd809d1f4e4a6c0358e91041b3b4c7d041559d8e091c11081c91f2e08340aa8f9a84433b1c04c8e50813b3b1c1fd809c800f098c336866900b23eb445585451f5e3b1c0aa8f9b000e4c72109c26307c63b1c008800903ee08f4132821304423e6c7cb806902fa3e7c8d583051f2a3e8405e88ce847b09946e483171f3d07f61bd805e837306e47cc85311f4a14f42e18fae837314c411e40599d8e016429881b903f908f60738ec68373016429b8fa480b33e7c0dc93611d8e01547cc81d100a6026402c41fd81ce3e620dccec9000a3b1c00480b101320e341fd8fa51f4e377c9b286af03fa08f46c680391f2e3a740dc8f98847b3b1c0e881d71f323a747cb41fd800a3b1c1fd8fa71f4a377c9b286af07fa3eac1c6809903723e642a5805b1d8e00446e48003007600e47d18f9717ba061c72f828305420b8a0dccec703a201820c7cfa51f3208e404c83e30bae3ebc1fd8fa700d60cb475f924c82573ebc1fd8fa71d7e0cb4035809907c6063c7cd82372499039e0e180079f3e0a0c14e80071f21038e01c80b302ae01747ca81d3019a3e7202bc54511dd00467d283e7002200ac03481b8802302640088f9100ae033c91e409d9bbe3e9a008c00900223e8408a82f08023038c7c980cf005600440fe926b013a0ff41fd8fab1f4e126415f81b8813b07f493580110132038c7c9809d1f32039c072802b1b9208f429885411f4a3eb414281b900ae033c01682bf0d8a04ac1f684951b3a3e9a142c1d11d8d08f62e4801083fb02640718f9300ce015c78983548023026400841b983ea3e6a008cfaf01c63e4c04e8f9900ce015c6e28dc703fa37a498692a124464a6c7d2853d0b6e0dbc0088331065e06e414582851f3e1a5c76387d106fa0dfc31b8fa91f5a190c52e41fd8c5e039c0728dc92315027675d809c80af07f401581bd03fa08f47d7824900ad0b8e3cd8f90847b07f401581f51f3609047d081bf10ea3c420fecf99047e3d847cd410b801248da003c0072692026402d837b1f49001e00380030072042c7cb86d71d3a4d9429887811f4905e67cd806924e9056624a84c882af02f402d415586f602641fa824300d20d543aa833323821a949b2815502ae14f47cc8e9d03863e5c141803900ba3cb47c88e130215055e034824307ea02640fe415581320ccc9b28e3a8293090c08f4113a7421be47cb409981823b1a004cfa500123e640898f9102aa3e84122814f1f26019c0a48f95018a3b1c1bd83e725424a6c057809882970dcc3f6409986da16dc29880988227044c7ca80c507ce0b8476341478b8e3eba089c3e700123e640a3814b1d8e3e4c7d080c1073502662e48fae80b33e442aa8fa0801702fc76340099d8e026400481491f2a02f40a78f9302aa3e8400580a300b21a9435687050e36044c0de931d02f2061c7cd8f9709961e8471a8f9c82273aec0044099801202ac0538dc9007200ec7cb8fa3030e06fc0de86310542044c72f40579cde3e82004cf911d8e00247ca814b1f4205347d581471f26015c0de815705063ebc99c83f704921b5417181ab017e3caa02bcf9502963e840a38f930016063c9c18f9a80133b1c00580bd00123ebc0ab81871f2e00e402c86a523fe015c04c8f3a80133b1c05e800b1bd2395c0048001000600e493f8f97047a090c7ce93511f3500260058e57017a056402c80091d49056600580bd1cae1f1493b8f93049205447d04057821a0544735400b9d8e002c74e8ea703863e5c7a78f9b05063b647d7806904863e447cf829914fe3e5478980c1028e39ac93f400b82b23eb476380a30a6215142a38faf1f4a0fd40058f9102aa053c0a48fa11f263e541248067017a339c9228fa32552015c0de931d02f23e6c3d081f704a6098c7ce40578156029c6e481bb1db20a840898e5f1f2d002e0ac8fad0a8a3ebc7d283f51d8e002c76380a3037a061c7cb81d31f3a09947638f9f03a63e7418a830514fe3e52005cfa51f5e14c4141810f0dae4d941b6836f00ae002c007927f0492090c73f8fa082b33b1c05181d703b23e5c7cf8f9d17ba0a7414c8f91013246a47ca4157837e15147d68fa5037a0a0c2988ec706fe055c7d583f31d763e4479c836c82af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85609a85950e9e278c8a28ab4826b165467041138b2a32a2084cb37059619b4012859b1aaa346c08482dd19ee302c55e8ceb01ee12fc089930682132cdc1658d551a360b741368427026a18047a4810908c904d601282cb0cda0bac6aa8b371a360b743338cc51d9a19ac09a8e4506ae0ad429685c3042a4564895857d1a2d04d601282cb0cda0bac6aa8b371a360b743338cc504da109c6f2862b08ca11ac084c4bf021204d2766c2cb0cce18bc7808d8f1bcb0ad467791549a37165468d4d55804a19b459b8c65092a33ac25f86c509a216543a746c585a209b436288009a93165457f4ceb9b7e14042334b37966e31962ca89e2966f00946758667166e313c54a907d18b239142068c4c966f0b2c0128ceb18ca321c6348aa901ee05846f28257166d31961658d490b2a31926a4c02519d60b4c13584270cda3554766816101ee4f8c17c811b0e8e1d142568733025e12fc6418d4905853b362ca8aa49aab0b4c135827d002e1c740b0812f0e620b14161811b095a12fc5528d498afa19fa675c66d0cce33142ca8c92998b134427c474f93c6360c57f8ceb193235ac134816101ee0b4496a44f18a0211a222dc4bf209d0c3616582bc817318aca05846a80bb30a456e8cc519fa35247668d54804b19b402e835d06a6109c0128e19061a0e6c7459178804b166c02e835d0cda3c441a984270cc211c405c84db08b6009430981cf1d163af2012c4bf06ba143451b8a3b147228d42dd8024817319b4764842708de19b46df811b059611fc0b8805d089611c41ae8f110b3618cc1758a1113de28ec4c88a3913fe28cc7bc84f1027a1d3a02ec4270cda38f4229805d0c02116c789405d8cda0b94788842708a638f423f8ec900ba02e437bc66119ae4d2a05cc50d0aed01761658171084e19b433086670cd614bc2938227043a085436686010a1a0af43f682eb0dee228432090b91f8e42cc85890bb1e3642dc856804106ea02e402e4f278f462952789ccd722f203f2788c4271db318ac8ec92e509060d8c8e5846a9daf4fa49154ed3826e4e12768c2d31b4105460a881ce9d9f47f48084ecd82c2005a764c45d0a0236fa763c84520e53afe336917906192f369d684d11799377608d8ddc9d774f5c1619371245e431a752c6050c1618449e8454ba426301a099c54b096103a607481329d271674957481b86f2206a1d6c3ad279d081e2cc82069d2301a4a0944d38966134a73fc1cd1d25052e1f3814a844318bc1104e7b897a4bca445d259111539ce05a93f69ce300d48454e6f8c5e4062735c13727d938162408e049cbf107ca044e598bfe181c2a985c2892f195424b45fd8c2e17f21fec2cb278d0ab61fe82ac9b6b18646da4e578c2e404a471c65711c5394613991d6882310449b94e4f8192364a71dc6150c3230ea71ac04d237526a605b8f28861b03f4080804f1c790c0e181830d0cdd1936301864c831f063c1bb89a8831f063c1c0838b1ee9063e0c791749bf312ec2d0835707ad1e8e7c38a1a85f7195417d47058e0a1e8a6f9ce4f23b537a625a82e48a17142c3434bdd837e3a7428885288c5318a442f8bdd249d31862d38c609bbf1434974854c833306ec0cc4dd782424ad26e4ce7b0c71371e2868dee8d371a6c8db4dc58c52363e2b786449b1b174417b4d8b8b3a1b626c4c11b2759361e99e93849aa315bc1914cf58b3a4a52673c59526092b4e535855f15a52f5607b813e978b35f40908b0094ff16ac2d88d8694b736242d48d8a919f16ac2d88a5a915718bc235489b9a1203dc565487580d2497a42cc46b01b64c823ffc55f259509fe135827e8fdb022415547e7890647b23e7c6171b991f1631087a18c2a4cba3cdc65504da1f1a3c0c6190c9e1b7c3cc91130e8e138c17c40e78fce4e940738e588d47187413586d10d5a1c8438e84e30d451c6e135864f0cda4be2382c74d27091b1609a87f50ff647bc399874d0d8a4c1a37cc62505ae09a430c864f0dbe19643d391e10e561d1c39d84c11bf21b169c287cf27491ab68f48dca8cef11e46e542e187ce0b822dfcd331fbd15162a281c28b6f0d5c96e458ba3e61fd42aac7330f0e4bc4162454b825a04cc0a984aa8a8f266429eca4101ee27821ecc3e1096e36741ec405d80ba1a949238d770a2632e416b8c9c8a270b4416e8cf489970fbc7394173813e029c0b9449983c204aa1fac58b23460b0a1cdd0ff1d790dfe6eb91f486e703241b7c04701210db68fe817121790dae9ac8c9a86bf3d4c1c2913a866719548e343318b362d9a171c61923490a2e145912521da07247c7428b90b23d2c0eb90cc850b4f0c601401586be0052122c50d0ae24ab211ec5ef0bd63732110c5130a99084e30e8a50841b00b400e80fc840b2f542058bc483ff501c520405780ae3f947eb81f91fc10716331866b063906e65178a3308ea28e20c8cf891f1a19dc7b8418f93520e147bf4179883e3f3a0aac0f71c4e10fa0a4c59f20fd051e102867304f504ae2ca9284823f168c2964113a3ca1d9a085d1bd242d039e0e2812681c70784a02409d8cca198c1eb4099908a4e4202fc3d123f5016644d896b05ae0b744fd405780ae44a40ff90de80af080c0fd90d28013031459c40079e2600247c88f27000d004624482bc801300440048f9880233e9400892511d8e0dec1f385b71c8e0db47d78fa70a62) (ReplayFast.packedGroup 6 0x18ac33686670c8a3b241658025117612fc9c7885b0236093403a822305b2275450988cd13190b6616c8641134e26ec9f189a285b3170c0b8810105b2097c8fe8257119e411216cd121271e24d42a39177266d097e80e8ee303b2403a126c4a90cd6100a099c2cb004a18ac213866d0cc207dc09984831d92121c32181010ade22ec26d905904be093425481cf0c2614646cb424d89b612fc1d580250cda3af412683970341097e33683ad084e4f1433085bf0c1e1fb2126c2cb02e219b417580591d56022c12f41a19332266c84c899e826715bc333866d198a03b43158427092a02e4232846b097e140475e8397271e04cc0d0824d1a12089c565424d8c324e3c3f18659025e1c9c7468ca71a064f2c56241a1982e304c84c89e282674e3c1cb81330342278c16c9099183e2a4c61b824d18850b6660e8c3f18622a3c126c47302c24b820d0c3970a020eec1af81a1049a333c84c8ccc849b0e5c12686190d8a0b4c96b86491a4a320414d810102e227a4755424d95ca426457141a1a71e068416c82d304d618643f186590e621d3439386d3260e4eac3d99265270a4a9c0798e6b01860934073926b0b7a0d5216ccab521322aca0d0c619271e03dc806865923c21b9496c87f50e4e17c413582d90cf20a040d0893f02c2079c0a2435fa71e0d7c669826b126a47821afc619271e089c57f8db715f9089e30c80f70df647843a085fb04d610e465c847319c904ce9c781090266089c5af8a79170a2dd423981610401089e113909916e22d1c0dc8a74844f2dbc5a28a73037303dc761413393c62c8c84c8b268213185c30c8b1c81db199c722405d96a22d548b18b52804b199c0768e4509d2134425f80250b360b2c099805d03721dcc2ac835f044e042467b8cbb15aa05843b3422799f2089c65f41098ab20d7c83e88a280bb04cc07684e909a212fc0848633004a166c213866d278a0b2c9d884d900b91f6e2ca8d3a850b183c13a92b080bb06e4451805d1a9e477c3ed8753050a284226cc6610cd620e485f8cc104ea21b2142c22723b632fa113c7f11da21cd2099c66d075a03b427481090c66109c16586610cd60d5c113852d0c1e0f8404682851d9204ca142c4d1084e4f14763828487b316545c5422781da0d5c330866d075a13a426c86670cd6089c1ec4133857a04ca544c2d31eb503b607681090c66109c544850108d52a2607684e909a212fc08480250b36109c165866d0cce3af45558a890c92252e31986611d164dec4a54aab8cda042427484d101da3b1c21393c50cd60eb41428361011a0f82544c17102020af44bd88a3213a42f409b904c91472aac55e8a8915be228c56e4285850a3f7a451c26b114527a6714818e914718747689213197603dc55547f197f23b4461540ed89d2134401280ed09251dce56e805d9a7a30a407b805c8ecf311c39acd4b15be41f469f435f98162fe46158c2905a61fc2099d0bf0fd903b633684e909a200942cd8427059619ac82c80ed005e00b400e850f075a04cc45190d10c8614b410e89ad1442284412b835e81db009408084e909a241643368ec908e20424319859b084e4f1416586610cce19ac39a936d1fbe300c85f87ed01da190c08d84a90ece066c113851d07be16544f18cfb19861dcc6a947678cd614bc19f859513c6266c521815514111cd63368ec909d2042431984270cc219ac00c81a702664c5c39a860f0fda3a2c321836125b91cd627484d120b219b4084859b084e4f142df8a33081a2882274c109084e19b46df85011c1108566d393aa821304242388025059608543b389e909d20b441698aa910fa03dc76f836b090e04040b891fd05664042274c66d0cce13a40ae873509a213fa39ac4e9059647f427489e90ece0b2c0128109042a109c24a866d0e6a058465193df023612b425f86c51311328e3b389890e661d1c39d87fb1b1a3c7a39ac26b092a27d436284bf1b7e046c9f287350e76474c39687fb04fa4e2c78f841187ee1042274c2cb004a042410a89e904d61d9c2388427092a19b417c87470e9647bc399875304fa4f7c08d93ad095a12fc2748ca301ee2be43628aa0994735943628c7e93d327a44e84c479b0e372a4f4c2cb004a042410a8471188e27a44f34c478212311c24389e4988f0b2c0b889df130e04243b381610596009410a82d105d60acc85b476785961d9c4ea49e98c4a0b743368da123be12fc3e98dbf0e664f6a3b3c2cb004a042410a8471084e19b43b382cb13d227aa54bc56f260527a616580250212085454b8c47090e34749ac89e8988f19b454b8dbf023600941658109042a0bac6238d09159638b48fe8c67a3aa2f52623c2cb05ba18943b6873b0ff619ec2d38c4698bf03dc5094c4782020acc59b8ca2952f009408082cb0212085417584d105662a5c16e9047166f386c5094a9782e234247168ece93d30b2c012893b18ce09ac3368dbf0236311c9eb47678ece2a5c83c8c5e8ecf18848ef90230fa61f4444d8733025e0b743b68ddd0ecd08563368ec9042a27ea2a5c6432039085610a854b13a51d3e55c8cd320fa33b22a5ca0d022627a45029145131508561758471090e0adc10a8be1189e3164146c1131dbd08564e9810104d2044c7fb9047051a0b5c2a58cec8227262c07b8a00821300941658b370212044c333866d198a085431dc5950c75)) (q (ReplayFast.packedGroup 6 0x193c213866d044e4bec625435586660b2c01280e7027e18cc10082250c360d5419982cb004a039c09f8633044a18bc1af43558cda193c213822725f6314a199c2cb004a039c09f86330402089430d83331886089c6724333827e18cc165866d084e00940738201044a25ac1aa42278caa09ac113833287574e7c60343558c2a0bac1aa8a9305b2305a1aac3ab195a0d5463443ab8c2a0bac16c8ab915520d5632a92fa85b341b415b8e96844b08945808d85189234746768c9b02c21864248422594ae4d6432782eb044a0b6450e864f20da13c216cca9120da3052112c2b71d29080609f86330c5e186c07382cb004a08941008bb707560b642de84e906a916f656484f1956e1be455343558c9e0d5423a8daa86ab1e0455f42d98c9e19b436f87e30e8e1cc416c84e90f4e12fc6df811b06aa4f7c6d58475194113a6327935910aa36aa16cc64f0dbe1d1c836823d26b2215416c43ab8c9e2edc27483ab20da4d6442a88ac87572a441d58475151513a660a88ad08ea3032112c2cb004a039c09f861b0c5e18cc100822518820d7e61f8bff1c922fb2112c13f0c660b2c07380250c3618bc100864f268a089455885391995089609f8633268a0b2c07380250c3618bc100864f044a14e457b8af315423a845384225827e18cc16580e7004a186c31782011ac6357c63f8ea116d908061008c4315f233946b293450caa14e2100c1b9176e080432a874f180d08061008acb182e370c684420184022a4c8528ae8840305846d587c908ea21f209fc2cb004a089409f820085f7075431c4201840224d42744201980e30dc32a835e827f08943368427027e12b425f80e70596009417d84f108e247f452c861527520802278ce1901de279c274cf151419124632a82d10f910bee25f8b011b0a312468e8ced02c2186413586550402089e23892e71c31089609f80e70596009411282fb143a089c2138a0b0e362792113c64f0cda109c25684bf01ce0b2c012822705a612442f1861923ce31046f98a908923193c52b86df0f3a476c4ce42fb8c9e19b421384ad01ce0b2c0128bb70db2474c17d845b88b632aa17dc02501ce12fc2488a0b176e193c16992a7133a2edc0b085d705f512465db864f0db2474c6b18c4119c64f2c57b436ba3a6116a112c64f0cda109c09f84ad097e009430a861d0dbe1244165822509d20dac23a8a1289d3089416589fb004a13a40778e1908e222b2274c22505962754135864f004a4782248c491137d0dae1658a17044b08943368427027e12b425f802513a60b4c3cc42258cda109c09f84ad097e00943cc8b6705a608942b48b42844b109c336813f095a009425f86150c9e1b7c3e987990c3a19dc85282d3044a0b94500422585a627f209fc36b027e0094327861d27e6089226cd22b0faa4eaa1b5ca0d0caa04fc30a836b097e0b2c012822508e247f41008a58844b140482a413f86d6089425f811b01ce0b2c012813f160236146248d1d19da058430c865504021bec23886e91c322f546b6413f86d6089425f811b01ce0b2c012813e88070b4c32787e30f4e1cc42f893a4827f193c26c8e1908e2089c09f8403182904fe09f8c411522476c0b08704827f0b4c3278619027d089e6718cab156e30140b0822689b3193c5db86df0db21f8c37d87f523a61cc437484d919c632ac55b8c052432334226cc45b05a64e5c9d2445b92764c1c60a41b9960231246768d6d0caa06e2201c6190c9e1f8c3988a1d2756282a1d6c0b701090eae54888ad15250dae213850108dd0d561aa8c5906d64f7a1aac3550eda4f9468e435599da32ac8da8ab685b322b47f88c5a828b0b449eb413f8fae4f7a073c0e7026718ac21393ad09a2121c27840e78cda04cc78880250596039c09f8bf5150a301c5fd8bff0c9e40340b0874705fe095c58b413f8596009409980e70cda3c444c5814519a618643368f11004a193c37d87530cb21bac3a682cb1942332c0b084271046313c08081710226404409f82d9023611c475e894b095905160738145193e102c65241458cce039c4c58619028a1bec3a0881106aa32fc1a28e4519690d5630c86590e9a05848e489a6828b03dc372864f0bea331c672827d02c2395c1e3814481cf199c336866b01cd0b668ed845b1289088e67c834519e1039e78880e7130e195411182d906aa40343a383ab1856307c2038c42875742ac9c243558caa30dc61782d302c24e143e487470e8a178c2f48733025e479c22d93a485b34b8c16c8c31186e2a2458e42d98caa185c80687470fea0b6461f933318850b660b08087270a095c5934223981630442038e451811039e78880e683432aec2398ac281cf125413586190caa039c29c82d881cf264c13586190caa1b4c3f1865923c20eac09787310e9a03cc2a38e2d0c462634169867b24ca16ec07341338c56009416586670cd604cc42d864523ba11c49c781a104460d541af83ab8da6066c98b435fa01a1d1c4c389df13ce08f44ea435593b6186416ccec30cb21d34126c993126a284c51f823d82c24e12111ca0113a6185c0898edc8343199c099885b004a03b431586450cda3b2423891dd117612fc1118ebd072e0682113c619040106862e1938f034208f44f38227148d08f68908101119e09342a38a4120d2403411e8490849b3a3484c87f5201a290a111c13323ba) (ReplayFast.packedGroup 6 0xc3416584d705da477431982af0ade3a9a117c6190c9e4724154822e861b18cc33082971d3105b6333809b0cda0c3430c864f0cce026c23882cb0cda13e428184d702da0324066822b03360a043938355055219621aac63302021eb47a6430d88e213e426a85c685bf00b400e8104855317742e790448403183c7064023861a026c238866d0cce008c26b811709fa3b2c1544023813611c433080231cbe385c07e93c30809008e333866d0596026c23884f909aa0094330866b03ee04041468eeb0a06008c060937d019203348238007207608ec01a82011b22412a02ec66105960b7c1aa83a70792199c3368025013611c41128e1701de397c02e827d0e3a1c9c39887dd0922129422d8ac8894b09f439387dd0e4a1ba438e878526262b2c68891f50242057427e84bf093e17bc9374491995a4c4c65543c984ce09a4135849080bb0e9c1aa82df059619841e4805d04ce09a4248c8e51895017616f8e1701de0d5402e827c88b7343c68e812127be4d64202cd3901f90f2616f8e1701de0d54983805d8e3a04bc0028559074e199c330866d0596026c23882df044a484470b8e5f0cd60b949d8852906a62454018821d0d9a34e415e85c509f2070425f88a100b90e9e28682df013611c490882cb004a385c72f83a70c02425c60180db1e910e9e03780a9000a219447c8919125e248449285cb024216ec28c90a886bf16548f04355859619b404d847105be089460a8c1706aa159c1728c0886ab0cc40bc8c0a85bf026c23882df03710d0e09080f718cd0cce9d892b085bf009416584bf142a284c4c689fb082e048424f878923a64f2c4ea42c78242105c9759306856f048420b83a727ad09be090858a836303dc668415f97c22a5407b8c4e827f301c55c80f719a5039e5f98aa901ee321a05ccd11182e342444d817c813704fc70b8e5f01fa036c013925b01ce107c0af82cb0cda199c13784f9097e135c26a8e8905da026c2ac82d9058e02e47a685a70c6606c415b935922a90b6620f88aa858f385c72f80fd01b600ac20f80b91e9a18cc15b81c11ece45848b6910b1caa44fa04dc2cb03ee0094073813f1c2e496c13786670cda057c72f80fd01b613e426a84d71b360bb4013816d1d12484420f84df01360b1c16c817912e50b1e45585c8813702cc5e0809b1fe6177c7f1409b858e026c67483bf0ef61aec3808413071a16e48c142d9a29e175c8c042c7858e3d642ef8f8a858f00d4100426f8cda199c2814165947a03dc4ee413f84de135c07382cb0cda199c09f937d02da140a09fc02504de135c91984d50202057c09f80e7059619b433086670cd607dc281802301660324066840502ca0a341698c5f13a90a3608989d282cb410477a8007047600d41009063051a05941f3905e851b0eec1e3897320b908061df820084df039c0dc415f81ce19b433384f901ce19b43338503004a135c4f3813f01ce0b2c33686610cd6008c064815f141908061f2816482bf135c1768d7b2466287c135815d02be040449a800725a235748f0815507920cfc8d68d4482bf057420f8e5f1c2e03bc8e5815f2142048410080b91af9057e70b80ef05a24b4464786331e9904fe4c380e7004a0b2c3368667132a262c4cf898d027e057c112c41f0171057e8ee82d304d618644c9817d02be05749c28745025e15bc5d1899882bf0b4c27e84bf02be1d1c93282571305057e4c984170ca61ccc3c386df058612742c09336827f26344ce8c471da2048e0ae93b881cf137c0128487090a11fc073813f02be0894137861d23be1f4c3ee89951326262c404898f06aa1ccc3bb874d02fa010c07c826b05a61ab4623926502460d0c08dc0c3023509be577822715ce05f455b42258c9e2a44542861d238e477c16987dd23221d342e8926482bf04fc073848708fe00940fb822513ba274c4f282d30242162c262861d05a6311c16c91df2322057c3e98733274a0b1c13782430afa21d2112c225044e03dc0898215024228f2112c225148a498450042259dbe293c5058ff504d604843ba8731274904fe23f8487027e279c52380f71dbe2992100c2f90e8e1d248f7930f1b8104fe549848708fe00945748995027e0a3455b413f82fa04fc113417d9c4e3fd209fce2d1dbd046e161817d0d25039e23f8487004a0b2c073898d08fe305c08d90791a11046e2438d1c81cf0b2c0fb89d5143a26343278bb70c3a285450989fb0242105c07b84391b9a1dd43be812f0f0a1cc43758727094612949ef91f51b7209fc16f83c3007e02dc0b2402585960094073813f09a2046c0dc84710cce19b41008a1f0c9e2edc36c91d3115a116a0dcc66d0cce13e208dc13f044a11c4333866d04024eb408d802503720ccc16c8935042a044a199c1b9044a11c4012833286ab267c4c3821513150cce61a82d9915a279a0dcc0e70cce19b409f8201275a140426882cb004a109c0dc8e0902020bac15b9359208e089e522899d01ee2792112c6670cda331409f420188fe2f3470b413f8596039c01284270cda04fc30d863305d6080411283330c9e0d54113835f05b2124497d8a9489231c6c45642d98c9e1854175881f05b20b94446435f8c2a22b423c835f05b20b5c1698be086bf0b94543422786660b2c01280e7027e18cc10082250c2a186c11388ad17ea2f8c23882dd0f4e386425f8ebe844f))) (q (q (ReplayFast.packedGroup 6 0x2304605841700863c043cd832b0a16304a073c2cb0046017404d895b0c42507c05c80f71822103460440b985962b1a04dc023004a0b2c02e86550c4203bc336813f238e166c05c841f01ce026a05cc2831a0233fc55f8123017104fe33682cb0c2a11c46fa813f0fa6500c5a6413f8dbe16546824123a6ba130413740e78c42477c3e987330506039c02c93d681cf048450a409b957e382c55e405d84da18840fb82d100ba46347e887d30fa24dcc39987290d9e462414892a9047e0604a0f81e880bb0b4413686550c4203bc30a80230cda07dc2388df500ba47bc39986df23124f5c04d8dbd05f23ae43a4874526e21cb43678291255208fc0c081e90afe1a5c21980e70396428c4ed40e7804a29bc0908b6a81370b4402e873327ae18d409b897080bb0b4413686550c42185439587470fa60f6c148829305ee18e42ad85db0fae3aea011c025013601741d38d7b01ce04fc01180ef1c2e2edc08d812308e20b4419a866d0cce1b7c0af815d09fa12fc1638fb482bf1884168815f25fd048e0778e170236048c44b8ae8824735ec0778e17176e048c168826d045e03dc39587470fa60f6c5ba412385a211c4336866702462a4c61e8c3702420adc9eb84bf0e6613f43a38f2482471884168847109be0cd4399918927ae048c5458a8d082e1b7c160857f13c5048e3108121026e4bfc1f884111d71046e0778e17044d008e073805d027e0b4413686670cda026c2388023074e009408d812304fa1c748f7812f0e521cc43a3918927ae1ecc5e28625002e4d54400938b24ca0fdc12182fc8247312461d8a9102421db439c873b0dd21fec0dc81231001046e073805d027e0094333866d013611c46bd83a70c2a06c4186811b056a05749808224856b1884168826d08e213f425f922b0fee1fec987872d0e9a0f6c2ad82b4866b19b433387470fea0be4091922a82370b445498c3d02424f5c39d87330cb21d1c08d430d8c420b446de863902ba1f4c3e884fd0e6604bc25f93d724562a4c0908c3c856b09b43fa87f70e661cb41488ebb052506c631082d104da1f0c13e926f0e3a1c9c8f787290e621f743a3929307b6156c75d413f81ce199c336809b08e20e9c02e813f061a18840d882b5180e09a493782e50ace32e215ac4f9097e0b5c8f992630fea47bc2b382e524122fda0d8c05d01ce199c336809b08e20e9c1658023027e0c34012866b176e0ad408081b0861b33b46028ed52412057438e84fd025e4c7a15ac6211af60b5c1d5887d19ba09a420b920924de1c7439285590d2e1d042828eff087906c61d3813f0596008c17582b5208d04fe02e809b074e039c0128d7b01de385c09f8bb705ae18940d8830d0cf61e343fa87fb0dbe1d342ed9308861b0b5c18684bf1f6a1754931430d88e219b433384fd061a05743e441b1980a06c455b430d88e219b433384fd02ba057e2e68dbc81cf0e9c011805d0136009416580e7061a03bc70b815e861b026c333866d08e213e402e80230596009404d83a701ce2f8462c8c510cda316c6bd866b097e0c34918837f0fa647bc483833486ff316c30e91b716510cd625f8be10c321e1c36f849d0af6315a186c7f50fee47bc3bb930f04fa0a0498985fb03361564297924f067e315421e8561189e0b94626411b8bb60bda073cd7b01ce0b4c1bf84bf066a046c76b8aa7191a048418693aa82370b4c19a84df01de385c08d433597d62a0c1378bf08237046c07b83c9190a04dc26c411b84d62edc1698a9f10ba2a9c54e861d2456105c07980f90fea1fdc3fd876123de1ccc3c3874d04f612749c29265066a046a1bfc2d30cce19b42388d7b09fa05741bf80ef1c2e2edc4e883c9154e0aa430e92ff0b9a1f221e4c0f718fa04849f1437f85a6005c5f58a8317e204848fa86150c3a1b841bf812f0e6219ec708857d13c5039e6478aa917e6039c090826b260e1c7439880590589039e0778e1701cd08be13691ef0e6609f49eb80ef0242385c11743a780460b2c73c43558b2a4032186c7390e761d0c3fd8fb9093d0bb612b9264858f176c93142a985f24cf4989422f9aba03dc61e422585a6005c17c87470e8a1b8c09791f3037330ec8fa8a9082db176c93740238046017404d8471004a19b4333816d044a06e449a84f9097e267c5288a47058e279a0dcc02501360174011816d044a08bc11381b9097e0b4c8f987fb0e9a499493185db0f3106e604d8471037108be011805d004a026c0b684710cda199c98082d3045e0b4c983871d23de04bc3a3867f24ca174496c42258c6611c420f8e5f1c2e03bc07e80db08d212fc11282a90c323b5c52782ed133a048420142ed8b3605e451c42a985a608be4f2898704de2772112c9e708e2385c077866d0cce4c1c39286e9133e29448fa815d0a0505b604d84710cda089401286670cda026c23884f9097e008c0b689e7126a267c52882c7148d05b6333866d013611c427c84bf23ba008c02e856f05a605b410c8983134626d49e591e51d19086616982571eb649942a389e1041f48543a3416d94823d6c4d74023941a274c02e8667004619b404d847123ba089414684f909aa0404335816d041e0864176850307ba057418686190c9e0aa411786fb23c22cfc59e87410bf6235421e430d8ade1722176c0250046026c238807b0c660c34176861108d50bb6012802300f6) (ReplayFast.packedGroup 6 0x19b407382e5141d039e83593070e3a1cc43c2826b0caa478467f8abf0242039a05bc05d017209ac02c8023004a0b2c33681f7022633c46858ac305ca04846808417026a318c98383430e3a1c943c287310dd21d046d2849f058a050c21e83ef05b602dc68641358596008c05c891d1076017402c81271a26187c13582cb24de158c5a74113804620ec02e80b900b2009498387270fba044c09a81211a5225540d88c89024e35bc0bf8b76826b017402c80b9260e1c9c3ee802310762b4443c81b11542049c579817f14e1044e02e805901724c1c38e873100464eac09a811315f104d602e805901724c1c38e873104d60514011883b004a34a44aa8213191249bc09392988227017402c80b9260e1c74398826b27561c9437487850caa008c33691e1028601d469882e502260f0c6d28d648227017402c80b9260e1c7439893ab004619b417287350cda19ac1ab83e08173044c02e80230172009466a865300b219b41728cb50ace04d409fc61512c9044e02e80230172009466a8653156201643358ccb1dbe32c4089857119be2d0c30f81352399044e09a86150db2474c3bc82811022066c6f040b9804a017402c80b9027e044c23a8cc9155a194c0b08163189e18841348deb02da47820b1c13f0172016402e811308ea2ab40b18ccd0c3e2cfc2b182571b65058e05c805900ba008c09f811308ea23f448081271961044e76f8aad02c2044a09fc0b900ba0164165906b194102e616580b913f5048e28686f68173262c02e805902c202e4089c11305fe3c843a385f11ce9044e2ee8c34817319b423c82e513f9021e4468cb880bb261c0118025059601644e989dd13be275409089450dd21d2c11e89e680b301640438025017201740b28a8c8173021c02c89da80bb008c04389df00ba18d4165888f13aa044c4f340598cc219b41658025004603bc02c808702e24bbc461841f08a64e7491a83630172133c09140b9a5de2fb45f2840717cd021e02c80ef004a0b2c3368661010e02e420f845305ca4e741b18827122a27ac091c41f26da239460182012466054c9a940e78592048c07384a081730b2c04380b91425048e2c08d0481cf130468440b98596009404380f71582105c011895b00ba09ac32a866b0172066c07385590c7a1f4c3bb8043067e047c2868ac71e322b12073c52f249e14a419f8ac50a0a187c2fe40b98596021c07b802312b601743568aca810f048c07b80230cda03bc05c92ef00ba016430a813f1fde1f4c04381b918fd021e33580b900ba1954012866d01de4bbc09f86d30336050409186151fde1f4c07b808701ce04846ab861f05f62daa09fc12301ee008c33680ef01724bbc02e8059027e066c368872723de1f743a38163037208f449a41b9804620ec4a38b6d024e357c0bfc61f0ac618e20b1c0f718fe2cbc0afc161239104fe33580b9027e05062b8924e827f048c07b80ef017219b4977813f0b2a2dc42b18d66827f19b497780230b2a2dc42ca813f0e924c3c31c861f1acd04fe8e4859502c23582093c571027d048e07780230cda048c2388df5024e2be423a8ae8824f03bc33684711bea017401282d3024e11d43518a6f02821304570414185a648ac93187fb0e9a075493241278c3a01741698023017209ac02c861510762a8443c8a71024e4c4c2ac8563027e2bca093c6550fa61f4439986df025e0b0c33d857d15e9048e02e826b0caa1854011802503ee048c0938af905a618746238ed11b96464426286ad0fa61f7439986df092e1d34161817f0af2499411b80c310e9049e012802300ba048c05c8059022622144448aa9024e18f48ef85590c3e2bf409fc6610cd64ec441c850d252d049e02e80250046048c08986550c2a1f4c3ee86df0e9a368c01182cb23f9048e135887315d62bc41698c471da2372c261821502c61f4c3ee80d3024e1ccc3a6926b05865044932411389823b42074c56d14e1039e32a80870da61964473824b03361bac0ef822b00ea050205cc0ef0c6a008c33680b908e237d44bd40b981d2219c073805d04d6195402c80ef004a19b433089951312263c05c89930226151c2868983231e15b43e98edb0eee066c021833f023d044e20b85611e32266a05cc80b083e114c9ce923506c626449b690bf133202e44cd40e981de016402e865501ce03dc012811310520584165802302e218d43368661024604fc28682bd217a124c20f939d0b8a335c074908711da0484036936f13e504fe077853d246a101c51a4123988e03bc8fb87dd0e9a101c51d92350499044e414866d0cc220ac51189ed273a48d420f845314420d8c9b690bf144e02e451440e780ba008c0128a49132e048410a8a588137165444e405d804a19b402e80ef013637d42408113083e039c22941138ca6280a073c9fd0ace22742cd835d13fd026e012809b17fa194c0118bff00ba185431d86d9261e102c20688e917f22fdc7808c0081370174012809b01ee2abc3298a690ad222742ca8ab48173165c8b8409b859627ec02e8aad0046332c0b08b3f0ad20b348e4405d81de19b42388df5004601740898bfa80bb11d455880f717fd016602e898b0cda0b2c02e89fb050603bc011828d140a37d40b0847100b234d202ec6210c2a008c01282cb0caa017404d895b01ce0dc48e391df283e166c3e98777017203c407b80f5181e)) (q (ReplayFast.packedGroup 6 0x4202ac61f0b2a16a46e4401384d20172008c829002220bc009802189720b92009c011105e23444144011902e20a41b88013002202ac422883b1096008405084bf00aa18744274055a3be1f440978055109d028630b8053014211bc941881d084e3f748c6883503361f4c3298bbb0dbe0cfc2c9852c81571214056405580aa014c6d08801059e02aa056c05500a6212c7428f49097e213c13f88410ab6498c16782d701570a9440e40a180aa014c3268e0880274cc414480ab05de05fc00880ad01424d1c13285c91ef60b5c0098258851341dc0bfc0a104ca0044055805500a60bbc144817f0ae602b42e480a104ca0b0c47588930b6243ec8a142c3802205fc2b980ab05de02b42e480a104ca0dc416b8258851323cc45382571065096602a913922b2454c7af910304ae093c12c852082ff192c05582ef0022004c02a88e112720b5c9a38289223224ca008c915002205fc093892682ff0b0c48f801101420154029889904ca05fc71187d30fa2066c8f7812f058a237415282cf174624aa162d0a3117d0b0e2b880110142015444c826511410ade25c84f88513015402982888023004449542938a12142a008c2b70526004448a429380a63a147a484bf20e60a4c9f342b7922a121415b42c183a63d1a15bc91500a63a147a484bf0526249c15ac57523b90a4e13f8f07123d09fe02a8ee11e3a1564630427d8c3e1884599426f8c1e1814305861112a2154a126c3d510363e0a121c40d081632ba11ec26d04d62fb2117c19b0b6d08ae72b827d0bea17ec71042258aea0d6424786450cc6199472142238c02180c2478dd4843b14440c3852884330efc3bd4215895e0e9409e81371f61080603f800683d3109422941dda5763cd20e5c6570c2610bc2168030837300f409d8e7683631a0485a41a187a6364a0bec61f1cf905b60c0823f03d1058e30c80f72135049e2ba864a824722b41c48b6682270fec1d940ed80ce1d52073d16f0746443a05bc069046e4a8202cca7f14b5010699581dc804b3f3c3068dee80470164020899d004601640208a5700b20104505804100b200945278113024e04840b0805901ce01060938113016e008c165866d0cce048c02080ed02c605b450086670596008c05b8113024e19b4091804101da058c0b6816102424f8c523416d82c20d0c07b816102e2040480880f702c2269c5038e4513fa11cc2b2854b1285058e093866d016e048c4c1898b0432267a076c025132a19b40918025147a01040938025004602dc08982cb01ee0584336812302e2040480880ed02c611cc80d8643203a292c2b289b082c703dc0b08cb3002e34aa020c0250046049c08981f7149219b40918a05132e28fc090841701ee0d0c9e5871d0e4a1e1439886e90e82369424f93ab1b7210f41f783c100820eb426687910d61049e089805900460094165866d0cce19ac0938ca51a162b0c68a81210246340472293cb01ee105c38e87250f0a1ba43a08da51b7210f41cb8075067e0f7c1114127824e00941658a14824f19b41658059024e058c68382e5081a33ca0b1c66d0596049c0918a12824f008c16581130cce058c09389fb02da39140d0416d82420d0c9e584e325da1c72093c43100b2008c01282cb19562b2409081271d0e0dac3c441638596044c4fd8e1b02f905168e18ff482270b2c4ea80b70046261c08989a2826b275c4ef847313b5044e12b81128247107c76c411393a6277c4f0816105fe1d14097933313cd02e62418178816f016401180250172044c6208c3b016e130462440b780b202e40898c05016e009461d8121059630540118c4102c2048c2aa8e668247301460a82d31891044e0118059004a02e405b82cb0cd6044c6558d0f0242048c49d8d07024e3a1c3c491d30ef209fc7fa819b028233ba093d34d1a39048e16580590172044c65580b7004a343c09080231a2a18bc68e81270b3633f40919234824f0b2c65586550c32239c37d87e30e86405c6e885851a31044e05b802500b202e45278a0b0242008c52b816101cf4f8c53240b98c5e199c0738127022602dc05c82cb0cda04d40a280ef01ee4b94509414582fa284c241940b05b104d605c80b7024e044c01182cb026a4c1c090871d0e4a1cc437493ab23fa47d209ac0b70226008c33680ef01ee4b9451f866d01de4b9408980b701ee199c971840d1445049e0118667140a4b8c20689fc8227199c97189d7004603a620689de81cf11c46c740b9804a0b2c50a82cb0046199c01280b702e219ac52489b102c215bc98b885b043a04040b2825e816f008c4cb866700b202dc05c92e3110621fc09340b9881a263a05bc059133a199c165862f152d0176310926e80b302dc02e80b904d6195402c8023004a4c1c38e87850e6203a407381131e1e49bc2f78213024247846d784a30b02360a089c567016d039e98387270fba039a074c05d00b202e405b8023022603a47878af88227017402c80b9260e1c9c3ee80b701cf11e491c40b780ba02e402c80250cda02dc0738113026a0b944c74135a60e47bc3a387250dd208f43168d2b0cda0b92089c05d00b202e407393070e4a1ba405b8025026a18b4089413580b2017405b80e720d602e40d893070e4e1f74438886f159e2a740938ae302fe29ba089d06b260e47bc3a38ae1047a3572073c025059602dc02e80b900b2) (q (ReplayFast.packedGroup 6 0x2e1c32886150cb23fc4134872708e20ccc13d448fa76210a60de8220875b3fec7d9892921090e9632a8651168d0e26328930b08ea360a1c1c02d08524c8219ac64f0ca23262110c62f10bd021e0438220835b1274116416381ee4472071c0c90461021e0438b190ab214347ed819b02c60cd42b3828900a6185407190a30e4e19640d68559010e14347ed819b1632428c38e812f0ace18840b18cd72762001416d80530c6a27f415c82dd030a19ec2d3838281c70a246378be518d631342cb86d2810f0e242b3816300a6038c25c84af0512185420f8087074a4bec26989e30b56307a1d2c2891736007c62e43898ace12bc14480e30d0a123c31091c708e218542b384af05121f8c097816309720e244f18c1f260249521c4c1630ace0a2425792fc81c7159c2ac8163066a123c0718d310816348a071c5670ab2058c19a84af01c60e245d68bb5247e2ec2071c567051215640b18053066a185425787e30e620eb40718cb5195e48fc1d2448f8ace123a269c2890c2a1f8c97d812f18123c7c60f44b189622eb42cb8bb4896316642cf8d1e8957169444f43358a1a0cd21c1c62f12a24c8a006c00d06f20e0c7ba4493883e12d425584b1087a136c0e741638a1a058c2ac8b190ace0a247ed819b00a618542b48b2b16ba44b4851416382c6159c2b48b58858f124c16344a58202001a247c053258d058e24780530ab22c6423b8615094a066c0b184af8b2a16745da41638512058c32c8e251531129623b82890c2a30b4927833f0b26196436c87270ef207a4800448f894a066c0298567091e12bc4f18c1f0b3222b2257c19b00a63f7496344a58ab230b492785930ace0cfc14482c6892717cc21b448f97363f745c8435186a250a2212c59b0fb50f662b483d8882b156c18644058856127a1efc35308490cd61ae94288667066c1e6430d8b2a166c6a6405380a60ccc25c80050ab218cc172841f08fe397c1108fcf1c9614341a9830d068e47ec019840505320f7a199c56906660cd21f8c48517b6134c1d9433380a6156424983f10666149498d433387e2124c2868631000a15642528333082a11c421593c0882b18c424983f110720144002834d05fa14342ac848f094a4ec40e5833f1e02066c20a83b700660a6442f4415868e105426a8dcb0fa61ddc21b8b1d0d5a2cfa252c83900a21292247c49307e220e40288185107200142474493800a15649278c2d0cba0fc4122848f869a0bf42868631000a15640ee81bb10bd0fc62b389aa80a715a4029833487b3156c5914287805e0a1a1e6c52b0a5e18348e743c38ad2156c2478b7e8753168c19943358ab626d2143c02d003a482c2d184ae8443159c1d441ad8ad20f62029c0530c6200142ac885f03760e4417d8ddf1c39014e02981ad0ab214347ed81a7000a168c9de841f276200c408a86311bbe38220d6c0530ab214347ed81a70b46149c9d88635000a124c4bd82210d820d441e140538a1a18c40028559035a36649058287083e0f342928051066a0d1c10e8052879b00142ac85270cba19a41f84287835a066c58c850d0c6218d42ac897b10be06ec0d48051050d0c0618087de850f136429341ad8a1a00142ac8529185a19740d683530b8a09cc21241ad8ab230b428685290b4218c431a849312f60f3442f8287178206b41318ea31faa270a26cc5931b69109628683630849135e242839489ab2c9c5ba8a7902aa2d2a266c49f01f910be2178032898b120423544c391e2166499b44af800a156417d83430a4d129631881a9043a217a24fc63327811276838823085430bf447242218c620d946fb84931cde08841508464892f03dc3e74491896619ba247c47516dd116e12d83f90737108425a839a88a73d7c0eb90e2889f184c32f844e887b195c2108612885f04c4445442d82421a62212c2db068d104601182328543152445581170542238c5844405a1f206141a3440388ee275a1f8c36b08a5014e72c805287bf39642a743dd89a243021edc6d11ca649921eac59b21950f260dd93b487870bf40ee43c188520d3a1d6cd2d0816347a1d5c5db0b9a486a168c4bf05a10e9e23f921085a312e423f84f8810f021c62e80870a263272043c08705a222346384389975e12d41c443a5851232cc6268bf7084212d497d438985122e445d7842125f50dfe1bf83bf077a3f9a1bfd15d078e3faa1afc1e10b5204ac3dd8e92825304a411642d984d20d7a0f4c2d9131d004600881e8839700440e541dd802207721b5c0111c690cce0088332850b004414241b3802206ca1a7c01125e90d1e008936e86870044601433580224e62195c01121a10c360088fde85fb00449b642fb802221b217cc0111d110bde0088d9a85df00443f940b1802202c2018c01100610b6e008842485b303dc4eb42cd85122272163ceb10bde471a162c5a51ef90b0e3388cf4856b11d444e42a58c3e1e82144c6510c9e34da13fc2570d3509961a7872e80a706ec98c401180a600443418e45105109661938346813317ac2f9869e80a720a404c805311a105fe8e0870a8133014c04c8471100e212c4179079102d02b62cd889c815740a477481c92041014e242884b1d0a213c25f8f0700a6210202ec4b51c29004602e8011105247e415e405d90520ad402e40a187ce0da202ac55b00a9014e0298e851e9212fc13f405d857a) (ReplayFast.packedGroup 6 0x28da3b9c09b13c51d9e2ed80870c7a1f4c38b86c90ece1db659684af16691d9e04385db0c7a1f4c38b86c90e8a309c4db46c988162c6a289c0870d92144a3a7c5711859144e5e186150c7a1f4c3a785130ece2e842578b9c8a272e3c28989e28e9f2c142898b348d9315841ac85db010e188431b87d300ba188431b87d317861b243a787670816271239ac2b91c451b2630a86c90ece2f4c2578bbe8d933094a1389e280bb47bc3108bc30c2a1b2490487a101de194c328805c8e2f2c843ba8b648cab185463b876d19261c5c31c45fd895e324a2b0c5db010e1dcc2fe85610816166c5b38c948bfb1dcc23887350bb617f43a580870c4218e43e991ef0c2a48240778e190ca917f62fe859b0c42102414491cc8ee7176c3b9878118ee103463547818ee61cd43c08789081a1e1a3c4c40d0b2a347a3c0c6210ee6176ca0f8d468ee7021c2ed87890f021dca3c4c59b0e6a10243c3c2891fe11c5e2cb87168e6b306439a47818b36101c16647358bb649f22fec5db010e17f41448b570b361cd23bac4af17011dce2048c6c8edb187c3108c908ecf067c6da474f97261d3a02ec05d16f11cd644e87c5166211e459546c991222c0c3648b1a8e5b168c11a45db89720b9431a82b9097213c434285db0596061471845db8bb613c43428471010e1cb4057c0af1c311cb65e18d7b0e6a1cb23b0cb671375176e27887530596168c2ed86f92726181c019811f1d8a364c06c86c704691d4e5e1808706651d3e448889c815f0834057474b8b2a166c68f84791a8d1d162ca859b146d1cb63a286150dbe1f143fa872d18f51d163e28c788e6b35ec30a87350f8a1b7c3fa84090e5a31c239ac7c5081231ba396c2d124a91c5e6e787d28cab350436f42c78c2a1b7c4df86511aa5091e32a8aae83cf091c0f3424d8d320b1c12647058bd61c5a21bc437172e26fc382472b88ea2962094cea7025111ae319861308d60a6c019471b83ea18ea388c59b27991c1669f84091a4d1bee2b883948d8b14643628342869f0d3c51644b1896211dc5cb46f98d0a12421f8c68507e11bde2ca92288dcb16742cd8ba483ff07fc44e46c5814e01c404f80a911de001403686c483ff0a940ff46d380e201b404f91a68d8b015c2a893ee8d83293c1ce8a3880ff29dc5b4807f16211aee52a8a530d3e27d2358c0d71e86071c7ab46ad8c2a1f02351c0ef24691a7ea0187110ffd1a6e20589908d3316742cd8b068d2f167495b46938b2a17762d48414800f3eec8018006875b17741d6468b87c2011c04783d7014a0cf20fec03903f919fe120823f222919ee1528b6714bd19e64df8db10cef187c52f466ba58a1a2a333c89d08f22962326c64d0b5638da0e5c01d005e01cc0e5875e8c9b36b46b5464b86ee0e2c7c246498c9e1ee2320c59d179518eea12822c8bc746142f144918cae12421c4c64f0711181630285d58c2211ba1bfc07300da0dfc49843758baa0dd2316c3cf0b0b170c1454467a2fe161489b415382a6119a314c2dd133d085610a8f0c870f0e1c78643c1835e26621a0c341078200c230dc8d51d06416a301cee5038e3b9a2fec40d08122d922f4c44d0cd214b22f1cd21081634ba1d6ca210816289210ac21503920eb22eec40d081228ca2e6c5cd1e79176e25c88da8a6714cc29a853722cd14ce8838533222117561c583811e81173e4c78409132117361bd910685830b048778f33039a4372160d0fd058243222dfcf3306f643a21bac3751e8d16f67a3837b223516162c2918286eb445c1ba911a849b26fc5ba400d801a09322dccf69070a457a2c0c5812419169e5b4839d16f5162e0f084148b03456c779457fa2ce444429b916e890b12141ee42a186860a822bec7110c7115ee30e89e68af3166c63c4573a7563b4c98345638a0a3bda2b0cc6b08f231da2aaca8101ee2f222a9c07100da46822a7c3450511152e98587a080233bec1ae9421034e00422a4c07100da08ca214c571085114f628385bb259114ae2ca92868a4318d42bb45138ca2461a27ec5950f4113c627889f709e2021c3108a1b0c721f443ee812f0e9a298c78f93090ba22d9a278c08709e2165427e450b8b2a2d9a27ecb6713f113e65b38c8689e3021c277c6510b2a1f12274c9db08ea277a271c61509b716546e744d98a1a171204dc6510135135632887c4895f1864a1341b9817606e20bec59502f905a6062816885c302f417041758ae205d2110c5710441088e2ba822286a3143c1a8449d884639ea247c6191fdd116e32a8dd6882b194489943d98ade18a2061c0c31e090f0e05f93b2873719543694107942611dc5074099810e227404c92a2815f0e6c1d980af020e116a1a7c477148d0cce9c7889c845f16ac3de87f51ba61782043c3c30ab615a411780531666014c11780871e0227bc029822f081627d2137c485095d08be137808709de08ba137c569074a021c1178f010ab2156c2b484150786014c00286150fc61c54199822102ea123c13785a7037a006c015821d0cba0d3c213849d16ca2c2c5c08b43233e2dda199c569010e156c20a8e80845f1564043855b0ad210541e18053170e19441ec8333045d10562ca8b871e0207aa1e1c0870ab2135a117c621010e15641e184d51fba08bc20a44d58786471a269c0f71be214e2257c42709a242ba24ec47508162d82199c3591666))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c02e8635010e098415e90e722820c0c31a82bd067e15c431e87d30eee3da40e9824c813701740438bc3015a2f0c0cb863d0fa61ddc04d8436825f166c5e34107822a1fb206bc61d0f4102b69928107069e30cc9934047808e1c6a04cc25d015a026402a80870c2a035c0978e051bd203bc6bd813f0dbe1f4c948412f88e2021c41f84cd0cbe12d424f8d7b1c0603bc5b386670549035e02a86330132107c12e80ad08e2017431a8087061a187c31c87d1025e1d2c1ac85e90c1e14440df82bd03fe0a9a056c0ad0132091c12e805d0c6a021c31e87d30b861204163830d02e20af41b6916d01ae42f2056c099048e021c6f48d7b0159091e12e8087048e18f43e982c70b2a4acc6a3424784ba021c2cd82cd056e091c33c42b78c9e19e212ec25d01310a9609f8c1e84bb152c02a42478ca2101c6c141ff859e0a9204cc055010e1d1404c40d78b763c9a04cc09903fe17ac2fa865113c64cd49374099813211c41ee82468133026424280d68133026444e86530ca230e470f92a2848f35ec3d0861d0c3e2bf462284911ad1035e4df889d0bd617d432888912616035c0b18afe832f22742f580d78c6e1f4c6d882c70a9e4c2a057c0d70d623cc202ec197015e091c1ac833308e21d3c02e8087056e168c08f825d0c1a1444228836f07f90ade15b87d30c724c4c2224197848e02bc1ac874f010e065c3e983ad8c720e269898676866702bc123808706b218f43e981970ea6168c08f825d0a220ff41b78e04832f02bc1238359056e168c165819704590ade9c786150759091e057824708e21bec02e82470712021c15b424780ba021c199842518ca091c83c869b16b50f362d88afe875b2f0c36f42a5861a16542cd8ba31aa501760578021054a0174057830388e21bea152c087054a168c16586f91af60ade3a2867a854b4e3c5e1808709f20a9452f405d815e00843a982cb0b461be40578141010e35ec44e842518ca0c3413e861f00ba26420cbc11f0a2207d2057c3cd015e097431a85a31eca364c1658055032e0eb41e6824b010e4c941a78595257102be1e683ad08e2015418182b7015e12c224fc41f093e10f2258c41f1bfe126c26e8894887b0d8c1a982a0856f0c0c1e684b90d0a0eb42388eb509360adc17c8502879b12c402a8635079a168c165822d046a144c92780710a1a18c45ec8cd706a6364c17e80a5087a1d7c2bc43cd89620eb423880550c6a158441f841f079a066628681990bd10f3620f84cd0aee19a41e6852906c6127c362456180aa152c258c3030b460b2c11a83ad010e18d44bd9325069e1a142ca87651c9e3d92181c3ad0962021c5b3834e832f168c11983030aee065a123c425048e3192222c61f0b8a353a1d6c56100aa1754286875304ba047c6c983ad0607168c165823300e2143408f863119ae0d4c17e83fd26ae10f49c981311d3e111418143ad8ea6168c04383ad05961be46bd889d084a319413e85ce8bab158431a87530b460b2c12e8f650aee364c0cb82328b8b102c6c0419986c60d4c318850d05fa10f48fd8b0f07be48940cc456180aa158428687530b460b2c1168235023e483c6c9804b014a13fc1a9926705fa15e65e085c5075e49cc01944ffa54a07d222bc4ff08ae140a0ccc27303310d062ea83408ac318d43a985138b460b2c289822c899b107c6fa90f90999152e70b8e5f083e11fc26645138aee4ec40fa430386060c5c15344fd82a6480a19cc33926f513e69898b670fa62e5c5c986e50d3247bc9e5937f130913562ca859b19850f561ac874e84fb03dc123c8cb123618da04dc5f31139015602a8087048e09f404d8335056a13c404383d509222c545f389e3010e124426a8b8f27aa2fca26ac2cb0b461be45f5839d09aa1ec45f744d58b4605042048be4892303dc09f43d5866a0ad40438615154a2a0c54d8a6707aa29ec36c87a1033e45321eac4f10596168c37c8a9f073a0f543d88aa287ab168c0a08409153109f612382b500aa09f463f840b18e50ad62ca857884fb09f4123808707aa2fb444882b487ab03dc83e813f0ca2324a13ec2471536102c550424780aa021c30a86210c724c3c123842526161b62123c0870c4218e43e991ef048e4f841ea8247010e188431c87d323de4f84987861504fa474453a427d848e021c31086390fa647bc9f084f104fa1a1498782690c2a488426a8a810596168c24890cb15d9135604384d484fb021c310805504fa10942a5427d810e188431c87d323de091c9f0827d07ab16542cd8ada84fb091c04386210c721f4c8f793e10fb21c7c134827d14da2b5c56d92210ffe29f456c85a302821034566427d848e021c31086390fa647bc9f0930f0c2a47442058af4848f278c2ca80870c4222443d0409b98e6166c27c405d8b3618e498786150f420f5412340558ac20d643a785db010e015432a840b13dd0156310805d0ac20d6402a84711c7a021c31c87d323de09f404d86210c721f4c8f7921717862f3c3d0427d8c420d642388e3d010e278c61c84fc80bb0154238856106b21d3c2ed808704fa18e43e987170d921db48f78359010e017404dc11f0c1a471202ac56106b21d3c2ed80870c6a144c08f860d0c0e18049f887670e6a092c31e87d30d3e01542fe809b081631e22fec5fd18ed01565f7805513c51a7e35d87750d3e102c51a47758816) (ReplayFast.packedGroup 6 0xb84837846308c20cea05fc0c3017d022e0e5809f014a002408990ad05f243dc79e85cd011623220f4c3e52211072e1dd82950011044e79e8035005e442c00485cd09ce055c35386ab0d5e1acc37887011352424c089910503960eec1df83248397173405980a30632020c209902b07ca07a2089cf3d005e442c01a85cd02ae1abc38086a70d66139c00480a3078e1f941de8319061500be11b8fd9220e0024052809f1e7a0cb485682f921ee0d840e5802f022642b42e68327069239c41d9839f0d690ece04f80a505f243dc129877a873f4a6c0a54349806a0d22017d0f7218a00bc99d884686c30eec00482371fb20a561df9109078e0a54882432d83fa3cf2192d3fd221108de00491071e7a032485681fd88ba0b8483741e79e7a441c2e680b30076016c352925102950026004815982b2441a0e5c5df221d0566886840b0146029427290ad05ee3f6406690f70116028c05284e5215a0bdc7ec8f3d019a43dc2e6877b0d6a4a6c9668361005e052c089c5232209022e0fb820303cd002688680091fb2002e79e83e90b9a02cc052800b0ee21e5420983bb077e0f1c884910502b225ca005c5cd259a39ca004d107221a00248869109065a032c87b83e90b9a02cc00590f1249602da005d1090196002c9ad802f9e7a388c0fe90c480170cb41f485cd073d002606590f707d2173405980090d4a1abc92887010016104c2eb83250776044c8884009819643dc1f485cd0166029400484130bbe175c1dd910f222224dc08985c10a86072a005c5cd07d20da2004c0c9215a0fa42e687710ede4a6c00586950011002e06590f7014a08dc878800b076600bc0fa400b819643dc11b90f11e7a022c1e881ef220a388c00543a5a59a3cf42e68e72837b06f47ec43619cfe39c21a8c38b1e790c2e81581e983d24422177c3851e7908762eb90f683d304e484980dd0615079e0fd90c503de43c20dece731e79068e73f85231c4505f610e81bc817f1bb405f84e704ae05aa0aac1e9144504262d193b100be493c96e839302aa151c99b8651004619bc0df83d30466077c2e1836d0b2a04ac145873d02121b6a0bdc28b0d2215420aac39302023f6c28292dd0b46493c9d8805f02aa0b2c33781bf07a608cc0ef817b021226dc944817c82f718b42b590271df2072481841558b46017c7ed924f25ba0e4c080833f0c0218340f3828305de191423881550b46493c9d890271df20d448138ef9007207dc0df903102f6068c37a92471aee07d481c435183922f74818415586a215ac2af8ad31a4a32dc0aa8c1c86a304241d28351076a0d845b7855d16b10ed6535855d14e50d860aa843f1ae6278a1a8cb3b0aba2d12177c6d325ba0d847ed860d0b46493c1a893b100be0af408341e782024fc415984f1114a191c5a48b2517122dcc53b84b10b2a134a0bec5950829056e2838692818f089c2a3817d266d017e30385a300be0d447ed852706ae031c9a183af0bbe1a22063c6570c0e17fc344842f1b3a1afc1fd83790a9a0f3c0f8405f8cbe168c1da805f0a46085c1f0405f876a4d5c3f0870f0cc2195c30586070bfe18241dd85a303ee13e49fd86b90d7a017c11a868d026200fc78481e703e1017e9ab86bd00e2195c1dd805f0116084401980d9075e0f9406382390bae07c417786bf0d860cb40ad84ca876b181c69986610cae168c1da82331cb6160c02f8130876b197c2d1852307c2168c32f852307ae0ed46fe81f0876b4d0c1da422b8c2e08aa008c4bd002113e6296865d0c25136625483b0899b006c58644c580d2237a261d1010b7912d61b68227126a130c029921c896309ac1368b14893b167495e44918cb2452c3d044518abe094c0d79379242d0fd616e83f4840f09441034445810e2d9a103c19f040e19cc9bf44378b7e0e2c1bb8f30834b1d34393873b0ae502f60d381a50061018605e806086d70324838433b81b60cec1b541c7838e3d52212c56f1fb5108e04380d6881f095c1ed44078b4235d2152c595054a1622201c0870c710fce4d7847513650ef61f283bd0f3d0f7e8ff925107e6384c08643dd84a6095c4e043c1878226221eac5a1232d0e4e1ae92dc81333bec04c437f80a61e321b6c9350b62151a1a0c5c303e10c7618e82fa863f168c9e342c7858e0c7a199c60d0c0e143c083c63305fa041c018431d837e0a9a186c5a3034e0d8c7b242db8b4614440d2852c835b183466b82da81c7038c0d642c58cae12dc16242a78c660a9a100c47f02f102564e68a390202089c04a820113390c0e2ce8eb325790776293852900a20772166c6170c323082163cddb06390ade9558a54854f09d49df420d841a1272152c397081d06ee2d88648836718cc0d981bb068108c6038806d04610a163958a4684cb17fc337425d8f8a321a126ca8104fa2f22023c047278d091e30a87470e921c1436f42258c9e1b62111c40313b507fe21182648333088c1124197883e131208fc571072502b61398284813711dc13e405da71e1b7a02ac63500aa017404c809b015a143466b811f06a61b4c17e937509b102b604c850d0136047c2d1814100464a949e3804b09fe18ea04dc09901360f54056413f8b020dfa056c05d010e015404c809b17861d4c23880ad1af6098420f8199107e385c0778b67027e2362056c6571d5a108471e8e5107bd026e04c809b0ae2)) (q (ReplayFast.packedGroup 6 0x1cb2005cbc30db61cf410283031712169c4014009874615fa001c4890729000688380012212002c8158f3d0b9a00dc060803a8003000488280030d4a0212001c00100064412000c001006a003c7ec4001800200bc886400180123f6400083d1220a0eec005902b221610d402283811e7a505435386fd06950006000801d1d1500060048fd900020242017c3971e7a030401e4009801640ac004804f21590026005902b005e424c09d8008805f0e5c025910d09523cf4885910706fa0fe405a93eb237e41bc005902b09be00bc88684a9100a00b48dc402f81a20f9c1ef875d005e1dbc3bf841308fa156c198404f827a0022025cf3d016a00f68859109001640ac79e80370716138402d86a50d561bfc025803d1cda4412025c79124a20fa4270910907f6441c88885d31d6e14ec2d880a108fa16d431c84c7065e03b47c0403da216138479e838b07d2002c815803700b61abc3808413077625cc24a8f3d22160e2c005902b006e016c352879109c20ee201dc21f00b500262e68f3d009e00ec028800b205601dc069909300de034483780cf017600f4000804b1ce60eec1df92cd22120cdc19584d90312443487883e900c242b400484c5222100ee01d8f3d0b9a1e5a03bc04f001640ac01e80772216020419b83511e7a012c739879707761a9c36580fb086200ec02883650a460e5201dc1f70002098c01d408180ee442c005902b007a44241df8f3d0716012a03bc00b205600f479e807722120efc2e6804a80ef003c027c04f220900ee79e90c521ee388c0bb403587a200046c9400f9e7a02ec2e6910707ce002c815803d0e16016c93586a50d4e49443598369001e00ec837845d221a01848568035212604ec4af8083092a0eec8fd4061801640ac09e84e500c100d688385cd0176002c815803d00b60f9c352925106d2003c01d906f029e11748868073000200d41fd80b0806b002c815803d0176016c3528065222200d48818249167100d6921821c805f0344940810c8017002c01783a70201002e8838035221600041bb800b0ee24b3403b9109037a0f441b7400ba20e002c16f803522160ddc1f3802f09be3cf4060808108263f641dd8e7327921aac1ca86ff0a46015423e4077806a442c1bb80768017441c01a910b06ee0f9c01784df0002022c19b81ff2212364c7ec80bb0015022e2238431220e00d4885837707ce00bc26f847b0efe1d5c92887711c8e442404f84d10115027e33e84fa81170fe41d8898107763f6405d8412810300041b78035221600bc26f80c10716020201ac035005d0216a0a8f3c81030eec1e881e90825018605a87e91ce5013e4068f3c809739cc05a8962807705fc086402f805e00ec88380db01ba41bc849937123821c2c79e403b8206441c01d910b0002012c01d910b06ee289401d910706e2442c21880011e7a1c2c37f847b0097139c27090ad221a05340b7403b890200ec241804a8077112c88282ef08623cf401d94150d4e1bf412c91068097112c882847101de0f1479e838513ae30d45154039820203f4070844c806b11fc080400b877e11b2004c3fb07fd00060058fd91e7a032c87b8001221a00d485684e500720fa400485cd0166028c02790f10096085c71180610d4a1aac3788e6902d6424c12780ec809f13941f48e91016e1bc4966816b04ae0182025c04b0011002e000910d006a42b4272800a806b002405280a305ee03347ec90f7006a07dc0fd90f1009706540f9403580961ad405180a505ee3f6479e8035007202cc5d98219010a441488483bb12e5012e05180a505ee0e947ec40398002002430884950072012c84984ad0cd219b425b80811fb204e409d90ad2056033487b808b009a013c71190c5046a441410183c7160d022e00484950072012c84980811fb204ec81580df0002096c08240818002002424a804b04b6424c01c80c9215a04dc81580df1189012e00480a3039d00e6000815901661734000910d07d200e47ec804b215a3cf406690f7099200d43ca8793259a1acc73882530101012e000910d07d202cc27284c90e0e1bcc0b34039800244341f480090146032c06490f7215a139401c804b22060bd40b486ed0f221322025c0e5053e046201cc001221a032485684e50b9a02cc83781670dda0f7c8834001800200be8828f3d282a1a94001d2510296441a000c02f00120004001910b08ba441c8378f3d0e16470404f40038002002479e8003009641ba001c08b215a139c16785cd0166398473180030dae4a348e087010dde1aac209816b0e220182001c08b215a1734059810f021a0a0c00182eb05e600e2045c0090b9a029405182f71fb239cc35291ff011641bc04fd37102a2424a045c00900970a7c07289048003029404f910300023f6402590ad05f243dc11d8f3d006a43dc03285cd0166068c08e404ba2063cf40008fd900ca173405980350096442c273803902ae1a9435591ff0eaa1bc416a89a9021e424c280906e8003173405980cb01923cf487b90ad05ea012c88586750072000405f404b83fa441a01cc4e7259d0026004802f87ce441a004c08b1fb2079c882804b005e442c79e80c9215a139c06590f7001217340598e650072055c35785d70bbe1c04888910f08261fac1dd8e9b0a8100e60f3910501163f6406490ad1e7a002404f8e65006e00e481590c5220e) (q (ReplayFast.packedGroup 6 0x4d044d340e79372038402180e90336039c4d6859b1b69039e4dc80e1008603b43e991ef01cd03b68ef863d0c42014c4d240e980aa0e4c6e38025090215da073c76306ba4054240841881c326e41f980e1135a01540cd859b137236d402140e1937616844dc83f3136610344d58f0106ae26d478384c1136212dc33589b681bf051490440378c4a00da06ec54502f9024e286809281b7167c84840cf8a2a0f22063c50d0849004624580108187165411740c18b3a36ea05fd2e50cca216a05dc615092102de30c8d8b033e38ca059c0532625028620f8e1708fe397c8e5846880fb095c050402f8b2a478a00ec02f0166310405b8c1100fa2e544f18a051aa22fb411e801d188500be03e8b951642278c61f855f140a12643d7802e816f2e5459089e3016e30fc2af835f140902de59080b3188202dc2b58003183502de4f18b9500fa2c840598c410ade0bcc13082530ca23a3c181407d80fa278a059cb9513c616642228c4281630d3441c407d8b56310a03cc39d0b2e048498387230e3a1c9439e87850e621ba48ca84a11b5e050c2fb841b083a078c0f2807d00f216241fb9248813b02741ea404184a6067c0209220813f1864021408b9bde0152044c985042a2682021c08901522794021808b013d010e05489e501120eec1ae804313ae10341d389de815302240cc80b9015102b612b87ca811302b400189a3011227642cd89e70c9e25f44f240ad811202a64ec840913ad02260548003011102a604480a92242279c09a91dd0d0215642b789e1134616c4056834107a902b64f3864f00460c0c4de40a9811202a44eb80038aea000a054c089224203a44f389e30b56168432784bb090e47742ac856f0b86268c760830301523c8a044c3bb13b6279c32789e50c3a010c4eb80891e061f4c1aa89e28153008c4de40a18cb21d3417f815d26cd027e4ec840b13bd022e4ec859b0042275c09189e6811311c40bc8222808727642d08f0106ae278404580430cd6278a021c8190c6a0dc44ec8f0113c2022430f808b0c6e1f4c3d784bd096e27743bb89db1fea010c4c380f501e21854329841705261f1c4f180c710060e840c1868681173c044f0861f011218e43ee874d08e21fbc27484bb13ce3c1c25f8dfb09f6268c4ea815d239102262b3855b13ae3c044f0408581ee08aa041c6c114c102060268b1280ff188c91340778152172a03ac59f0db1018651c93f51339016e31993a280b314cc073401d84e2179400e40578c2e18645f44051844e1292027c1af0001012e1d582a88093187c2be853e807f014c01f404589763c8a01fc37f26261f743a68d8c807b1864085403b84aa07842cc86510c2a021c35687e30cb246743d082470b5a16bc39887150e2617b42f886b70b1e0824164803f0f4900de12882d7244d00d62ca859d17a500be3de849c803b16640f0826d07e9002600e82210006000401d800900a6297429b802f006e00d47f440378012007400080030442014c52e853703a23d8a017c01d054e002c0178009050e02f40f74035803a088400480530006000452e85371ec6002400e8001000608840298a5d0a6a0a0c1b880350b8644c2004c03b003a000414183711ed200dc0048fed006a44ba01dc185003a002c01782a70c6601241a183a924160bf401e82aa801300dc7b4801d0442002c017800105060dc40c4935b063a3fb48af8e7126a20ca4352914122d2491c11c81b70b82002201bc03b030a002c01b818d031600f622f8394806f00bc00e82a70442002c01b81a706660ea201bc01d044200047b481cd0016000c0d4804d1c0a00da01dc01d00023da40e68221001600bc153863300064f6415583a904e602b40d48669009a0b9401bc4b520a100d63d48e70805f01c40028073005e13ac424402f8152007411085c8803b002c1b88187003a14c42148283005e01bc038806d00e600147f68f69225e45a48b2909f016a4fe41f6875b2536470499c907b05463bc48ab402f803a143400581870852061469c82fb0721007674e800b8b6e0154001800b006a14bc33482e516e6185c5c4801d14ba16a4283802f162222c42c58b48806b000c2db805500162e2400e8a5d0ca200bc5888b69067e0d645b98617006e29dc0a48397006900de19f8b890a0e01fc01d401d800616dc02a800b17122da400e862f0e9e09140a0850d04420d3432e8037084e2dec5c6923f09ae2e0a005c00b0e9e16dc0018055003a18bc122850d044205d41a681410cba00dc215802f1bbe171c96f8395093611640d982f1007a259c15d845322ad00f615c81c4806f0d1c4a8400b8b6e0154001800b0cae109c02c85c30516070c3198088801716dc02a800300b2002c2e18036801716dc02a800324da2974017801d1bfe126c2e4828b03e2070c2d98bdd0c660334331866901120b9422b82cd0abe002a01bc037007a3e3c0e990ec807b07640ea8f36806f45447ae81d721c100be00185b700aa4ec40118e071fb6168c19f835b06b2143452e81bf005e00dc31d403b91622e245b485a70b521da42c4403780ea22c40ef82110aa22e245b4812b0f6a1cfc1e583970b4e00d62058bdb170500be2d193b100463f6c28681bf00aa1414458823303be00bc5b986171712177452e402f80b2161200ec07100da00742d18410803b001403680711d6a015c45b400f8046) (ReplayFast.packedGroup 6 0x168c6ed8230808b182c011802d097238c2016c41f005a11fc2798894805b198c011802d05fa08c418d8172805b1994331860b004605c4189820d1d4a038a015c117053e0a5c163401984f6010a007d1b30015001e01080d310d21a0c8f6862b0c8a001c077809d001e148c701854702aa506c0d78374801f03bc341862b0c8a15648f6800f0032092c065802b0a8e4cdc2ca85a90bc21ef43df87590ffe015c02e402ba5ca06847014019801e03bc341862b0c8a47b4016801925ca380c0d080a3023203940854019805a0274007802b23da151c0aa941b0d0618ac3229035004647b40d786bd00320c8490f842b01ca184c28c83748033008c0648587235e0064047809104360112016c02b00461a0c315800f013a47b483a8547008650640d782690c4e1af401687ab0d420a442d18f491c620b3c296832107a6393a016c62b20ea151c8f6804328321ffc99b402b801e03bc8f6802b0a8e23c40218451283100ae701908d04ed003e341862b0c8a15648f6800f049600ac01690750a8e23c4021809f26fe1c8c38181db08a202bc1e0402d801e47b4015862b021a40d418280ef0d0618ac32291ed1bfe126c08c802d0856042c72081550c2614640c7402b801e168c04483fd206a0c1404e91ed005624142e18f1702aa24d41b684c3086e192c0e48190811318ac83a91210a8e168c20881df02b64cda007c00f0c5647b404481df015641d44788043033e0b0c3919217283102be07b89f08157022404e903523da03bc9ff87fd0b0e487c01b809f042a04740574089813a03bc341862b0c8a47b407587fd021a027c0878587008600dc0558088821f03bc315810b11e205540558042821710ac0858e02821b1844072932081d71a0c315864520ea23c40aa8043013e02ae7ea855904d60e2c020409da3da070a003d1ed0386001a047c08f0122008c2c14007821e001c31586830c8a148c8f6862b021a048a003c00723da18ac08680ab013a4c8430680ab206a0c3c34786830196098c71885a3034214b204ec0cb23da18ac086868f0d060064a11808f0b4a2eac0c78036800f47b481a862b021a1a3c0928007062a0c3c04e85a304663d8499080eb084e0f0410a8efd02a502768f690350c5604343478125000e0c3c18a86830c8a126c6ff80eb0856367c09584650ffa146428b8215062e02742538d9502690276347833d09ba027409ac18f0c362b32075d321084e03ac10a83c0800f47b481a8853062a18ac08683830d061914291851b02564c8405e84271bfe03ac003412b88564cfa092d1ed0c561a0c0928644800f00dc00383c0824b0434055852302473bbc01b4007800e0e1c174411d8c522622089c38b006d043e31591ed021a3b9c817902d06fa00da086c0710201042e28c844e81a71a0c6e240b5a60e2812055c0ab0c06074c0e6901e80e7074c8724071883e2162037c985138205844e540638da22812014d16b050601bc038806d00e6429c89b8ff30052420414e829b224645cc9bb818100c64194069813b03da049423386dd25a601dc29884f480c745ac014908100e244dc14e829b0cfe01bc9bb806d1fe60a0c3d6912321d64ebc3848e5c805301b47f98071226e01bc853802722d60a0c99c86cf2552042c8328029053245cc9bb82411cba4d3c875402980de429c99c86d524461b3c35992a901aa01cc8bf806d1fe601c489b80630052448c11f8d77275e1dac0fb8f8b02da02d43bd839924fd042e141806f214e4ce436786b300e645fc03681b91fe500c62938d390c66077419c8030813f00e4502809f020b103401b409f8006040a01cc103007215d48ee8102807300e409981028073041425d8103013e1234012c35d246a00940268038813f262c0218a03141200dc04f8a0d0c9e280414684170b2a1b6424b877907024eea082c037081227fa081ca0d1416031c50440fb8be203d6029863881db0d1401b40e7a61e100a063c4e30c3a021c75440398072115201bc037145100f62ce803c81871864171839b0cb2092c0cd873b224e08b201bc0210186270c07380c713da03b45078037145903b60768559018603d44e140ed818e27b407380210186270c24e87bd23de485c02140c781ce031c07680210186270c2ac8323141e010c10389fc818f008406189c304a603b414480c7144e15bc6a88a0f04c23a3c34b40c78186270c010849d0f7a1ebc24c89fc8187165407680fb0d060b2c02180c705620c8c6a8855913fa28b45138623091e030a063c0c701cf16ac51640c7818e039c51640c793da010c01080ed0fea1fdc8f787590ffe289c08280c681cf27b407389fc81f703ec2ac8021141e095c2ca80ed051215bc51385a90bc21ef48be804281f7008450782570b2a03ec513855f0b5217843de91ef0086040c082c19b0da227f2081c5a317ba05ea07dca0f145a010c07680c70336008412b83db13f903d62cc802101da0a241918043007a27b2076ca2b051203b451640f1804a0152076c5950845039e16e929c815f0b04057837d1e7e071c79740e1a5ca19940c9402181c2039c010847f02f226ac20489ac81cf03b44dc808701ce1d82076c9af0c2e039c07091dd0ade26d400189ab081226b425d81b1137612fc31181ba81cf16544db40e193660384001840d135503864dc80e101ce11c40bc8055010e066c4dd89b90086)))) (q (q (ReplayFast.packedGroup 6 0xe601c91d3008900e60cd8039008501160218a610b2a18641128a6480731b4404f403394ca040c4dc82d3008600cc51c899d081e3d6c988819b14ba1d1c8f78dc727962912019c59b00861864056402d9dfa101427e4019803200b420180190c3a2142016c02d00661f4c01c89e30fa60114371806700ca166c43d8db9028603bc4a480111279011698780190c2a089442840398ca21654943801880671f4c01987af00d201ac6ec91ef1172235c454921711e900ce3e987330066278a016c7d3005a00e43e9802d13c500e63e9873300671ecc484402d8e6600b446b87b3122100b600c806b00d225b40594019805a20940198019102500ce40780390066010a01cc19f008500ce30c825500ca01a40a385f500b1006601c806700d601940268961110e00644a98da50f1e1bac0444019808a011c026896f0d0200cc00c404d808e20f401c804d0f6e1cec016806700d201b402e891680db00e402286810f0601343da874300da1c54033806b0946179c2ca87e2809b0114340803900d601a40268dd900db019c03589591b4a12841688948809b1e3c39d802d00ce01a4026808d1245013603580691bb1006625c8018808f0134443887b0072011c439404d80da2142023c06b105900e601c89110072221c01c8045008e01dc4b78e3901de013203bc03900ce01944a980770e721ba4044cdb911ad01de01c8088808f00e40238da90dc21cc40444047805a24b201cc06b00d200e4036887b008e01da036c06700d601a40368da90dce1b8439e87311bb20236708890880db00b4033806911ee248c2ca806c807300e40464077805a019c03488611c22218a01cc06b00d237643db873b007200b403b403980d601a46ec87b70e76019c708803914090236022813312d1013602688d681131ecc46b407791ee1ecc460406d91ce230202ece11120501660328069018216748cd40338fc21c3a016c02d0066015e2438006806722044bc8033129e234c2ca865100ce019446640339102015c45a89790b2a1634033806b00ca01a4469890d27ba1cdc33887190e7a00cc10585630b1d015e2c6802d0d0a019c03582cb0df2257402b874300b212844a784bf09720994050405792f201ac03487b500ad0166440806700ca1ba46dc88d280af37644bf402d805a015c4bf802d107a015c4ae806700d63744260897900d61fe202bc007106e015c241883080af1634003847100ce01ac0348da51c561e2c19f873d00ae278c46b85910876210a02bc06b00ce36943c7873b0f662082026cde30f6500b60228007005a2444327804d00ae120c47f4057917a019c03288cd10c101362ce859b115e0b1447d402d809a010c033806500d21ecc39c86e91b7221dc20588e70b3a00b2026c00700d601a402687b30e6e1cf424189491bb2254a026c0070906231a023ce3f0e6d0116469861912fe193c035806912ea25e2019c33f00d6036c1ae8940805b21ac16288568057010c983809e805302d402140278b0200da00cc0231c6100261ac8008802b009c07e400d85023192004c481071d00160148015001a168c0118549000a045421e8018800b008c002802911ca0024288841f1f9a18cc7a4802b089238c40df8309055d00ae00a800d0b46006600c8f64801b001401488e50a3a146c00a800d006d00563198e05002a1eb40cb40159c0a1fbc002802911ca14442d18023008d0026002802911ca14442d1802300561fbc7028015001100ae002802911ca143c288841f1f9a0064011802b097a00b41868106805b168c2a4851d027d00ae0148023000a107c7e688e50a22143c2d18019061a00ac08394010aa500ae002841f00523f3447285110a1e00642bb830d020e024c756881512ae01dc02c4029830a00b4014847f00320014022803305320a6c02f828301b200ac354842f0d7a04c4035925d06e60ebc0da92c30472035493f927307c61722022c02d0cbe0b9402f86570b4600641db85771e1500b6014847f0cbe0b94303805f0cae00640028633083e14c40c2802d25821d7c23783fb053a155a016c185050600cc06c829b05321b1c35486bd075e08e40158e0124ba0b6c0da81f50f9a0604088402b830a00cc14c86bd01b21b1c1d7823905361aa4035865705061a3c06882bd060e4b0c93f927307de0ab436140298cbe017c32b8005083e11348fd841f030a181c2354019800a107c241801906ba00a432d86070cae064c8fd846a8053168c00c8483000a008c472851d0a92127a00cc483000a18cc011841f23b21cbc70186690cca197c32288e5099a005628d8046800b183c13a800519ae005424180fd1c050056002860f0b4614b4014852719ae15640cd8015074e09d413380fd1c0611c42f1863d0fa647bc00c40298c1e335c13a80fd1c090056002827504e6005407e828e800b09d4305800500da10f2002c02d04ea001407e8e16800b00ac13a82730c16008c2d1843d06b24f1c00285230052154c3f3883f109900ae225923504e609d4016832b0c1e18cc01580230896124c305847109060c7c2d1819b087a0014267823121120e6c1258913121e339c48540158046107c2d2808d002a01349e3402b805600b63078cd6805709d43058045005610f41d3402b82e2183c2d1804504ea182c21e852d004600b4255836b24ae0334276802b0c09011601180a7008a) (ReplayFast.packedGroup 6 0x18e43e991ef0036320c5b8921717920074034401b810e47c431c87d323de13c402a847704fa2a9453a9217049a00742068af4802312dc00840178be21874310827b17e5004e16980c2802302440098043142a005c008801b0c3200840188a3d097212346bd807c8063010c4ca80f71e2a027a008c04500161f4c30a801109b62bb2008c011001600c43e9861509b63562018c0530062005c83c805108e211dc0cd803700aa00e46fc860d0c02143c3864045802613c2018ca510426004c607803117d60b5c13f8b1e8063319400740118086005c25c8213008a00c4245835d002250840d6808701de3f3c238863d0fa649bc3d78a51149a17e42d582a4806301540cd8a31010e00c2022c04500aa066c043808f00d5011610080168083021c0788fc11df5005e0098a15008629244ca8a5102c2186432780450096010400b808280831864327804519b62e9c020907d18a2001466440178b361654169801700ba0aa45e880931a8501760438d788097058402585930b2a336413582d301021c840cd93171495012e30c864f02c2020c36f874702be2d02020c2d70c9e0584025906c8027010404680330026002c3e98e3b09b5010604a805d011a00cc528864f0026002c3e9922d0082022a02ec061011a00cc528864f0026002c9878e3b003a01747078c2280bb02340198061003a01540cd8a510c3a004c029805c80c301840468e3b002600cc00587d309b635c2020c08d0066294430e801300a601740cd804100a9018604a84df020a0234019801300161f4c71d800f09b616742cd801300c2001497b4061811a01840194095811a00cc528861d0c9e004c0298c650f4102360468043013e28f44ca8d7b04d614e4048c595149902363f38013811a004c61d8c8d1c7602445e8859d16f6485c8e9822514a10246528808d002602446a1859b0b4630ec6468aef1c7608943ac809501ee356c5bd8d790ffe29749e9804c812b023400980911a86166c3278c3b0ea23232048c08d00262bbc61d809301222942049c0ef01ee00446ad40918c9e02340098c8d18760b646bc40138086294430e864f011a38ec00980930ad22d8c0738e0e8027004c0488a51003a021c30e864f0f42165403040138122294430e864f010e024c24584bd00220d74a1081ad01de11342388db10b2a010c0098c8a812701540cd87a10b36308ca0b8c748123021c528864f139216740468e3b16f9023e2ce859b177902365288007090621a401b84710152265451e89f302ca0084134864f27c2058c3a887230e4a0cfc2c9871f0e8210ec21c8a4b0bee15942d892c8811740346ac40498a120122044ca3f16b6010a041c2d30f91013e0d7804f0c8640c2040d333034a1fea03cc08708ea41f43b9405b859e016a03ac47712ed01b62ce85951751019e63286de80c7319436884d480bf48d40408040806b00d423a8440808316846e3808b097a02641ae868a8077018c02140318b3601aa016cc651fba1bda00fd1e10bf61f3a00ec4bb00be5002007c00b0fa6014c30a86df16ce4e9a005c00b001e014c31e8471040203c40cd800b000a014c989801d173204bc035401d81ea15ec07a85eb0c2a01b46c5400f80160014029863d08e24c4c0078bd701e216740cd806b0039003e029863d08f2003c005800500a618f423880f50bd64c4c30a817901e21bec691819b177201d460f400f80a60e2407a400b81ea187c029931314be014c31e9313069e003c011800b00a618f423885a30a1a00e420280b10aa602f2007c0532626480407a861f001e297c02980f50bd617c431e931300d6066c30a86d923a6143401c801f08ee0e2c5e5804116e9007e5dc92211355003e02993132402185407a85eb048e002c141800f182e278c00f86970d6e00ec2d783eb018a0b9c0d58066801f014c9898b988017002c029863d26260a12005c0530c7a11c407a861f2626020c1a78a5f005a15c4286811f00160d6c00780cf0d121494018402d80a64c4c07a861f0c7a297c1a7826f14a201e44cf812108e2040449a802d1ffd020e03c8053262603d430f863d14be0b2c34285ef069e09bc52884710c2a298c4cf859508b610b425f8a3b233242ba03cc635020501d6036807480ef46c4150406da3a64c3c07d827a80d702ec2f585f5257d01a62068a3e80330064114406780324c32032c243140901866b88aed20fa356202ec6390fa647bc03082810d460172030c6390fa647bc3688aaf00a2332202ec0870c721f4c8f786d119b212bc65e40598abe1272028c0f70502084c75740458b3a058496d4039880e0152019c01b283a006c52b8033097a00942408104806729842ca8043044e3c54081401b8072011402e8083006627340308059044e040404a8051014a025c065875f003640fc81281f303f240da019c04500ba020c01c8033143a019425c85a328024e4c06c4065803201745278045147226745308043044e01e4081405d8966195c0198a1d0d0a01741658e3080bb3624022806114722674021861914c2165c32886590dd623340a18a4501de1084200804c80b3011451c83a706b201362048036808b040c08d8045139a29842cc80479e2a010a022c11b097600cc50e82cb0b4a011408086f9006628744ce8a4f024250043f08de6808b16940198a1d0596267434284ab281e1f8452781210369)) (q (ReplayFast.packedGroup 6 0x1e003806e8093001c1ee4047800e2cda005c1270015011600387a28083001c8fe403f8912002a01ec63f001500ee0038a128073001c0b84037800e284201ac007131900ce0038a168063001c50d402f800e287a015c007143100a60038260804b190c005401f800e270200ed1dd0015005e0118007025100462b7800a8007000c005400985a6027a003c0050012001c517802b081628fa003c00b0b4200941588009000a27c401080430c32001c0088653007a271c019819b21461c9c32c85951485001e0058007004a190c00e4009a71e010c0028017001203dc00f869b0111007e00b8021003e002c00280250562010ca0d803d11e1007e00b801f008600cc0cd839b013d007e00280430b2a4cd200bc00b004a0ac400f859d0b2a005c5d0800b0b26001c0128643008611c406f8bc30022007200bc00b004a00140038643002e164c7be8471008616542cd803101be040400882b1276200bc0e08d4d005207aa018c00b0086001c238803100223fd43be87270502066c019c00b004a001c32186830b6e0422018c00b004a0ac463c401f8016001c238801f008500be005802505620f62012c00b10d2002c0028007090e00940828088804b00140808024805b01ec005402b80ae002a014c55f009d00967758019209100760058017064600143418301062e3934188802d00420074a0d800d005224d200ec09f0016005c18b8323000a04047be8021003a0c040168025005e002c11d8005000e11c41798043001a094c77c9069138e0f0c2e8802a805f415c0ec8eec805b21a4005402581fe4c748218ee9207a40cc0eb82bf20423ff46cc93950259007606e80fe802f002c43480250d11005600a8f63002a005c8b24015803a00647b44005801618ac241800500e2120c003800505660382002c00b0332120c00280b9002a0e9c70180ef1786011c03240158016120c0168405000a001c13080b90c66107c1b183530a32148c9c68b0f0542011400a80e0805b002c2418633083e191405f865b0cca476487c8015093d00ae00f85f3129900261b3800880530c8416588f104a6452416e809e8013015c00440258d7e00761bc803680370ddc01b401986f600da00bc38d006d003e2398036801b15ac01b40098012089a005c033001300240078005001e002c029800f1d5a195c0048d99241601da005c00b002e002401f801700be003a005cd7b0012002c3e991ef001e021c029819b01ae0074351800c802f0024002800e8013003c0048016801f010c0128019001e00a42d1801b0336021c2ca806a8053168c00d819b010e47c44f186390fa647bca0b8281190603dc552401b8282006a007c0250032003c014802d0a1a00aa016c01b13c6066c043802d00d500a632880190a1a009400780870b2a031c014802b807210a40c38220805318d427b889c8033006400780870c2a00a41d687d309b62bec03c8d7e80334e3c012800f010e008401483ad0fa614ac4f18019140a324c7248d828033021c1d687d10e52325c23a906b20fa03e40798aa515f60f347ee81af04d2067402480188053021c1d687d90e3e170c3268025010e008431a81010572414c2a39337126a14f4a0d4025801e002c3e991ef010e0094017802b08e201d423a80370076281401486fb04f24f2c2198af31e322bd2017c00b0fa600948f7861509b6333c99b93068057002c3e98025010e185413e802b271e352436f402b80161f4c0128edf018e4cda012d38f0c2a019a00ec0550336018a007c00f040200d400e9201001e008430a80250fa647bc36f85f50ca22f7c9108890804b021c00583ad0c7218f478085eb00610076007801d09e2002c3e980870096003c00e84f100161f4c8f78041006a18546a48c65004a03dc015402589b635aa007c00f004a01540cd803500a212140264025801e12cc32b84f12802015490584f107e20092007c055033600d40108d7b001e00bc2cd805b23c62fca02dc59b00b500be63d802f1aa5016e04380ba80a3002c3e991ef18561b44663400f80161f4c01a8615001e136c6a9400f8b36003a01fd23b001d00d601f808726261f4c8f7802116ce01b4632937f006a3c3c2ca8554807f00fc00e80550336021c98987d323de018c5b3403f810e187432787a1010e4c4c3ee874d0fa61ccc8f78c650b2a014401f805b006a15cc509405b89aa0804667403f810e4c4c3ee874d0b2a014463285a30fa647bc30e809b01ee4f2c01b800d24de13546548f010336099c01181290c6a13c402d803e80831fbc02040538c6a03a2020c005002d00d6368819b00820152016c0350059014653a8aff156a0bb4563404b8c2a1b7c5b393a8808b18cc9bd8612804b006c01080370ada0114012804304fa066c7ee8988804b010c00b80370042006c0cd856d0049011601b801b0ace005c0cd847704460096a0b89f0802f18d415c8025003600dc00b85230b01005e04380371ed20e2c00b4025803618d401b835d097a021c91a80250d9a110c15c81851f9a15dc2dc40178036066c02180870c7a1f4c8f78fdd002e0cd415a87a0806300dc23b864104b9006e02a801b1b8e14841c9401b810e00dc00d80310ca211dc31e83550fa500c601b8087003600c42858b74806300dc02a801b09e200c464393d500d200745cf4031806e021c277801b89e2015404389e323e2) (q (ReplayFast.packedGroup 4 0x10c01080010056297c12b809f0006083c9324003800a151a000c013000a010c004803b01ee001c00a800b000614c40808001001a16c40174001800a000401d80f7001e008c019868f07aa00dc2cd80ed0109004e01a80098042004c4cf80091eb5004e02180210c32001c2ac82570026298c040809e80271654009400b802e273c02180170042067c2ce800b00861c8c13d85f51c5d002e34e800b14c5005e01085b1002e0124004807e802f001c2ac85b10c9e010c30c8303003d00060008006802719442d487c0801b170c8334007803a001c006859514c500360028017000e44840108257275201049034007800a00340108029000d003600b800d000a010c52a8013020200e499b80450bb24072009c0230b46193c009809e801b001432791210b5616540108003001a4ca200bc043013e00140238f150b2a00c2000c03d000100560128000800f00e40808015000e23c412f4015808607dc00a8021002e094408080291bda02da00bc0150042010c017864f016d005600d88b3266e010c103809e801716a402c4001805a002c01f801500220004005803f0b863dac08282b680030084005803f0032009c00a851f0a46439402581c90052005c000401b808e010a005c00b0035012e039913c8037006c7b3801922c1006e089801b1ec5) (ReplayFast.packedGroup 0 0x70022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34651 : (runProg 6 (evenMask 217) (s34651,get4 s34651 0) p34651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h3 h12 h15 h28 h30 h40 h46 h56 h64 h68 h76 h78 h84 h87 h90 h93 h99 h107 h114 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s34651 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3915,Z7059,(R u1 Z4 1)⟩,⟨Z1086,(R (R (R Z4816 u12 12) u76 76) u93 93),Z1086,Z1086⟩,⟨(R u40 Z2031 40),(R (R Z5335 u90 90) u93 93),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 Z2955 121),Z6184,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R Z4115 u78 78),Z7288,Z268⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4933 u78 78) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2270 107),Z5468,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3302 126),Z6484,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4384 u93 93),Z7587,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1633,(R (R Z5056 u78 78) u127 127),Z1633,Z1633⟩,⟨(R Z2505 u104 104),Z5610,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3505,(R Z6753 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R Z4732 u127 127),Z7839,(R u1 Z823 1)⟩,⟨(R u40 Z1829 40),(R (R Z5174 u84 84) u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2729,(R Z5846 u127 127),Z2729,Z2729⟩,⟨Z3727,(R (R Z6866 u68 68) u99 99),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3995 u12 12) u76 76) u93 93),Z7084,(R u65 Z25 65)⟩,⟨Z1115,(R (R Z4838 u12 12) u76 76),Z1115,Z1115⟩,⟨(R u121 Z2115 121),(R Z5363 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6252,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4172 u84 84),Z7366,(R u71 Z319 71)⟩,⟨Z1381,(R Z4959 u78 78),Z1381,Z1381⟩,⟨(R Z2319 u46 46),(R Z5511 u93 93),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3339,(R Z6568 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z609,Z4452,Z7622,Z609⟩,⟨Z1656,(R (R Z5081 u84 84) u90 90),Z1656,Z1656⟩,⟨(R u114 Z2599 114),Z5661,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3566,(R Z6789 u68 68),Z3566,Z3566⟩⟩,⟨⟨Z878,(R (R (R Z4751 u12 12) u76 76) u84 84),Z878,Z878⟩,⟨Z1888,(R Z5218 u117 117),Z1888,Z1888⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z5957 u68 68),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3763,Z6892,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4030 u12 12) u76 76),Z7124,(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R (R Z4863 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,(R Z5401 u90 90),Z2164,Z2164⟩,⟨Z3116,Z6320,Z3116,Z3116⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4263 u90 90),(R Z7472 u99 99),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1464,(R Z4983 u78 78),Z1464,Z1464⟩,⟨Z2404,(R Z5537 u93 93),Z2404,Z2404⟩,⟨Z3385,Z6700,Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4547,(R Z7695 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1713,(R (R Z5107 u84 84) u93 93),Z1713,Z1713⟩,⟨Z2640,(R Z5728 u117 117),Z2640,Z2640⟩,⟨Z3611,(R Z6810 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4771 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5263,Z1931,Z1931⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6024 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3829,Z6928,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R (R Z4067 u78 78) u93 93),(R Z7156 u99 99),(R (R Z166 u3 3) u12 12)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2228 107),Z5435,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3199 126),(R Z6409 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4322,Z7521,(R u65 Z422 65)⟩,⟨(R Z1574 u15 15),(R Z5013 u78 78),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u40 Z2459 40),(R (R Z5568 u93 93) u117 117),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3451,(R Z6732 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z774,(R Z4647 u127 127),(R (R Z7750 u28 28) u99 99),Z774⟩,⟨(R u114 Z1757 114),(R Z5138 u84 84),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2674,(R Z5770 u117 117),Z2674,Z2674⟩,⟨Z3661,(R (R Z6840 u28 28) u68 68),Z3661,Z3661⟩⟩,⟨⟨Z1032,(R (R (R Z4794 u12 12) u76 76) u90 90),Z1032,Z1032⟩,⟨(R Z1976 u104 104),(R (R Z5313 u90 90) u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6092,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3868,Z6980,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3975 u12 12) u76 76) u78 78),Z7064,(R u1 Z12 1)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5340 u90 90),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u121 Z2959 121),(R Z6196 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z272,(R (R Z4120 u78 78) u127 127),Z7298,Z272⟩,⟨Z1358,(R (R Z4941 u78 78) u90 90),Z1358,Z1358⟩,⟨(R u107 Z2276 107),Z5481,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3318,(R Z6508 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z493,(R (R Z4407 u93 93) u117 117),(R Z7591 u28 28),Z493⟩,⟨Z1639,(R Z5065 u84 84),Z1639,Z1639⟩,⟨(R u57 Z2521 57),(R Z5616 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3521,(R (R Z6757 u68 68) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4736 u12 12) u76 76) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1835 40),(R (R Z5188 u84 84) u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2740,(R Z5868 u127 127),Z2740,Z2740⟩,⟨Z3737,(R Z6878 u68 68),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4002 u12 12) u76 76),Z7096,(R u65 Z29 65)⟩,⟨Z1121,(R (R (R Z4845 u12 12) u76 76) u117 117),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5371 u90 90),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),Z6264,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4187 u84 84) u127 127),Z7397,(R u71 Z326 71)⟩,⟨Z1390,(R (R Z4965 u78 78) u127 127),Z1390,Z1390⟩,⟨Z2336,(R (R Z5517 u93 93) u117 117),Z2336,Z2336⟩,⟨Z3353,Z6592,Z3353,Z3353⟩⟩,⟨⟨(R Z623 u15 15),Z4464,Z7641,(R Z623 u15 15)⟩,⟨(R u1 Z1666 1),(R (R Z5088 u84 84) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2608 114) u122 122),Z5680,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3572,(R Z6794 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5231 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u56 Z2826 56),(R Z5968 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3789,Z6897,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R Z7130 u28 28) u99 99),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R (R Z4876 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,(R (R Z5417 u90 90) u127 127),Z2173,Z2173⟩,⟨(R Z3120 u122 122),Z6348,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4284 u90 90),Z7497,(R u71 Z362 71)⟩,⟨(R Z1472 u30 30),(R Z4989 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z5543 u93 93),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3412,(R Z6715 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z736 71),(R Z4575 u117 117),Z7703,(R u71 Z736 71)⟩,⟨(R Z1735 u50 50),(R (R Z5113 u84 84) u93 93),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2652,Z5736,Z2652,Z2652⟩,⟨Z3616,(R Z6816 u68 68),Z3616,Z3616⟩⟩,⟨⟨Z973,(R (R Z4776 u12 12) u76 76),Z973,Z973⟩,⟨(R u40 Z1940 40),(R Z5273 u117 117),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6032,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3837,Z6937,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4076 u78 78),Z7172,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z4907 u78 78) u84 84) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2238 107),(R Z5442 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3207 126),(R Z6424 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4344,(R Z7548 u99 99),(R u65 Z430 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5020 u78 78) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5580 u93 93) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3456,(R Z6737 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R Z782 u15 15),(R Z4659 u117 117),(R Z7757 u28 28),(R Z782 u15 15)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5146 u84 84),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u56 Z2684 56),(R Z5782 u127 127),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3671,(R (R Z6846 u28 28) u68 68),Z3671,Z3671⟩⟩,⟨⟨Z1046,(R (R (R Z4799 u12 12) u76 76) u93 93),Z1046,Z1046⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5317 u90 90),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2937 57),Z6116,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3876,(R (R Z6994 u28 28) u99 99),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7072 u28 28),(R u1 Z17 1)⟩,⟨Z1105,(R (R Z4827 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5345 u90 90),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u121 Z2963 121),Z6212,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4128 u84 84) u90 90),Z7303,(R Z295 u78 78)⟩,⟨(R Z1363 u28 28),(R (R Z4950 u78 78) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,Z5489,Z2285,Z2285⟩,⟨Z3322,Z6528,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z4419 u93 93) u127 127),(R Z7596 u28 28),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1644,(R Z5071 u84 84),Z1644,Z1644⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5631 u127 127),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3531,(R Z6770 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4740 u12 12) u76 76) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),(R Z5196 u90 90),(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,⟨Z2745,Z5886,Z2745,Z2745⟩,⟨Z3750,Z6884,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4011 u12 12) u76 76),Z7105,(R u65 Z34 65)⟩,⟨Z1126,(R (R Z4851 u12 12) u76 76),Z1126,Z1126⟩,⟨Z2136,(R Z5377 u90 90),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6288,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4200 u93 93),(R Z7424 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1427,(R (R Z4972 u78 78) u93 93),Z1427,Z1427⟩,⟨Z2346,(R Z5522 u93 93),Z2346,Z2346⟩,⟨Z3372,Z6628,Z3372,Z3372⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4472,(R Z7651 u28 28),(R (R Z649 u78 78) u93 93)⟩,⟨(R u1 Z1675 1),(R Z5095 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z5692 u127 127),Z2613,Z2613⟩,⟨Z3589,(R (R Z6799 u68 68) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R Z938 u3 3),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1919,Z5251,Z1919,Z1919⟩,⟨(R u56 Z2830 56),(R Z5984 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3805,Z6918,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7135 u28 28),(R u65 Z71 65)⟩,⟨Z1193,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1193,Z1193⟩,⟨(R Z2186 u122 122),(R Z5423 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6364 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4306 u90 90),Z7508,(R u1 Z389 1)⟩,⟨Z1554,(R Z4995 u78 78),Z1554,Z1554⟩,⟨(R u107 Z2428 107),(R Z5549 u93 93),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3425,(R Z6719 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),Z4584,Z7732,(R u71 Z745 71)⟩,⟨(R u114 Z1744 114),(R Z5122 u84 84),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2662 u99 99),(R Z5748 u117 117),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3632,(R (R Z6822 u68 68) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z980,(R (R (R Z4784 u12 12) u76 76) u90 90),Z980,Z980⟩,⟨Z1957,Z5290,Z1957,Z1957⟩,⟨(R u56 Z2882 56),Z6048,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3858,Z6942,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4084 u78 78),(R Z7220 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1254 57),(R (R Z4914 u78 78) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R Z5453 u127 127),Z2242,Z2242⟩,⟨Z3228,Z6448,Z3228,Z3228⟩⟩,⟨⟨Z447,Z4364,(R Z7568 u28 28),Z447⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5035 u78 78) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2487,Z5591,Z2487,Z2487⟩,⟨Z3472,(R (R Z6741 u68 68) u99 99),Z3472,Z3472⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4696 u117 117),(R Z7780 u99 99),(R (R Z807 u76 76) u78 78)⟩,⟨Z1818,(R (R Z5153 u84 84) u117 117),Z1818,Z1818⟩,⟨(R u114 Z2695 114),(R Z5819 u117 117),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3691,(R Z6852 u68 68),Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z4803 u12 12) u76 76),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5325 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6131 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,(R Z7018 u99 99),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3987 u12 12) u76 76) u90 90),Z7076,(R u65 Z21 65)⟩,⟨Z1110,(R (R Z4833 u12 12) u76 76),Z1110,Z1110⟩,⟨(R u57 Z2093 57),(R Z5352 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6240,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4138 u84 84),(R Z7346 u99 99),(R u7 Z305 7)⟩,⟨Z1372,(R Z4954 u78 78),Z1372,Z1372⟩,⟨Z2310,(R (R Z5505 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3328,(R Z6536 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z540 u76 76),Z4440,(R Z7612 u99 99),(R Z540 u76 76)⟩,⟨Z1651,(R (R Z5076 u84 84) u90 90),Z1651,Z1651⟩,⟨(R u114 Z2589 114),(R Z5648 u117 117),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3548,(R Z6782 u68 68),Z3548,Z3548⟩⟩,⟨⟨Z859,(R (R (R Z4746 u12 12) u76 76) u78 78),Z859,Z859⟩,⟨Z1874,(R (R Z5207 u90 90) u127 127),Z1874,Z1874⟩,⟨(R u62 Z2781 62),(R Z5926 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,Z6888,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4020 u12 12) u76 76),Z7116,(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R (R Z4857 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),(R (R Z5393 u90 90) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6304,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4251 u127 127),(R Z7445 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z4978 u78 78) u93 93) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R (R Z5531 u93 93) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,(R Z6648 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z654,(R Z4510 u127 127),(R Z7688 u28 28),Z654⟩,⟨(R u65 Z1694 65),(R (R Z5102 u84 84) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,(R Z5707 u127 127),Z2625,Z2625⟩,⟨Z3595,(R Z6806 u68 68),Z3595,Z3595⟩⟩,⟨⟨(R Z943 u3 3),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1923 u117 117),(R Z5257 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2834 56),(R (R Z6004 u68 68) u99 99),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3823,Z6923,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R Z4056 u78 78),(R Z7145 u99 99),(R (R Z162 u3 3) u12 12)⟩,⟨(R u56 Z1202 56),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2219 107),(R Z5429 u93 93),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6392,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4312 u90 90) u127 127),(R Z7515 u99 99),(R u1 Z405 1)⟩,⟨Z1562,(R Z5007 u78 78),Z1562,Z1562⟩,⟨(R u107 Z2438 107),(R (R Z5562 u93 93) u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3441,(R (R Z6724 u68 68) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4635 u117 117),(R Z7740 u28 28),(R u71 Z751 71)⟩,⟨(R u114 Z1752 114),(R Z5128 u84 84),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2666,(R Z5764 u117 117),Z2666,Z2666⟩,⟨Z3645,(R Z6835 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z989,(R (R (R Z4788 u12 12) u76 76) u90 90),Z989,Z989⟩,⟨(R Z1972 u104 104),(R Z5303 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z6064 u28 28),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,⟨Z3862,(R Z6961 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z262,(R Z4096 u78 78),(R (R Z7250 u28 28) u99 99),Z262⟩,⟨Z1296,(R (R (R Z4920 u78 78) u84 84) u127 127),Z1296,Z1296⟩,⟨Z2259,(R Z5460 u117 117),Z2259,Z2259⟩,⟨(R Z3232 u64 64),Z6460,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z460,(R Z4372 u93 93),(R Z7581 u99 99),Z460⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5041 u78 78) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u104 104),Z5601,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3491,(R Z6746 u68 68),Z3491,Z3491⟩⟩,⟨⟨Z811,(R Z4715 u117 117),(R Z7822 u99 99),Z811⟩,⟨(R u40 Z1824 40),(R (R Z5168 u84 84) u117 117),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2720,(R Z5833 u117 117),Z2720,Z2720⟩,⟨Z3710,(R Z6860 u68 68),Z3710,Z3710⟩⟩,⟨⟨Z1077,(R (R (R Z4812 u12 12) u76 76) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5329 u90 90) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6168,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3885,Z7054,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,Z7060,(R u1 Z5 1)⟩,⟨Z1088,(R (R (R Z4818 u12 12) u76 76) u93 93),Z1088,Z1088⟩,⟨(R u40 Z2035 40),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z2956 121),Z6188,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R Z4116 u78 78),Z7293,Z269⟩,⟨Z1341,(R (R Z4937 u78 78) u90 90),Z1341,Z1341⟩,⟨(R u107 Z2271 107),(R Z5469 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3303 126),Z6492,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4391 u93 93),(R Z7588 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1634,(R (R Z5057 u84 84) u90 90),Z1634,Z1634⟩,⟨(R Z2506 u104 104),Z5612,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3512,(R (R Z6754 u28 28) u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84),Z7851,(R u1 Z828 1)⟩,⟨(R u40 Z1830 40),(R Z5176 u84 84),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2732,(R (R Z5849 u117 117) u127 127),Z2732,Z2732⟩,⟨Z3729,(R (R Z6867 u68 68) u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7088 u99 99),(R u65 Z26 65)⟩,⟨Z1116,(R (R Z4839 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u121 Z2117 121),(R Z5365 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z6255 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4176 u84 84) u117 117),(R Z7370 u99 99),(R u71 Z320 71)⟩,⟨Z1384,(R Z4961 u78 78),Z1384,Z1384⟩,⟨(R Z2320 u46 46),(R Z5513 u93 93),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3341,Z6572,Z3341,Z3341⟩⟩,⟨⟨Z618,(R Z4455 u117 117),Z7628,Z618⟩,⟨Z1658,(R (R Z5083 u84 84) u90 90),Z1658,Z1658⟩,⟨(R u114 Z2602 114),(R Z5662 u127 127),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3568,(R Z6791 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R Z887 u50 50),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1893,(R Z5222 u93 93),Z1893,Z1893⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z5959 u68 68),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3764,Z6893,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4031 u12 12) u76 76),Z7126,(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,(R (R Z5402 u90 90) u127 127),Z2166,Z2166⟩,⟨Z3117,(R Z6324 u99 99),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z342 7),(R Z4266 u90 90),Z7490,(R u7 Z342 7)⟩,⟨(R Z1469 u30 30),(R Z4984 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2409,(R (R Z5538 u93 93) u117 117),Z2409,Z2409⟩,⟨Z3386,Z6708,Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4558,(R Z7696 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1714,(R (R Z5108 u84 84) u93 93),Z1714,Z1714⟩,⟨Z2644,Z5730,Z2644,Z2644⟩,⟨Z3613,(R (R Z6811 u68 68) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z4772 u12 12) u76 76),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1934,(R Z5264 u117 117),Z1934,Z1934⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6028 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3830,Z6932,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,(R Z4071 u78 78),Z7159,Z194⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2234 107),Z5436,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3201 126),(R Z6411 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4332,(R Z7522 u28 28),(R u65 Z424 65)⟩,⟨(R Z1577 u15 15),(R Z5016 u78 78),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2461,(R Z5570 u93 93),Z2461,Z2461⟩,⟨Z3452,(R Z6733 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z778,(R Z4648 u127 127),(R (R Z7751 u28 28) u99 99),Z778⟩,⟨(R u114 Z1758 114),(R Z5140 u84 84),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2675,Z5772,Z2675,Z2675⟩,⟨Z3663,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z1038,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z1038,Z1038⟩,⟨Z1977,(R Z5314 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2933 57),Z6100,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3873,Z6988,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3976 u12 12) u76 76) u78 78),Z7068,(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z4824 u12 12) u76 76) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5341 u90 90),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u121 Z2960 121),Z6200,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z289,(R Z4123 u84 84),Z7299,Z289⟩,⟨Z1359,(R (R Z4942 u78 78) u90 90),Z1359,Z1359⟩,⟨Z2279,(R Z5484 u117 117),Z2279,Z2279⟩,⟨Z3319,Z6512,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4408 u93 93) u117 117),(R Z7593 u28 28),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1640,(R Z5066 u84 84),Z1640,Z1640⟩,⟨(R u57 Z2522 57),Z5625,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3522,(R Z6762 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1836 40),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2741,(R (R Z5871 u117 117) u127 127),Z2741,Z2741⟩,⟨Z3738,(R Z6879 u68 68),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4004 u12 12) u76 76),(R Z7097 u28 28),(R u65 Z31 65)⟩,⟨Z1123,(R (R Z4847 u12 12) u76 76),Z1123,Z1123⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5372 u90 90) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6268 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4188 u84 84) u127 127),(R Z7404 u99 99),(R u71 Z327 71)⟩,⟨Z1391,(R (R Z4968 u78 78) u93 93),Z1391,Z1391⟩,⟨Z2342,(R Z5519 u93 93),Z2342,Z2342⟩,⟨Z3355,Z6600,Z3355,Z3355⟩⟩,⟨⟨(R Z625 u15 15),(R Z4466 u127 127),(R Z7643 u28 28),(R Z625 u15 15)⟩,⟨(R u1 Z1669 1),(R Z5090 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z5686 u127 127),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3574,(R Z6795 u68 68),Z3574,Z3574⟩⟩,⟨⟨Z919,(R (R (R Z4756 u12 12) u76 76) u84 84),Z919,Z919⟩,⟨Z1899,(R (R Z5234 u93 93) u127 127),Z1899,Z1899⟩,⟨(R u56 Z2827 56),(R Z5972 u68 68),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3792,Z6898,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4042 u12 12) u76 76),(R Z7131 u28 28),(R u65 Z68 65)⟩,⟨Z1182,(R (R Z4878 u12 12) u76 76),Z1182,Z1182⟩,⟨Z2177,(R Z5418 u93 93),Z2177,Z2177⟩,⟨(R Z3121 u122 122),Z6352,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4296 u90 90),Z7499,(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),(R (R Z4990 u78 78) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u15 15),(R Z5544 u93 93),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3413,(R Z6716 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R Z4576 u117 117),(R Z7714 u99 99),(R u71 Z739 71)⟩,⟨(R Z1738 u50 50),(R (R (R Z5114 u84 84) u93 93) u127 127),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2657,(R Z5737 u127 127),Z2657,Z2657⟩,⟨Z3618,(R Z6817 u68 68),Z3618,Z3618⟩⟩,⟨⟨Z974,(R (R Z4777 u12 12) u76 76),Z974,Z974⟩,⟨(R Z1949 u46 46),(R Z5276 u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6036,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3839,Z6938,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4079 u78 78),(R Z7178 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z4909 u78 78) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5443,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3208 126),Z6428,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4350,Z7562,(R u65 Z431 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5029 u78 78),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2481,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2481,Z2481⟩,⟨Z3458,(R (R Z6738 u28 28) u68 68),Z3458,Z3458⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z4660 u117 117),(R Z7764 u28 28),(R (R Z783 u12 12) u15 15)⟩,⟨(R Z1788 u3 3),(R Z5149 u84 84),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u56 Z2685 56),(R (R Z5785 u117 117) u127 127),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3675,(R (R Z6847 u28 28) u68 68),Z3675,Z3675⟩⟩,⟨⟨Z1047,(R (R Z4800 u12 12) u76 76),Z1047,Z1047⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5319 u90 90),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2938 57),Z6120,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3877,(R Z6995 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z3983 u12 12) u76 76),Z7073,(R (R u1 Z18 1) u3 3)⟩,⟨Z1106,(R (R Z4828 u12 12) u76 76),Z1106,Z1106⟩,⟨(R u40 Z2052 40),(R Z5347 u90 90),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6224,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z296,(R Z4130 u84 84),(R Z7322 u28 28),Z296⟩,⟨(R Z1364 u28 28),(R (R (R Z4951 u78 78) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2294 u76 76),(R Z5490 u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3323,Z6532,Z3323,Z3323⟩⟩,⟨⟨Z531,(R (R Z4420 u93 93) u127 127),(R Z7598 u99 99),Z531⟩,⟨Z1646,(R (R Z5072 u84 84) u127 127),Z1646,Z1646⟩,⟨(R u121 Z2547 121),Z5633,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R (R Z6772 u68 68) u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4741 u12 12) u76 76) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z5197 u90 90),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨Z2772,Z5890,Z2772,Z2772⟩,⟨Z3752,Z6885,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4012 u12 12) u76 76),Z7107,Z35⟩,⟨Z1127,(R (R Z4852 u12 12) u76 76),Z1127,Z1127⟩,⟨Z2140,(R (R Z5378 u90 90) u117 117),Z2140,Z2140⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6292,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z334,Z4236,(R Z7434 u28 28),Z334⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z4974 u78 78) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R Z5524 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,(R Z6632 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4494,Z7659,(R (R Z650 u78 78) u93 93)⟩,⟨(R u1 Z1677 1),(R Z5097 u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2619,(R Z5698 u117 117),Z2619,Z2619⟩,⟨Z3591,(R Z6802 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R Z940 u3 3),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1920 u117 117),Z5253,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2831 56),(R Z5988 u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3806,Z6919,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z7136 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u56 Z1195 56),(R (R Z4884 u12 12) u76 76),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2187 u122 122),(R Z5424 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6368,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4307 u90 90),Z7510,(R u1 Z392 1)⟩,⟨Z1557,(R Z4997 u78 78),Z1557,Z1557⟩,⟨Z2429,(R (R Z5550 u93 93) u127 127),Z2429,Z2429⟩,⟨Z3427,(R Z6720 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R Z4587 u127 127),(R (R Z7734 u28 28) u99 99),(R u71 Z746 71)⟩,⟨(R u114 Z1746 114),(R (R Z5123 u84 84) u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2663 u99 99),(R (R Z5749 u117 117) u127 127),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3633,(R (R Z6829 u28 28) u68 68),Z3633,Z3633⟩⟩,⟨⟨Z982,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z982,Z982⟩,⟨Z1968,(R Z5294 u117 117),Z1968,Z1968⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6052,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,⟨Z3859,Z6948,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4091 u78 78),(R Z7228 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z4916 u78 78) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z5454,Z2253,Z2253⟩,⟨Z3229,Z6452,Z3229,Z3229⟩⟩,⟨⟨Z450,(R Z4366 u127 127),(R Z7571 u99 99),Z450⟩,⟨Z1606,(R Z5037 u78 78),Z1606,Z1606⟩,⟨Z2490,Z5596,Z2490,Z2490⟩,⟨Z3475,(R Z6742 u68 68),Z3475,Z3475⟩⟩,⟨⟨(R Z808 u78 78),Z4704,Z7792,(R Z808 u78 78)⟩,⟨(R u40 Z1819 40),(R Z5155 u84 84),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2700,(R Z5822 u127 127),Z2700,Z2700⟩,⟨Z3696,(R Z6855 u68 68),Z3696,Z3696⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z4805 u12 12) u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5326 u90 90) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z6136,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3881,Z7032,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7078,(R u65 Z22 65)⟩,⟨Z1112,(R (R (R Z4834 u12 12) u76 76) u117 117),Z1112,Z1112⟩,⟨(R u57 Z2100 57),(R Z5356 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,Z6244,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R Z4140 u84 84),(R (R Z7355 u28 28) u99 99),(R u7 Z316 7)⟩,⟨Z1373,(R Z4955 u78 78),Z1373,Z1373⟩,⟨Z2313,(R Z5508 u127 127),Z2313,Z2313⟩,⟨Z3333,(R (R Z6544 u28 28) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4442,(R Z7614 u99 99),Z599⟩,⟨Z1652,(R (R Z5077 u84 84) u90 90),Z1652,Z1652⟩,⟨(R u114 Z2590 114),(R (R Z5649 u117 117) u127 127),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3550,(R (R Z6783 u28 28) u68 68),Z3550,Z3550⟩⟩,⟨⟨Z864,(R (R (R (R Z4747 u12 12) u76 76) u78 78) u117 117),Z864,Z864⟩,⟨Z1876,Z5210,Z1876,Z1876⟩,⟨(R u62 (R u56 Z2786 56) 62),Z5930,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3757,Z6889,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4022 u12 12) u76 76),(R Z7118 u28 28),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2160,(R Z5395 u90 90),Z2160,Z2160⟩,⟨(R (R Z3094 u28 28) u64 64),Z6308,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4256 u90 90),(R (R Z7446 u28 28) u99 99),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4979 u78 78),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),(R Z5532 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,(R Z6652 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z657,Z4536,(R Z7689 u28 28),Z657⟩,⟨(R u65 Z1695 65),(R (R Z5103 u84 84) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,(R Z5713 u117 117),Z2630,Z2630⟩,⟨Z3596,(R Z6807 u68 68),Z3596,Z3596⟩⟩,⟨⟨Z958,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z958,Z958⟩,⟨Z1924,Z5258,Z1924,Z1924⟩,⟨Z2836,(R Z6008 u68 68),Z2836,Z2836⟩,⟨Z3826,Z6924,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4060 u78 78) u90 90),Z7146,(R (R Z163 u3 3) u12 12)⟩,⟨Z1203,(R (R (R Z4894 u12 12) u76 76) u117 117),Z1203,Z1203⟩,⟨(R u107 Z2221 107),(R (R Z5430 u93 93) u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3195 126),Z6400,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u93 93),Z7516,(R u65 Z415 65)⟩,⟨Z1564,(R (R Z5008 u78 78) u117 117),Z1564,Z1564⟩,⟨(R u107 Z2440 107),(R Z5564 u93 93),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3443,(R Z6727 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z754,(R Z4636 u117 117),(R (R Z7741 u28 28) u99 99),Z754⟩,⟨(R u114 Z1754 114),(R Z5133 u84 84),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u56 Z2671 56),Z5766,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3647,(R Z6837 u68 68),Z3647,Z3647⟩⟩,⟨⟨(R Z992 u28 28),(R (R (R Z4789 u12 12) u76 76) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1973 u104 104),Z5305,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2891 56),Z6068,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3863,(R Z6964 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z264,(R (R Z4107 u78 78) u117 117),(R Z7255 u28 28),Z264⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4922 u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5463 u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R Z3233 u64 64),Z6464,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4379 u93 93),Z7582,(R Z462 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5047 u78 78) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2502 u104 104),(R Z5604 u117 117),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3498,(R Z6747 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z4716 u117 117),(R Z7828 u99 99),(R u1 Z814 1)⟩,⟨(R u40 Z1825 40),(R Z5170 u84 84),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2722,(R (R Z5834 u117 117) u127 127),Z2722,Z2722⟩,⟨Z3713,(R Z6861 u68 68),Z3713,Z3713⟩⟩,⟨⟨Z1079,(R (R (R Z4813 u12 12) u76 76) u93 93),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R (R Z5330 u90 90) u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6172,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3886,Z7055,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R Z7061 u99 99),(R u1 Z6 1)⟩,⟨(R Z1097 u30 30),(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R Z5338 u90 90) u93 93),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u121 Z2957 121),Z6192,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R (R Z4118 u78 78) u127 127),Z7294,Z270⟩,⟨Z1352,(R (R (R Z4938 u78 78) u90 90) u93 93),Z1352,Z1352⟩,⟨(R u107 Z2273 107),Z5471,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3306 126),(R Z6496 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4392 u93 93),(R Z7589 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1637,(R Z5058 u84 84),Z1637,Z1637⟩,⟨Z2507,(R Z5613 u117 117),Z2507,Z2507⟩,⟨Z3517,(R Z6755 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4734 u12 12) u76 76) u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u40 Z1831 40),(R (R Z5177 u84 84) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2735,(R Z5852 u127 127),Z2735,Z2735⟩,⟨Z3733,(R (R Z6868 u68 68) u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3999 u12 12) u76 76),Z7089,(R u65 Z27 65)⟩,⟨Z1118,(R (R Z4842 u12 12) u76 76),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R Z5366 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),(R Z6256 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4184 u84 84),(R Z7377 u99 99),(R u71 Z322 71)⟩,⟨Z1388,(R (R Z4962 u78 78) u117 117),Z1388,Z1388⟩,⟨Z2321,(R Z5514 u93 93),Z2321,Z2321⟩,⟨Z3351,(R Z6576 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z620 u15 15),(R Z4456 u117 117),Z7632,(R Z620 u15 15)⟩,⟨Z1659,(R (R Z5086 u84 84) u90 90),Z1659,Z1659⟩,⟨(R u114 Z2605 114),Z5667,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3569,(R Z6792 u68 68),Z3569,Z3569⟩⟩,⟨⟨(R u114 Z897 114),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1894,(R Z5224 u93 93),Z1894,Z1894⟩,⟨(R u126 Z2818 126),(R Z5960 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3784,(R Z6894 u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4034 u12 12) u76 76) u117 117),Z7127,(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R (R Z4866 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2167,(R (R Z5411 u90 90) u127 127),Z2167,Z2167⟩,⟨(R Z3118 u122 122),Z6328,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4272 u90 90),(R Z7491 u28 28),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1470 u30 30),(R Z4986 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2415,(R Z5540 u93 93),Z2415,Z2415⟩,⟨Z3388,Z6712,Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4562,(R Z7698 u99 99),(R (R Z678 u30 30) u46 46)⟩,⟨Z1723,(R (R Z5110 u84 84) u93 93),Z1723,Z1723⟩,⟨Z2646,(R Z5731 u127 127),Z2646,Z2646⟩,⟨Z3614,(R Z6812 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4773 u12 12) u76 76),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 Z1936 40),Z5266,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6029,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3833,Z6933,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4072 u78 78),Z7168,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z4903 u12 12) u76 76) u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5439 u117 117),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3202 126),(R Z6412 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4340,(R (R Z7524 u28 28) u99 99),(R u65 Z427 65)⟩,⟨(R Z1578 u15 15),(R (R Z5017 u78 78) u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u40 Z2463 40),(R (R Z5571 u93 93) u127 127),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3454,(R Z6734 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z4654,(R (R Z7752 u28 28) u99 99),(R (R Z779 u12 12) u15 15)⟩,⟨Z1760,(R Z5141 u84 84),Z1760,Z1760⟩,⟨Z2676,(R Z5773 u127 127),Z2676,Z2676⟩,⟨Z3668,(R (R Z6842 u28 28) u68 68),Z3668,Z3668⟩⟩,⟨⟨Z1041,(R (R (R Z4797 u12 12) u76 76) u90 90),Z1041,Z1041⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5315 u90 90),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2935 57),Z6104,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3874,Z6990,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7069,(R u1 Z15 1)⟩,⟨Z1103,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z1103,Z1103⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5342 u90 90),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u121 Z2961 121),Z6204,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R Z4124 u84 84),(R Z7300 u99 99),Z292⟩,⟨Z1360,(R (R Z4944 u78 78) u90 90),Z1360,Z1360⟩,⟨Z2280,Z5486,Z2280,Z2280⟩,⟨Z3320,Z6524,Z3320,Z3320⟩⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R Z4415 u93 93),(R Z7594 u28 28),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1641,(R Z5068 u84 84),Z1641,Z1641⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5628 u117 117),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3524,(R Z6764 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4738 u12 12) u76 76) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1837 40),(R (R Z5192 u84 84) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2743,(R Z5874 u68 68),Z2743,Z2743⟩,⟨Z3739,(R Z6880 u68 68),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4006 u12 12) u76 76),(R Z7100 u99 99),(R u65 Z32 65)⟩,⟨Z1124,(R (R (R Z4848 u12 12) u76 76) u127 127),Z1124,Z1124⟩,⟨(R u121 Z2126 121),(R Z5374 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6272,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4191 u90 90),(R Z7413 u28 28),(R u71 Z329 71)⟩,⟨Z1392,(R (R Z4969 u78 78) u93 93),Z1392,Z1392⟩,⟨Z2344,(R (R Z5520 u93 93) u127 127),Z2344,Z2344⟩,⟨Z3357,(R Z6604 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4467 u127 127),(R Z7646 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1672 1),(R Z5091 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z5689 u117 117),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3575,(R (R Z6796 u28 28) u68 68),Z3575,Z3575⟩⟩,⟨⟨Z922,(R (R (R Z4757 u12 12) u76 76) u84 84),Z922,Z922⟩,⟨Z1902,Z5247,Z1902,Z1902⟩,⟨(R u56 Z2828 56),(R Z5976 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3801,Z6899,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4044 u12 12) u76 76),(R Z7133 u28 28),(R u65 Z69 65)⟩,⟨Z1187,(R (R (R Z4879 u12 12) u76 76) u117 117),Z1187,Z1187⟩,⟨(R Z2183 u122 122),(R Z5419 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3124,Z6356,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4299 u90 90) u117 117),Z7500,(R u71 Z368 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z4991 u78 78),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R (R Z2426 u15 15) u43 43),(R Z5546 u93 93),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3422,(R Z6717 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),Z4582,(R Z7716 u99 99),(R u71 Z740 71)⟩,⟨(R u114 Z1741 114),(R Z5117 u84 84),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2660 u99 99),(R Z5743 u117 117),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3619,(R Z6818 u68 68),Z3619,Z3619⟩⟩,⟨⟨Z976,(R (R Z4782 u12 12) u76 76),Z976,Z976⟩,⟨Z1955,Z5287,Z1955,Z1955⟩,⟨(R u56 Z2879 56),Z6040,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3840,(R Z6939 u99 99),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4080 u78 78),(R Z7195 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z4910 u78 78) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5447,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3209 126),Z6440,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z436,Z4352,Z7566,Z436⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5032 u78 78) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2484,(R (R Z5586 u93 93) u127 127),Z2484,Z2484⟩,⟨Z3469,(R Z6739 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4666,(R Z7765 u28 28),(R (R Z805 u76 76) u78 78)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5150 u84 84),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2686,(R Z5788 u127 127),Z2686,Z2686⟩,⟨Z3677,(R (R Z6849 u68 68) u99 99),Z3677,Z3677⟩⟩,⟨⟨Z1049,(R (R Z4801 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z5320 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6127,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,(R Z6999 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3984 u12 12) u76 76),Z7074,(R u65 Z19 65)⟩,⟨Z1107,(R (R Z4830 u12 12) u76 76),Z1107,Z1107⟩,⟨Z2083,(R Z5350 u90 90),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6232,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4132 u84 84),(R Z7325 u99 99),(R Z297 u78 78)⟩,⟨(R Z1365 u28 28),(R (R Z4952 u78 78) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z5493 u127 127),Z2295,Z2295⟩,⟨Z3326,(R Z6533 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z535 107),Z4422,Z7601,(R u107 Z535 107)⟩,⟨Z1649,(R (R Z5073 u84 84) u90 90),Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z5636,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z6779 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4743 u12 12) u76 76) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u104 104),(R Z5201 u90 90),(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z5898,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3753,Z6886,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4018 u12 12) u76 76),(R Z7108 u28 28),(R u1 Z36 1)⟩,⟨Z1128,(R (R Z4854 u12 12) u76 76),Z1128,Z1128⟩,⟨Z2151,(R Z5380 u90 90),Z2151,Z2151⟩,⟨Z3071,Z6296,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),Z4247,(R Z7437 u99 99),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4975 u78 78) u93 93) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z5525 u93 93),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R Z6640 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z651 u93 93),Z4496,(R Z7672 u99 99),(R Z651 u93 93)⟩,⟨(R u1 Z1678 1),(R (R Z5098 u84 84) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2620,(R Z5701 u127 127),Z2620,Z2620⟩,⟨Z3593,(R Z6804 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R Z941 u3 3),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1921 u117 117),(R Z5254 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2832 56),(R (R Z5992 u28 28) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3808,Z6920,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4052 u78 78) u84 84),Z7141,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2188 u122 122),(R Z5426 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6376 u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4308 u90 90),(R Z7512 u28 28),(R u1 Z398 1)⟩,⟨Z1558,(R Z5002 u78 78),Z1558,Z1558⟩,⟨(R u107 Z2432 107),(R Z5559 u93 93),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3428,(R (R Z6721 u28 28) u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),Z4624,(R Z7737 u28 28),(R u71 Z748 71)⟩,⟨Z1749,(R (R Z5126 u84 84) u127 127),Z1749,Z1749⟩,⟨(R Z2664 u99 99),(R Z5752 u127 127),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3642,(R Z6830 u68 68),Z3642,Z3642⟩⟩,⟨⟨Z983,(R (R (R Z4786 u12 12) u76 76) u90 90),Z983,Z983⟩,⟨Z1969,Z5296,Z1969,Z1969⟩,⟨(R u56 Z2885 56),Z6056,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3860,Z6955,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z247,(R Z4092 u78 78),(R Z7238 u28 28),Z247⟩,⟨(R u121 Z1277 121),(R (R (R Z4917 u78 78) u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z5456,Z2254,Z2254⟩,⟨Z3230,(R Z6455 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z458,(R Z4367 u127 127),Z7577,Z458⟩,⟨Z1614,(R (R Z5038 u78 78) u117 117),Z1614,Z1614⟩,⟨Z2493,(R Z5597 u127 127),Z2493,Z2493⟩,⟨Z3488,(R Z6744 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R Z809 u76 76),(R Z4707 u127 127),(R Z7799 u99 99),(R Z809 u76 76)⟩,⟨Z1822,(R (R Z5156 u84 84) u127 127),Z1822,Z1822⟩,⟨(R u114 Z2706 114),(R Z5828 u117 117),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3707,(R (R Z6856 u68 68) u99 99),Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z4806 u12 12) u76 76),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),(R Z6144 u99 99),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3882,Z7037,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3990 u12 12) u76 76),Z7080,(R u65 Z23 65)⟩,⟨Z1113,(R (R Z4836 u12 12) u76 76),Z1113,Z1113⟩,⟨(R u57 Z2102 57),(R Z5358 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),Z6245,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),(R Z4162 u84 84),(R Z7358 u28 28),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨Z1375,(R Z4956 u78 78),Z1375,Z1375⟩,⟨(R Z2316 u46 46),(R Z5509 u93 93),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3335,(R Z6548 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z605,Z4444,(R Z7616 u99 99),Z605⟩,⟨Z1654,(R (R Z5078 u84 84) u90 90),Z1654,Z1654⟩,⟨(R u114 Z2596 114),(R Z5652 u127 127),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3563,(R (R Z6786 u68 68) u99 99),Z3563,Z3563⟩⟩,⟨⟨Z866,(R (R (R Z4749 u12 12) u76 76) u78 78),Z866,Z866⟩,⟨Z1879,Z5211,Z1879,Z1879⟩,⟨(R u62 (R u56 Z2787 56) 62),Z5942,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3759,Z6890,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4023 u12 12) u76 76),Z7119,(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R (R Z4860 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u46 46),(R (R Z5396 u90 90) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6312 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4259 u90 90) u93 93),(R Z7449 u28 28),(R u7 Z339 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4980 u78 78),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2391 126),(R Z5534 u93 93),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,Z6664,Z3382,Z3382⟩⟩,⟨⟨Z663,(R Z4539 u117 117),(R (R Z7690 u28 28) u99 99),Z663⟩,⟨(R u65 Z1704 65),(R (R Z5104 u84 84) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z5715,Z2632,Z2632⟩,⟨Z3609,(R (R Z6808 u28 28) u68 68),Z3609,Z3609⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u40 Z1925 40),Z5260,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2839,(R Z6016 u68 68),Z2839,Z2839⟩,⟨Z3827,(R Z6925 u99 99),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4063 u78 78),Z7148,(R Z164 u3 3)⟩,⟨Z1222,(R (R Z4896 u12 12) u76 76),Z1222,Z1222⟩,⟨(R u107 Z2222 107),Z5431,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3197 126),Z6404,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4318,Z7518,(R u65 Z418 65)⟩,⟨Z1566,(R Z5010 u78 78),Z1566,Z1566⟩,⟨(R Z2451 u127 127),(R (R Z5565 u93 93) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3445,(R Z6729 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z758,Z4643,(R Z7742 u28 28),Z758⟩,⟨(R u114 Z1755 114),(R (R Z5134 u84 84) u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u56 Z2672 56),(R Z5767 u127 127),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3649,(R Z6838 u68 68),Z3649,Z3649⟩⟩,⟨⟨(R Z996 u28 28),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1974 u104 104),(R Z5308 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 (R u40 Z2894 40) 56),(R Z6076 u99 99),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,⟨Z3864,(R Z6972 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4108 u78 78) u117 117),(R Z7265 u99 99),Z265⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4926 u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2267 u12 12) u43 43),Z5465,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R Z3234 u64 64),(R Z6468 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4382 u93 93),Z7584,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5050 u78 78) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2503,Z5606,Z2503,Z2503⟩,⟨Z3501,(R Z6750 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4720 u117 117) u127 127),(R Z7830 u99 99),(R u1 Z817 1)⟩,⟨Z1827,(R (R Z5171 u84 84) u127 127),Z1827,Z1827⟩,⟨Z2723,(R Z5837 u127 127),Z2723,Z2723⟩,⟨Z3715,(R (R Z6863 u68 68) u99 99),Z3715,Z3715⟩⟩,⟨⟨Z1080,(R (R (R Z4814 u12 12) u76 76) u93 93),Z1080,Z1080⟩,⟨(R u71 Z2023 71),(R (R Z5332 u90 90) u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),Z6176,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7057,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3974 u12 12) u76 76) u78 78),Z7062,(R u1 Z7 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z4821 u12 12) u76 76) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 Z2041 40),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2958 121),(R Z6195 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z271,(R (R Z4119 u78 78) u127 127),(R Z7297 u28 28),Z271⟩,⟨Z1355,(R (R Z4940 u78 78) u90 90),Z1355,Z1355⟩,⟨(R u107 Z2274 107),(R Z5472 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3317,Z6500,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4404 u93 93),(R (R Z7590 u28 28) u99 99),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1638,(R Z5062 u84 84),Z1638,Z1638⟩,⟨(R u57 Z2518 57),Z5615,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,(R Z6756 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R (R Z5183 u84 84) u117 117),Z1833,Z1833⟩,⟨Z2738,(R Z5864 u117 117),Z2738,Z2738⟩,⟨Z3735,(R Z6870 u68 68),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4000 u12 12) u76 76),Z7093,(R u65 Z28 65)⟩,⟨Z1119,(R (R Z4844 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5369 u90 90) u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),Z6260,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4186 u84 84) u127 127),Z7393,(R u71 Z324 71)⟩,⟨Z1389,(R Z4964 u78 78),Z1389,Z1389⟩,⟨Z2323,(R Z5516 u93 93),Z2323,Z2323⟩,⟨Z3352,Z6580,Z3352,Z3352⟩⟩,⟨⟨(R Z621 u15 15),Z4462,Z7639,(R Z621 u15 15)⟩,⟨(R u1 Z1663 1),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z5671 u127 127),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3570,(R Z6793 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R u114 Z909 114),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1895,(R Z5227 u93 93),Z1895,Z1895⟩,⟨Z2825,(R Z5964 u68 68),Z2825,Z2825⟩,⟨Z3787,Z6895,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7128 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R (R (R Z5414 u90 90) u117 117) u127 127),Z2171,Z2171⟩,⟨(R Z3119 u122 122),Z6340,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4275 u90 90),(R Z7494 u99 99),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1471 u30 30),(R (R Z4987 u78 78) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2422 u43 43),(R (R Z5541 u93 93) u127 127),(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3390,(R Z6713 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z733 71),Z4564,Z7702,(R u71 Z733 71)⟩,⟨Z1734,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1734,Z1734⟩,⟨Z2648,(R Z5734 u117 117),Z2648,Z2648⟩,⟨Z3615,(R Z6814 u68 68),Z3615,Z3615⟩⟩,⟨⟨Z971,(R (R Z4774 u12 12) u76 76),Z971,Z971⟩,⟨(R u40 Z1937 40),(R Z5267 u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6031,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3835,(R Z6936 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4074 u78 78),Z7169,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R Z4906 u78 78) u84 84),Z1235,Z1235⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5441,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3203 126),Z6416,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R Z7529 u28 28),(R u65 Z428 65)⟩,⟨(R Z1579 u15 15),(R Z5019 u78 78),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u40 Z2472 40),(R (R Z5577 u93 93) u117 117),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3455,(R Z6735 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z4656,(R (R Z7753 u28 28) u99 99),(R (R Z780 u12 12) u15 15)⟩,⟨Z1771,(R (R Z5144 u84 84) u117 117),Z1771,Z1771⟩,⟨(R u56 Z2683 56),(R Z5779 u117 117),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3670,(R (R Z6844 u28 28) u68 68),Z3670,Z3670⟩⟩,⟨⟨Z1044,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z1044,Z1044⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5316 u90 90),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2936 57),Z6108,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3875,(R Z6993 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7071,(R u1 Z16 1)⟩,⟨Z1104,(R (R Z4826 u12 12) u76 76),Z1104,Z1104⟩,⟨(R u40 Z2048 40),(R Z5344 u90 90),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u121 Z2962 121),(R Z6208 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4127 u84 84) u90 90),Z7301,(R Z294 u78 78)⟩,⟨Z1361,(R (R Z4947 u78 78) u90 90),Z1361,Z1361⟩,⟨Z2282,(R Z5487 u127 127),Z2282,Z2282⟩,⟨Z3321,Z6525,Z3321,Z3321⟩⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R Z4416 u93 93),(R Z7595 u28 28),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1643,(R (R Z5069 u84 84) u117 117),Z1643,Z1643⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5630,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3527,(R (R Z6769 u28 28) u68 68),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4739 u12 12) u76 76) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z5193 u90 90),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨Z2744,Z5878,Z2744,Z2744⟩,⟨Z3741,(R Z6883 u68 68),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4010 u12 12) u76 76),Z7103,(R u65 Z33 65)⟩,⟨Z1125,(R (R Z4849 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R Z5375 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6284,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4199 u93 93),(R Z7416 u99 99),(R u71 Z331 71)⟩,⟨Z1393,(R (R Z4971 u78 78) u93 93),Z1393,Z1393⟩,⟨Z2345,(R Z5521 u93 93),Z2345,Z2345⟩,⟨Z3359,Z6620,Z3359,Z3359⟩⟩,⟨⟨(R Z647 u78 78),(R Z4468 u127 127),(R Z7650 u28 28),(R Z647 u78 78)⟩,⟨(R u1 Z1674 1),(R Z5092 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u114 Z2612 114) u122 122),Z5691,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3579,(R Z6797 u68 68),Z3579,Z3579⟩⟩,⟨⟨Z926,(R (R (R Z4758 u12 12) u76 76) u84 84),Z926,Z926⟩,⟨(R Z1918 u117 117),Z5250,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u56 Z2829 56),(R Z5980 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3803,Z6900,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7134 u28 28),(R u65 Z70 65)⟩,⟨(R u56 Z1191 56),(R (R Z4881 u12 12) u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2185 u122 122),(R Z5421 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6360,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4300 u90 90) u117 117),Z7501,Z387⟩,⟨Z1553,(R Z4992 u78 78),Z1553,Z1553⟩,⟨(R (R Z2427 u15 15) u43 43),(R (R Z5547 u93 93) u117 117),(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3424,(R Z6718 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),Z4583,Z7719,(R u71 Z742 71)⟩,⟨Z1743,(R Z5120 u84 84),Z1743,Z1743⟩,⟨Z2661,(R Z5746 u127 127),Z2661,Z2661⟩,⟨Z3620,(R Z6820 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z977,(R (R (R Z4783 u12 12) u76 76) u127 127),Z977,Z977⟩,⟨Z1956,(R Z5288 u117 117),Z1956,Z1956⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6044,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,⟨Z3854,Z6940,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4082 u78 78),(R Z7217 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1253 57),(R (R Z4911 u78 78) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5450 u117 117),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6445,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z440,(R Z4356 u117 117),Z7567,Z440⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5034 u78 78),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2486,Z5588,Z2486,Z2486⟩,⟨Z3471,(R Z6740 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4671 u127 127),(R Z7768 u28 28),(R (R Z806 u76 76) u78 78)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5152 u84 84),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u114 Z2694 114),Z5818,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3689,(R Z6850 u68 68),Z3689,Z3689⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z4802 u12 12) u76 76),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5322 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6128,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,Z7005,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7075 u99 99),(R u65 Z20 65)⟩,⟨Z1108,(R (R Z4831 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R (R Z5351 u90 90) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6236,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4136 u84 84) u93 93),(R Z7333 u28 28),(R Z298 u78 78)⟩,⟨Z1370,(R Z4953 u78 78),Z1370,Z1370⟩,⟨Z2308,(R Z5502 u127 127),Z2308,Z2308⟩,⟨Z3327,(R Z6535 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u107 Z538 107),Z4439,Z7608,(R u107 Z538 107)⟩,⟨Z1650,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1650,Z1650⟩,⟨(R u114 Z2587 114),(R Z5643 u117 117),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3547,(R Z6780 u68 68),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4744 u12 12) u76 76) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R (R Z5204 u90 90) u117 117),Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z5918,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3754,Z6887,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4019 u12 12) u76 76),Z7112,(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),(R (R Z5381 u90 90) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3092 u64 64),Z6300,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R Z7444 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4977 u78 78) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2382 126),(R Z5527 u93 93),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3376,(R Z6644 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z653,(R Z4500 u117 117),Z7683,Z653⟩,⟨(R u65 Z1692 65),(R (R Z5101 u84 84) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R (R Z5704 u117 117) u127 127),Z2623,Z2623⟩,⟨Z3594,(R Z6805 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R Z942 u3 3),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1922 u117 117),Z5256,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2833 56),(R Z5996 u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3809,(R Z6922 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z160,(R Z4055 u78 78),Z7143,Z160⟩,⟨(R u56 Z1200 56),(R (R Z4887 u12 12) u76 76),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2216 107),(R (R Z5427 u93 93) u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6380,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4311 u90 90) u127 127),Z7513,(R u1 Z404 1)⟩,⟨Z1560,(R Z5005 u78 78),Z1560,Z1560⟩,⟨(R u107 Z2434 107),(R Z5561 u93 93),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3430,(R Z6722 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z4632,(R Z7739 u28 28),(R u71 Z749 71)⟩,⟨(R u114 Z1750 114),(R Z5127 u84 84),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2665 u99 99),Z5763,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3644,(R (R Z6832 u68 68) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z986,(R (R (R Z4787 u12 12) u76 76) u90 90),Z986,Z986⟩,⟨(R Z1971 u104 104),(R Z5297 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6060,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨Z3861,Z6957,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z261,(R Z4095 u78 78),(R Z7241 u99 99),Z261⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z4919 u78 78) u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,Z5457,Z2256,Z2256⟩,⟨Z3231,(R Z6456 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z459,(R Z4371 u93 93),(R Z7578 u28 28),Z459⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5040 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2499,Z5598,Z2499,Z2499⟩,⟨Z3489,(R Z6745 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4708 u127 127),(R Z7801 u99 99),(R (R Z810 u76 76) u78 78)⟩,⟨(R u40 Z1823 40),(R Z5165 u84 84),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5831 u127 127),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3708,(R Z6859 u68 68),Z3708,Z3708⟩⟩,⟨⟨Z1076,(R (R (R Z4809 u12 12) u76 76) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5328 u90 90) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6148,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3883,(R Z7043 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3992 u12 12) u76 76),Z7082,(R u65 Z24 65)⟩,⟨Z1114,(R (R (R Z4837 u12 12) u76 76) u127 127),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5362 u90 90) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),Z6248,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4171 u84 84),(R Z7360 u28 28),(R u71 Z318 71)⟩,⟨Z1379,(R Z4958 u78 78),Z1379,Z1379⟩,⟨(R Z2318 u46 46),(R Z5510 u93 93),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3337,(R Z6560 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z606,Z4450,(R Z7617 u99 99),Z606⟩,⟨Z1655,(R (R Z5080 u84 84) u90 90),Z1655,Z1655⟩,⟨(R u114 Z2598 114),(R Z5659 u117 117),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3564,(R Z6787 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z875,(R (R (R (R Z4750 u12 12) u76 76) u78 78) u127 127),Z875,Z875⟩,⟨Z1885,Z5212,Z1885,Z1885⟩,⟨(R u62 Z2792 62),(R Z5956 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3762,(R Z6891 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4024 u12 12) u76 76),Z7122,(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R (R Z4861 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),(R Z5398 u90 90),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3115,Z6316,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z340 7),(R Z4262 u90 90),(R Z7461 u99 99),(R u7 Z340 7)⟩,⟨Z1461,(R Z4981 u78 78),Z1461,Z1461⟩,⟨Z2401,(R Z5535 u93 93),Z2401,Z2401⟩,⟨Z3384,Z6672,Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4540 u117 117),(R Z7693 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,(R (R Z5105 u84 84) u93 93),Z1712,Z1712⟩,⟨Z2635,(R Z5716 u127 127),Z2635,Z2635⟩,⟨Z3610,(R Z6809 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z4770 u12 12) u76 76) u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u40 Z1928 40),Z5261,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2842,(R Z6020 u68 68),Z2842,Z2842⟩,⟨Z3828,Z6926,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z4064 u78 78),(R Z7154 u99 99),(R (R Z165 u3 3) u12 12)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u107 Z2225 107),Z5433,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3198 126),Z6408,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4319,Z7520,(R u65 Z421 65)⟩,⟨Z1568,(R (R Z5011 u78 78) u127 127),Z1568,Z1568⟩,⟨Z2454,(R Z5567 u93 93),Z2454,Z2454⟩,⟨Z3446,(R Z6731 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z772,Z4644,(R Z7746 u28 28),Z772⟩,⟨Z1756,(R (R Z5137 u84 84) u127 127),Z1756,Z1756⟩,⟨(R u56 Z2673 56),Z5769,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3651,(R (R Z6839 u28 28) u68 68),Z3651,Z3651⟩⟩,⟨⟨Z1023,(R (R (R Z4792 u12 12) u76 76) u90 90),Z1023,Z1023⟩,⟨Z1975,(R (R Z5309 u117 117) u127 127),Z1975,Z1975⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6080,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨Z3866,Z6978,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z267,(R Z4114 u78 78),(R Z7276 u99 99),Z267⟩,⟨(R Z1312 u28 28),(R Z4929 u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2269 107),Z5466,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3235 u64 64),Z6472,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4383 u93 93),Z7586,(R (R Z488 u76 76) u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5053 u78 78) u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),Z5609,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3503,(R Z6751 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z821 1),(R Z4731 u127 127),Z7838,(R u1 Z821 1)⟩,⟨Z1828,(R Z5173 u84 84),Z1828,Z1828⟩,⟨Z2726,(R Z5843 u117 117),Z2726,Z2726⟩,⟨Z3725,(R (R Z6865 u68 68) u99 99),Z3725,Z3725⟩⟩,⟨⟨Z1082,(R (R (R Z4815 u12 12) u76 76) u93 93),Z1082,Z1082⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5333 u90 90) u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2954 121),Z6180,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3903 u84 84),(R Z7058 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34651 ok34651)
