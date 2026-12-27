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
private def s28188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 8707709974640019669132) (lf 9150539918246993887276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308434414017740820) (lf 1130494776941264932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056381) (lf 101166210400294) (lf 2056381) (lf 2056381))) (node (node (lf 13758472325) (lf 112158642372619) (lf 13758472325) (lf 13758472325)) (node (lf 136902151184567) (lf 981884782781349942) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 675616911396012040) (lf 15101305037) (lf 15101305037)) (lf 3326241)) (node (node (lf 1270046982567772170) (lf 123157516910646) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 5033730115) (lf 109959619362888) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 91264163037192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835)) (node (node (lf 11611185315) (lf 1116992771199516712) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 138003205521416) (lf 120410282221763) (lf 120410282221763)) (node (lf 892977) (lf 8560262109091584475156) (lf 892977) (lf 892977)) (lf 1105960))) (node (node (node (lf 1335431) (lf 136347495333899) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 7114014772) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577716441) (lf 1130511269750145062) (lf 16577716441) (lf 16577716441)) (node (lf 17249018049) (lf 7453277332776530870314) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695903) (lf 126453166194790) (lf 1695903) (lf 1695903)) (node (lf 1548461) (lf 1117002666804314170) (lf 1548461) (lf 1548461)) (node (lf 1008928926708908190) (lf 738671705165299720) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178801)) (node (node (lf 846764701211852940) (lf 136352327729216) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11953832472922519257092) (lf 1008922871877861460) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121032745) (lf 12348604424) (lf 8121032745) (lf 8121032745)) (lf 3457383)) (node (node (lf 126456052375686) (lf 954875276826345512) (lf 126456052375686) (lf 126456052375686)) (node (lf 130305886871749) (lf 1130534357749841932) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 1044936278955327514) (lf 2023651) (lf 2023651)) (lf 13691347020))) (node (node (node (lf 2483200005) (lf 100064014286859) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 119853881704500) (lf 3959873587) (lf 3959873587)) (node (lf 1549291054346960968) (lf 138001058758704) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3178761) (lf 972874282441424944) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 14227767336) (lf 1204243) (lf 1204243)) (node (lf 12886466742) (lf 123152416636986) (lf 12886466742) (lf 12886466742)) (node (lf 1153045214564909216) (lf 765694402843820040) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522875)) (node (node (lf 8191210140627843104918) (lf 126458065109076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106405347394) (lf 1117015861346893920) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 109412288167125515646877738) (lf 127550328717320) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619)) (node (node (lf 58827831877675) (lf 136347495776296) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 138001058545686) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 7969741127546529169444) (lf 8523800679) (lf 8523800679)) (lf 16643981323))) (node (node (node (lf 221195) (lf 1116998269764829248) (lf 221195) (lf 221195)) (node (lf 105015777091763) (lf 100064014319670) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 1130514569895690302) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 1044946176573243466) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 11543593004) (lf 1220629) (lf 1220629)) (node (lf 106115691323553) (lf 9150593972437638709312) (lf 106115691323553) (lf 106115691323553)) (node (lf 15637979301) (lf 909815090625380360) (lf 15637979301) (lf 15637979301)) (lf 3293511)) (node (node (lf 3422904355) (lf 918828887084204072) (lf 3422904355) (lf 3422904355)) (node (lf 7047028745) (lf 81372115009544) (lf 7047028745) (lf 7047028745)) (node (lf 7449960495) (lf 7969786150348663422988) (lf 7449960495) (lf 7449960495)) (lf 3539325)) (node (node (lf 26941055082509) (lf 8043645201829859950636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 137999044624410) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 972878685588357156) (lf 141303956054201) (lf 141303956054201)) (lf 123154362794024)))) (node (node (node (node (lf 548875) (lf 9328607284) (lf 548875) (lf 548875)) (node (lf 4228259887) (lf 9150566939844758159404) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785989) (lf 1130507971080994852) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941725) (lf 1044936279760633894) (lf 1941725) (lf 1941725))) (node (node (lf 385041) (lf 1035947770391609434) (lf 385041) (lf 385041)) (node (lf 16644513974) (lf 100064014712886) (lf 16644513974) (lf 16644513974)) (node (lf 1810637) (lf 747674506507681800) (lf 1810637) (lf 1810637)) (lf 3162407)) (node (node (lf 14698143899) (lf 13690830906) (lf 14698143899) (lf 14698143899)) (node (lf 5570650179) (lf 8265123241897275113548) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526567) (lf 1071947978161569800) (lf 131407143526567) (lf 131407143526567)) (lf 3539291)) (node (node (lf 30239321546787) (lf 123151745237032) (lf 30239321546787) (lf 30239321546787)) (node (lf 981897982156300426) (lf 1130485979237498892) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958547) (lf 747680006213517334) (lf 958547) (lf 958547)) (lf 11543863340))) (node (node (node (lf 1597579) (lf 9329164340) (lf 1597579) (lf 1597579)) (node (lf 3288670225) (lf 1008911876090232884) (lf 3288670225) (lf 3288670225)) (node (lf 16577716375) (lf 1130531060959739942) (lf 16577716375) (lf 16577716375)) (node (lf 3195139) (lf 1044936280029069354) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 136347495776267) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956091) (lf 1035940071326974010) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288929) (lf 855765297221763080) (lf 6510288929) (lf 6510288929)) (lf 3391797)) (node (node (lf 990895282450497676) (lf 123158724870216) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14295802051) (lf 116556689129556) (lf 14295802051) (lf 14295802051)) (node (lf 15638257865) (lf 130854232637448) (lf 15638257865) (lf 15638257865)) (lf 3457387)) (node (node (lf 57727112241189) (lf 1035944469373550632) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464516) (lf 1130494775867523092) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056403) (lf 828753601639006240) (lf 2056403) (lf 2056403)) (lf 14630838362))) (node (node (node (lf 11074183301) (lf 126452897726522) (lf 11074183301) (lf 11074183301)) (node (lf 1387172460461703204) (lf 1117015860944044084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272265) (lf 1130525564072607792) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 104465953243198) (lf 3293449) (lf 3293449))) (node (node (lf 3422740499) (lf 868392) (lf 3422740499) (lf 3422740499)) (node (lf 1581121) (lf 8456585274) (lf 1581121) (lf 1581121)) (node (lf 13060772241828601151522) (lf 882787994900283400) (lf 13060772241828601151522) (lf 13060772241828601151522)) (lf 3350935)) (node (node (lf 1297089473536073744) (lf 14630600794) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 4899528773) (lf 16845283336) (lf 4899528773) (lf 4899528773)) (node (lf 7315742797) (lf 1071975465952673800) (lf 7315742797) (lf 7315742797)) (lf 3449251)) (node (node (lf 90068884532267570048622602) (lf 900814488306352172) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1130514567211335702) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 7010528450110397169700) (lf 2040055) (lf 2040055)) (lf 94560953106443))) (node (node (node (lf 1269899) (lf 918844284475113544) (lf 1269899) (lf 1269899)) (node (lf 135802505339063) (lf 8265006136212335362102) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388194831515674) (lf 1130525565414785092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 1044939574134489150) (lf 3211543) (lf 3211543))) (node (node (lf 116558232961156) (lf 13422362676) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557171361) (lf 8265060189303468556360) (lf 106115557171361) (lf 106115557171361)) (node (lf 127558517031076) (lf 747687700647411720) (lf 127558517031076) (lf 127558517031076)) (lf 3293515)) (node (node (lf 12013838499) (lf 94565113888808) (lf 12013838499) (lf 12013838499)) (node (lf 15570903236) (lf 137998775795720) (lf 15570903236) (lf 15570903236)) (node (lf 69826438324327) (lf 909828289194442764) (lf 69826438324327) (lf 69826438324327)) (lf 3441023)) (node (node (lf 97318390292645) (lf 7822320301741961707564) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 1130534358689366042) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315055288) (lf 8560262117887677497380) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 136348502523944)))) (node (node (node (node (lf 9518817198302440800260) (lf 116553870114827) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 7449468971) (lf 1035922479409578028) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 1130525563267301412) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975227999) (lf 882796791127900198) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1187979) (lf 119856096591962) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 981890277923356730) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312652513886286) (lf 855760899175186440) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3457321)) (node (node (lf 10805797005) (lf 1032250) (lf 10805797005) (lf 10805797005)) (node (lf 15235326147) (lf 981896877409255500) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963174) (lf 101166881308680) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3277151)) (node (node (lf 10847144907794660253730) (lf 8456192040) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5167996997) (lf 1130494775330652172) (lf 5167996997) (lf 5167996997)) (node (lf 974931) (lf 1044936278686892054) (lf 974931) (lf 974931)) (lf 12214951990))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105564995944592) (lf 109959619084340) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254427451542) (lf 101166479269930) (lf 135254427451542) (lf 135254427451542)) (node (lf 3318163) (lf 8560262121186212380714) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 136348771008632) (lf 3288473609) (lf 3288473609)) (node (lf 69823216705591) (lf 1035944469373550650) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 972858889278226440) (lf 123710025179297) (lf 123710025179297)) (lf 3359031)) (node (node (lf 12819112095) (lf 13422805064) (lf 12819112095) (lf 12819112095)) (node (lf 13490495621) (lf 9150593986731289870426) (lf 13490495621) (lf 13490495621)) (node (lf 61030211084331) (lf 1071961172301299720) (lf 61030211084331) (lf 61030211084331)) (lf 3408241)) (node (node (lf 26940786647049) (lf 1008926169741606952) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 1130514567077117972) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 882793492593016864) (lf 1728691) (lf 1728691)) (lf 15033171979))) (node (node (node (lf 1368199) (lf 136348770959418) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 8456585268) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 138001461477438) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 107764488126532) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 11543199788) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047604256) (lf 9150485886046581620800) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 1044917583901540360) (lf 15504007363) (lf 15504007363)) (lf 3522881)) (node (node (lf 12953329809) (lf 15033253984) (lf 12953329809) (lf 12953329809)) (node (lf 4899528713) (lf 138001460928574) (lf 4899528713) (lf 4899528713)) (node (lf 7315497005) (lf 6493992581253686394892) (lf 7315497005) (lf 7315497005)) (lf 3187075)) (node (node (lf 94569476931722) (lf 7379517379178834346028) (lf 94569476931722) (lf 94569476931722)) (node (lf 647241) (lf 1130493676758532122) (lf 647241) (lf 647241)) (node (lf 2023607) (lf 7010555471708161441828) (lf 2023607) (lf 2023607)) (lf 100064618266664))) (node (node (node (lf 9887652990688889487364) (lf 109960223506504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015642742935) (lf 7527172402059630149686) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 138003608223814) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 1071967769371164742) (lf 3326231) (lf 3326231))) (node (node (lf 18656706583) (lf 15435874356) (lf 18656706583) (lf 18656706583)) (node (lf 141300197695649) (lf 954873079279550536) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 855774093314916360) (lf 61029942616135) (lf 61029942616135)) (lf 3244369)) (node (node (lf 15235080355) (lf 119852807651368) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 137999849668616) (lf 58829174317131) (lf 58829174317131)) (node (lf 1958118) (lf 738671707447132180) (lf 1958118) (lf 1958118)) (lf 9060024331)) (node (node (lf 97318390243469) (lf 9150485875051465343020) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1130500274231050272) (lf 1728707) (lf 1728707)) (node (lf 1007723) (lf 765703200816054310) (lf 1007723) (lf 1007723)) (lf 8456044555)))) (node (node (node (node (lf 1335429) (lf 126453166161972) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 1008906378532012084) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 101166210785318) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093884496544902529118) (lf 1071947978161831974) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302667) (lf 1117015861950873696) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957843482) (lf 918844280247222330) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321435) (lf 1044912086343319560) (lf 15101321435) (lf 15101321435)) (lf 3309867)) (node (node (lf 10805747853) (lf 119859653066816) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 1035940071595622476) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 1044931877552914440) (lf 8121032807) (lf 8121032807)) (lf 3514795)) (node (node (lf 127005875298467) (lf 105561572507688) (lf 127005875298467) (lf 127005875298467)) (node (lf 7315497029) (lf 1130507969470382092) (lf 7315497029) (lf 7315497029)) (node (lf 811091) (lf 8560262110191096102934) (lf 811091) (lf 811091)) (lf 12885426187))) (node (node (node (lf 4630585349) (lf 1035927979182309430) (lf 4630585349) (lf 4630585349)) (node (lf 12886352016) (lf 1008922871206674484) (lf 12886352016) (lf 12886352016)) (node (lf 53332287332425) (lf 138000118366250) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 1071957878195994672) (lf 3449251) (lf 3449251))) (node (node (lf 401425) (lf 475176) (lf 401425) (lf 401425)) (node (lf 11732696719620923899950) (lf 119853881704506) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1153045214564942040) (lf 693636807732150280) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359035)) (node (node (lf 14966579355) (lf 13691076684) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 1117012562409242714) (lf 14295801989) (lf 14295801989)) (node (lf 58830516477995) (lf 1044942872669356040) (lf 58830516477995) (lf 58830516477995)) (lf 3391859)) (node (node (lf 10920940892388331929636) (lf 1035951066443415592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 909391) (lf 1130494776001740822) (lf 909391) (lf 909391)) (node (lf 958517) (lf 6494001601647080685604) (lf 958517) (lf 958517)) (lf 1106026))) (node (node (node (lf 1188989886728839172) (lf 918839882200645643) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 65425170161703) (lf 954863182198292534) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 127555697860712) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 118759604551750) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (node (lf 106115691421857) (lf 9150539929242110165056) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906660549) (lf 747685501624123400) (lf 15906660549) (lf 15906660549)) (lf 3162439)) (node (node (lf 1335331) (lf 15436071014) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 76973665779720) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 747674508655378444) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 26941055131661) (lf 918828887084318764) (lf 26941055131661) (lf 26941055131661)) (node (lf 794697) (lf 101165405528090) (lf 794697) (lf 794697)) (node (lf 1693419988264583256) (lf 8560081973902582349860) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105557411561483))) (node (node (node (lf 11611021453) (lf 1035940073810214988) (lf 11611021453) (lf 11611021453)) (node (lf 9076653869361651925142) (lf 918834387998048310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 1130531064315183192) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 8560262138778398425162) (lf 3293467) (lf 3293467))) (node (node (lf 12282224791) (lf 12214288438) (lf 12282224791) (lf 12282224791)) (node (lf 9445602264933595480224) (lf 9150593976835685220424) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 56631493189671) (lf 1071946878649925640) (lf 56631493189671) (lf 56631493189671)) (lf 3424597)) (node (node (lf 1351717) (lf 100059450884136) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 138001460477960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 1044936278552674324) (lf 16040902862) (lf 16040902862)) (lf 112159246352395)) (node (node (lf 6936768500368374268044) (lf 9150503889449974857772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 137999447277600) (lf 1744981) (lf 1744981)) (node (lf 208915397509228) (lf 7969786164642314584102) (lf 208915397509228) (lf 208915397509228)) (lf 94567328596012))))) (node (node (node (node (node (lf 155653) (lf 94566456066059) (lf 155653) (lf 155653)) (node (lf 8707709976289488437388) (lf 954857687458938924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308436063486509076) (lf 1130496975964553252) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105581) (lf 909828290939273254) (lf 2105581) (lf 2105581))) (node (node (lf 112711552835717) (lf 1035944471588290644) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886417590) (lf 8486511180285328752694) (lf 12886417590) (lf 12886417590)) (node (lf 1843421) (lf 693631310173929480) (lf 1843421) (lf 1843421)) (lf 3178789)) (node (node (lf 1270064574753816586) (lf 12214681654) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 5033746499) (lf 1117002667207360584) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 909818389160312840) (lf 131407277777123) (lf 131407277777123)) (lf 3440987)) (node (node (lf 11611185285) (lf 105557411708968) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300482) (lf 138003608223752) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 860209) (lf 720658408449245206) (lf 860209) (lf 860209)) (lf 1138728))) (node (node (node (lf 1597575) (lf 136348770959412) (lf 1597575) (lf 1597575)) (node (lf 3288703017) (lf 900825483422728244) (lf 3288703017) (lf 3288703017)) (node (lf 14967054487) (lf 137999849930790) (lf 14967054487) (lf 14967054487)) (node (lf 17248821441) (lf 7969786166841337839658) (lf 17248821441) (lf 17248821441))) (node (node (lf 927828394321723526) (lf 1117019160754192486) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1564735) (lf 109959619084346) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 747678904554258440) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 990879889287708812) (lf 12885934144) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 117111478853827) (lf 1008922873220038740) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047028777) (lf 111063023042568) (lf 7047028777) (lf 7047028777)) (lf 3359083)) (node (node (lf 1035927981061849222) (lf 1008918473160097832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1130485979774369812) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 882790194058133530) (lf 2023635) (lf 2023635)) (lf 14228185172))) (node (node (node (lf 10000375941) (lf 105557411708939) (lf 10000375941) (lf 10000375941)) (node (lf 12282388643) (lf 1117012562409111604) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 1130507971886301232) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 1044931877553094704) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 14630469672) (lf 1543675923) (lf 1543675923)) (node (lf 12886466718) (lf 123153758814266) (lf 12886466718) (lf 12886466718)) (node (lf 1153045214430691488) (lf 792716001010696200) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3244351)) (node (node (lf 1318945) (lf 14227947604) (lf 1318945) (lf 1318945)) (node (lf 1468229558850879559) (lf 1117019159479009382) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 109412288176132714901618730) (lf 130849266253832) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375481)) (node (node (lf 58827831894059) (lf 8456585256) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 1130507970141470742) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 8560036937906308562980) (lf 8523800631) (lf 8523800631)) (lf 16644137080))) (node (node (node (lf 352267) (lf 1116998270033264704) (lf 352267) (lf 352267)) (node (lf 101717107957911) (lf 7379562420672666271798) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696389844703002698) (lf 1130525565012131902) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326223) (lf 1044953873154637912) (lf 3326223) (lf 3326223))) (node (node (lf 1243039678052057092) (lf 136350985551916) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 141300197744817) (lf 105561572851776) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906414757) (lf 972865486348091400) (lf 15906414757) (lf 15906414757)) (lf 3342663)) (node (node (lf 6644129827) (lf 981879282806915112) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745161) (lf 137998641561608) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523735143) (lf 8560081960708442816524) (lf 8523735143) (lf 8523735143)) (lf 3359103)) (node (node (lf 11068532859376786292772) (lf 864785693569187884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 1130514567479771162) (lf 6107603027) (lf 6107603027)) (node (lf 136904835801273) (lf 1044936279626416164) (lf 136904835801273) (lf 136904835801273)) (lf 126450682626059)))) (node (node (node (node (lf 286739) (lf 105562176487476) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 1008900881645305900) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1130511269615927332) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941693) (lf 1071957877524906022) (lf 1941693) (lf 1941693))) (node (node (lf 385035) (lf 119856096428122) (lf 385035) (lf 385035)) (node (lf 136352328261814) (lf 1116992771602710582) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 765688905285599240) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 14698111123) (lf 15033172026) (lf 14698111123) (lf 14698111123)) (node (lf 6644392003) (lf 8486484170782192386124) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365787996386) (lf 855777391849848840) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3162463)) (node (node (lf 30239724216359) (lf 126450682773544) (lf 30239724216359) (lf 30239724216359)) (node (lf 981896882577490058) (lf 1130488178260787212) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958515) (lf 828759098526138390) (lf 958515) (lf 958515)) (lf 1105972))) (node (node (node (lf 1335443) (lf 100064886734902) (lf 1335443) (lf 1335443)) (node (lf 4362477585) (lf 105560230330420) (lf 4362477585) (lf 4362477585)) (node (lf 135254830153938) (lf 1071947978631921702) (lf 135254830153938) (lf 135254830153938)) (node (lf 3219847) (lf 1071957877793341482) (lf 3219847) (lf 3219847))) (node (node (lf 3288473613) (lf 136348770959466) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956087) (lf 112157300195386) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315872) (lf 882786895388639240) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424565)) (node (node (lf 990895282853150860) (lf 126457259802696) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 117111747322053) (lf 1117009264277127252) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915977) (lf 104458302767112) (lf 136904835915977) (lf 136904835915977)) (lf 3539307)) (node (node (lf 26940786663433) (lf 116555346772008) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464460) (lf 1130496974890811412) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056371) (lf 747685503771656224) (lf 2056371) (lf 2056371)) (lf 14630469643))) (node (node (node (lf 13221666949) (lf 9060565050) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460461703188) (lf 123153758814260) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 1044931878425788464) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 972881985465417790) (lf 3326217) (lf 3326217))) (node (node (lf 5570224147) (lf 16643981352) (lf 5570224147) (lf 5570224147)) (node (lf 35738356162593) (lf 136347898544186) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892579) (lf 82468069883912) (lf 1892579) (lf 1892579)) (lf 3375425)) (node (node (lf 1297089473536073744) (lf 136354072559706) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 40136939708425) (lf 137998776573974) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 1071984262045827080) (lf 7315742765) (lf 7315742765)) (lf 3473785)) (node (node (lf 90068884532267569981440010) (lf 981879282806980652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 1130525562327777302) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 7969759141945038684196) (lf 16712130743) (lf 16712130743)) (lf 94567328481320))) (node (node (node (lf 1400971) (lf 1035937874518523976) (lf 1400971) (lf 1400971)) (node (lf 101717107859607) (lf 864791191127326774) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1130534361507938372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 8560262132181328658494) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 13690830900) (lf 1237015) (lf 1237015)) (node (lf 106115557105825) (lf 918844282260521032) (lf 106115557105825) (lf 106115557105825)) (node (lf 129757540286628) (lf 765702099425329160) (lf 129757540286628) (lf 129757540286628)) (lf 3375437)) (node (node (lf 15235063971) (lf 1116987273641295912) (lf 15235063971) (lf 15235063971)) (node (lf 127557845983428) (lf 137999044263944) (lf 127557845983428) (lf 127557845983428)) (node (lf 69826438324303) (lf 1044936278015803404) (lf 69826438324303) (lf 69826438324303)) (lf 3506559)) (node (node (lf 97318390292621) (lf 8043681230626878980140) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130493677161185312) (lf 14295916739) (lf 14295916739)) (node (lf 1121531562716496056) (lf 8781623046772594769956) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 136347495235595)))) (node (node (node (node (lf 1106053) (lf 119856096297012) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 1116987273641803820) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573217476) (lf 1130534359360454692) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69826975227967) (lf 909818389160575014) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1187975) (lf 1035951068658057312) (lf 1187975) (lf 1187975)) (node (lf 32439015923739) (lf 105560230330426) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357932669026382) (lf 76970511663112) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3195179)) (node (node (lf 12684894363) (lf 109964048269376) (lf 12684894363) (lf 12684894363)) (node (lf 14161633475) (lf 1008918473831350348) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 855780690384781320) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3318163)) (node (node (lf 10847144912192706764834) (lf 981890277923356712) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7315497035) (lf 1130496974353940492) (lf 7315497035) (lf 7315497035)) (node (lf 974899) (lf 882787995034877974) (lf 974899) (lf 974899)) (lf 1105978))) (node (node (node (lf 872488965) (lf 1008906381149601846) (lf 872488965) (lf 872488965)) (node (lf 12886352044) (lf 954875276826345524) (lf 12886352044) (lf 12886352044)) (node (lf 135254830153878) (lf 138001058709546) (lf 135254830153878) (lf 135254830153878)) (node (lf 3326211) (lf 855785096081817648) (lf 3326211) (lf 3326211))) (node (node (lf 139273) (lf 11543085096) (lf 139273) (lf 139273)) (node (lf 69823216705583) (lf 116555346772026) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490593) (lf 999880487445102600) (lf 141302345490593) (lf 141302345490593)) (lf 3408183)) (node (node (lf 14966595743) (lf 116561923440716) (lf 14966595743) (lf 14966595743)) (node (lf 14295867589) (lf 1008926171754922074) (lf 14295867589) (lf 14295867589)) (node (lf 59930564976683) (lf 107756837699592) (lf 59930564976683) (lf 59930564976683)) (lf 3457393)) (node (node (lf 57727649128485) (lf 119853881704488) (lf 57727649128485) (lf 57727649128485)) (node (lf 647243) (lf 1130488178931875862) (lf 647243) (lf 647243)) (node (lf 1126035161941164210) (lf 972865486348402720) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 15033524320))) (node (node (node (lf 1188972292932182020) (lf 8456192011) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 34638307680295) (lf 864791188308705334) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762026697) (lf 16845832262) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260685) (lf 909834889216999492) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (node (lf 175926222913568) (lf 900825487046672448) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 855768595756695560) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 15100813457) (lf 136354475212896) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 16845283398) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941709) (lf 7969732107153134878732) (lf 1941709) (lf 1941709)) (lf 3219847)) (node (node (lf 11476942986) (lf 819749697295401004) (lf 11476942986) (lf 11476942986)) (node (lf 6510190665) (lf 1130494776270176282) (lf 6510190665) (lf 6510190665)) (node (lf 2039929) (lf 792723699068698660) (lf 2039929) (lf 2039929)) (lf 100064886702120))) (node (node (node (lf 9887797105876965343236) (lf 1008918473160097803) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802505322647) (lf 900819988146356278) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029609626) (lf 138004682096710) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 999917870841004102) (lf 3195163) (lf 3195163))) (node (node (lf 152835740327954) (lf 868404) (lf 152835740327954) (lf 152835740327954)) (node (lf 141300197630113) (lf 954873080621727816) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 90164651393032) (lf 61029942616103) (lf 61029942616103)) (lf 3342673)) (node (node (lf 12013887651) (lf 123151745187880) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 138000118136840) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 828753600833699860) (lf 16040902862) (lf 16040902862)) (lf 94567060045835)) (node (node (lf 130304007577741) (lf 900814491930394668) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 138001058627616) (lf 1728659) (lf 1728659)) (node (lf 1007707) (lf 8781415882289246978086) (lf 1007707) (lf 1007707)) (lf 9329164328)))) (node (node (node (node (lf 1597573) (lf 7113965579) (lf 1597573) (lf 1597573)) (node (lf 26941189365801) (lf 100062672109620) (lf 26941189365801) (lf 26941189365801)) (node (lf 990910679573102740) (lf 101166210834470) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 14093884496544902529086) (lf 8781559997477323096102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695883) (lf 123153758814219) (lf 1695883) (lf 1695883)) (node (lf 11585104749883086422042) (lf 954873077803057210) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195727) (lf 675621309442588680) (lf 123710025195727) (lf 123710025195727)) (lf 3375405)) (node (node (lf 12684894357) (lf 123158187999296) (lf 12684894357) (lf 12684894357)) (node (lf 42336097181763) (lf 1117004865827848268) (lf 42336097181763) (lf 42336097181763)) (node (lf 7047274537) (lf 1071953475719790600) (lf 7047274537) (lf 7047274537)) (lf 3228003)) (node (node (lf 100066766635142) (lf 954873077803057192) (lf 100066766635142) (lf 100066766635142)) (node (lf 5167947789) (lf 137998105100300) (lf 5167947789) (lf 5167947789)) (node (lf 679987) (lf 6272631660065350516762) (lf 679987) (lf 679987)) (lf 13422878792))) (node (node (node (lf 1409392645) (lf 100064887128118) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 116555346772020) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1130514568553513002) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 855780690921766960) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 12885426216) (lf 10805715085) (lf 10805715085)) (node (lf 11732696719070832541742) (lf 1117012562409111610) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1013431976714764448) (lf 720658405899026440) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391803)) (node (node (lf 12819095703) (lf 136353133035596) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 119855224012890) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 109412288176133265261609034) (lf 111055641034760) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473779)) (node (node (lf 10920940892388331913224) (lf 123152416636968) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5302214727) (lf 1130496975025029142) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 828753601907441700) (lf 8523817079) (lf 8523817079)) (lf 868363))) (node (node (node (lf 1188989886728896521) (lf 1008911878707740736) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 65424633159703) (lf 981884780365168694) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 138004682702958) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 122058139484230) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 119858310889516) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389105) (lf 981890278997311552) (lf 106115691389105) (lf 106115691389105)) (node (lf 15235326117) (lf 792721498568917000) (lf 15235326117) (lf 15235326117)) (lf 3211591)) (node (node (lf 2617548835) (lf 16643981418) (lf 2617548835) (lf 2617548835)) (node (lf 4899512329) (lf 76974068432904) (lf 4899512329) (lf 4899512329)) (node (lf 7449960551) (lf 7453250294686092181516) (lf 7449960551) (lf 7449960551)) (lf 3441021)) (node (node (lf 59926672416811) (lf 981879282807029804) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510157841) (lf 138001058578458) (lf 6510157841) (lf 6510157841)) (node (lf 1693419988130267224) (lf 8781442902787499622436) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 105562444922920))) (node (node (node (lf 13758505101) (lf 112157300195339) (lf 13758505101) (lf 13758505101)) (node (lf 9076626847213796245654) (lf 8486457137089800208438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1130534362850115672) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 8781695132953935151192) (lf 3178785) (lf 3178785))) (node (node (lf 819742003734659206) (lf 109963377180726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9445602263833815416992) (lf 1008916276150272072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 65428391780423) (lf 765703198936973320) (lf 65428391780423) (lf 65428391780423)) (lf 3490133)) (node (node (lf 29139809902627) (lf 900819985864507432) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291179273090748661770) (lf 7852310536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 909421) (lf 882786895523250196) (lf 909421) (lf 909421)) (lf 123154362793995)) (node (node (lf 8707709976289488486564) (lf 918828890439909420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 1130514567882424352) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105595) (lf 8560081975002093977638) (lf 2105595) (lf 2105595)) (lf 864785690750451723))))) (node (node (node (node (node (lf 286725) (lf 100064886702132) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 8265123224305089069100) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 1130500274499485732) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105565) (lf 972878685722574886) (lf 2105565) (lf 2105565))) (node (node (lf 13758734477) (lf 1117009265149542484) (lf 13758734477) (lf 13758734477)) (node (lf 136352328261814) (lf 1008906380545622070) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 720652908340805640) (lf 14832804045) (lf 14832804045)) (lf 3195173)) (node (node (lf 1270064576834265098) (lf 12214845494) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 5570617411) (lf 954875278302806092) (lf 5570617411) (lf 5570617411)) (node (lf 135805726957799) (lf 972868784883023880) (lf 135805726957799) (lf 135805726957799)) (lf 3473755)) (node (node (lf 94569074278532) (lf 112155286781992) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 138004279394312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657385143260479536) (lf 6272631657866327261206) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 11543830572))) (node (node (node (lf 1204363) (lf 9060728884) (lf 1204363) (lf 1204363)) (node (lf 4362477613) (lf 918839882200645684) (lf 4362477613) (lf 4362477613)) (node (lf 16577667223) (lf 1130514568285077542) (lf 16577667223) (lf 16577667223)) (node (lf 141303889002688) (lf 8560081977201117233194) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1187857) (lf 126452293746699) (lf 1187857) (lf 1187857)) (node (lf 35738356244535) (lf 981896874993221690) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338137) (lf 792714901499052040) (lf 6510338137) (lf 6510338137)) (lf 3260721)) (node (node (lf 990895282853200020) (lf 112163608428616) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 13490495683) (lf 1035944469642133588) (lf 13490495683) (lf 13490495683)) (node (lf 66527500509225) (lf 118759604551688) (lf 66527500509225) (lf 66527500509225)) (lf 3391851)) (node (node (lf 26940786663461) (lf 112157300195368) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 1130488178797658132) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 8560262112390119358490) (lf 2023603) (lf 2023603)) (lf 14227767307))) (node (node (node (lf 11074117765) (lf 112155286781963) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 1035951066443415604) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 138000521019440) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 8781695110963702595632) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 15033172008) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550622) (lf 126450951569466) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859683) (lf 101165136265224) (lf 1859683) (lf 1859683)) (lf 3277119)) (node (node (lf 158333969637392) (lf 136353669906516) (lf 158333969637392) (lf 158333969637392)) (node (lf 1468229558850871362) (lf 1117019159881777254) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1941613) (lf 972888576092618760) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 90067113590792198824411146) (lf 136347898544168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1130511268676403222) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 8781397866791225835556) (lf 7986798647) (lf 7986798647)) (lf 1106046))) (node (node (node (lf 614411) (lf 105562176995392) (lf 614411) (lf 614411)) (node (lf 105015777091751) (lf 7527136373262611120182) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844703002650) (lf 1130534361105285182) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195157) (lf 1071984267011932264) (lf 3195157) (lf 3195157))) (node (node (lf 14295408787) (lf 11543756844) (lf 14295408787) (lf 14295408787)) (node (lf 141300197744801) (lf 1116998269160849472) (lf 141300197744801) (lf 141300197744801)) (node (lf 129757943185604) (lf 1044923081459761160) (lf 129757943185604) (lf 129757943185604)) (lf 3195211)) (node (node (lf 11208532131) (lf 1008900880973791272) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906181) (lf 82471224000520) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523735119) (lf 882806691430170636) (lf 8523735119) (lf 8523735119)) (lf 3383707)) (node (node (lf 11068532859376786292748) (lf 864785694911365164) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5704933395) (lf 1130525562596212762) (lf 5704933395) (lf 5704933395)) (node (lf 1153058410315186392) (lf 855774093852000292) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 126453166161960)))) (node (node (node (node (lf 548883) (lf 105557411659787) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 9150593961442522431532) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 137999715713060) (lf 121510599237829) (lf 121510599237829)) (node (lf 1810621) (lf 855775193363628070) (lf 1810621) (lf 1810621))) (node (node (lf 647215) (lf 1117012562409111563) (lf 647215) (lf 647215)) (node (lf 16644571321) (lf 900825483422728250) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701915) (lf 792710503452475400) (lf 69825498701915) (lf 69825498701915)) (lf 3260711)) (node (node (lf 981871590588432522) (lf 868410) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 981896876067078220) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 93463186325512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211615)) (node (node (lf 56628540153895) (lf 7114014760) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 1130491476795719692) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 792716002487304214) (lf 1007735) (lf 1007735)) (lf 1138740))) (node (node (node (lf 1597587) (lf 864791193073483830) (lf 1597587) (lf 1597587)) (node (lf 91880723694654925561987088) (lf 105561572507700) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060287918230) (lf 1130534359494672422) (lf 122060287918230) (lf 122060287918230)) (node (lf 3227907) (lf 8781505956480817807402) (lf 3227907) (lf 3227907))) (node (node (lf 139277) (lf 9329164394) (lf 139277) (lf 139277)) (node (lf 69823350956079) (lf 112158642372666) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025212121) (lf 81368558239752) (lf 123710025212121) (lf 123710025212121)) (lf 3473717)) (node (node (lf 10805829787) (lf 13422641224) (lf 10805829787) (lf 10805829787)) (node (lf 13758963909) (lf 8486511200076538052698) (lf 13758963909) (lf 13758963909)) (node (lf 16712016073) (lf 909831583300042760) (lf 16712016073) (lf 16712016073)) (lf 3285391)) (node (node (lf 57727649128487) (lf 1117009263874179112) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 1130500273425743892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 792721500045443104) (lf 1859795) (lf 1859795)) (lf 14630871130))) (node (node (node (lf 13221798021) (lf 7114014731) (lf 13221798021) (lf 13221798021)) (node (lf 11363716796102272647188) (lf 126452293746740) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885001) (lf 1130531061630828592) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 1044939579503476798) (lf 3178765) (lf 3178765))) (node (node (lf 3422773267) (lf 1032232) (lf 3422773267) (lf 3422773267)) (node (lf 175926223028272) (lf 7822320312737077985344) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 909809593067159560) (lf 1859779) (lf 1859779)) (lf 3408193)) (node (node (lf 12953329823) (lf 14630764634) (lf 12953329823) (lf 12953329823)) (node (lf 5973286983) (lf 137999045009434) (lf 5973286983) (lf 5973286983)) (node (lf 893005) (lf 6051225687487578062860) (lf 893005) (lf 893005)) (lf 3506553)) (node (node (lf 94569476931722) (lf 1008900880973856812) (lf 94569476931722) (lf 94569476931722)) (node (lf 130856783569098) (lf 1130534358420930582) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023655) (lf 8560054952304818077732) (lf 2023655) (lf 2023655)) (lf 3489988619))) (node (node (node (lf 1663115) (lf 1035937874786959432) (lf 1663115) (lf 1663115)) (node (lf 105015642841239) (lf 9150449851752004452406) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 138002265882694) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 972885277557702724) (lf 3277079) (lf 3277079))) (node (node (lf 152835740327954) (lf 14227767348) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115288670369) (lf 9150503904843137646664) (lf 106115288670369) (lf 106115288670369)) (node (lf 129757942939812) (lf 792723697592205320) (lf 129757942939812) (lf 129757942939812)) (lf 3391821)) (node (node (lf 11476983971) (lf 94566456066088) (lf 11476983971) (lf 11476983971)) (node (lf 15571026121) (lf 137999446966280) (lf 15571026121) (lf 15571026121)) (node (lf 69826438291535) (lf 972854491232124940) (lf 69826438291535) (lf 69826438291535)) (lf 3539327)) (node (node (lf 95119232770189) (lf 8265042159511796252716) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1130494776672829472) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 8781695104366632828964) (lf 2056315) (lf 2056315)) (lf 136348770959400)))) (node (node (node (node (lf 1138821) (lf 123154631229492) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 94566456573996) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217428) (lf 1130496976098770982) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69826975096895) (lf 972868784883286054) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1302673) (lf 1035951068926492768) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957909034) (lf 1116998268757737530) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1576329145255452750) (lf 909804095508938760) (lf 1576329145255452750) (lf 1576329145255452750)) (lf 3244331)) (node (node (lf 10403094669) (lf 112163071557696) (lf 10403094669) (lf 10403094669)) (node (lf 15235375299) (lf 9150593979034708475980) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 96761721257992) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342687)) (node (node (lf 10847144912193109426215) (lf 105560230330408) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5167996941) (lf 1130500272888872972) (lf 5167996941) (lf 5167996941)) (node (lf 1007699) (lf 972859988790263830) (lf 1007699) (lf 1007699)) (lf 475147))) (node (node (node (lf 1409359877) (lf 1008906381418037302) (lf 1409359877) (lf 1409359877)) (node (lf 11879678096) (lf 112158642372660) (lf 11879678096) (lf 11879678096)) (node (lf 135254830104726) (lf 1130507971483648042) (lf 135254830104726) (lf 135254830104726)) (node (lf 3350935) (lf 101166881488944) (lf 3350935) (lf 3350935))) (node (node (lf 3288604689) (lf 426024) (lf 3288604689) (lf 3288604689)) (node (lf 11732417495893935570990) (lf 1008926169741606970) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 123709890961569) (lf 1044916484389896200) (lf 123709890961569) (lf 123709890961569)) (lf 3424567)) (node (node (lf 10671579287) (lf 123158993305676) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 1035947768177016922) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801067) (lf 972885277557686280) (lf 61030076801067) (lf 61030076801067)) (lf 3482023)) (node (node (lf 57727112224777) (lf 1117012562409111592) (lf 57727112224777) (lf 57727112224777)) (node (lf 647239) (lf 1130491477466808342) (lf 647239) (lf 647239)) (node (lf 991349) (lf 1044923081460072480) (lf 991349) (lf 991349)) (lf 15436144742))) (node (node (node (lf 1188989885118226436) (lf 9329164346) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 30239992635415) (lf 900819985864540214) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 138002266783818) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 972885284000301124) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 109962706092076) (lf 12013707411) (lf 12013707411)) (node (lf 106115691421881) (lf 918839884214009920) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638225093) (lf 84667093172232) (lf 15638225093) (lf 15638225093)) (lf 3178821)) (node (node (lf 15101075617) (lf 15033417824) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 138002266234954) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941677) (lf 8560027917512914272268) (lf 1941677) (lf 1941677)) (lf 3375485)) (node (node (lf 1417261) (lf 819749698637578284) (lf 1417261) (lf 1417261)) (node (lf 630857) (lf 1130496975293464602) (lf 630857) (lf 630857)) (node (lf 13872496543863466164312) (lf 7453277329477995986980) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 9328607272))) (node (node (node (lf 81000834017446539126980612) (lf 1008918476045942860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 900819989488533558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1130525565817438282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 1044953867785797702) (lf 3244315) (lf 3244315))) (node (node (lf 100615985488019) (lf 16643981364) (lf 100615985488019) (lf 100615985488019)) (node (lf 9445602264933595545776) (lf 8265123239698251857992) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273252903) (lf 972867685371379720) (lf 57731273252903) (lf 57731273252903)) (lf 3375445)) (node (node (lf 15235113123) (lf 126450682724392) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 138000520839176) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958094) (lf 747678906701889556) (lf 1958094) (lf 1958094)) (lf 100064618266635)) (node (node (lf 103915460010125) (lf 7822338316140471222316) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1130507970812559392) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 828759099599880230) (lf 1007675) (lf 1007675)) (lf 94561490010123)))) (node (node (node (node (lf 1138823) (lf 9329000500) (lf 1138823) (lf 1138823)) (node (lf 3288719401) (lf 100064014286900) (lf 3288719401) (lf 3288719401)) (node (lf 14967054547) (lf 138001058676774) (lf 14967054547) (lf 14967054547)) (node (lf 14093884496544902398014) (lf 8560262118987189125158) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302663) (lf 123154631475296) (lf 1302663) (lf 1302663)) (node (lf 12953559213) (lf 981894675969933370) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 693635708220506120) (lf 15101321375) (lf 15101321375)) (lf 3457325)) (node (node (lf 12684894349) (lf 126456722931776) (lf 12684894349) (lf 12684894349)) (node (lf 46734412161093) (lf 112158642618444) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500754985) (lf 104465953177608) (lf 66527500754985) (lf 66527500754985)) (lf 3359079)) (node (node (lf 126455045701766) (lf 1035937872303685672) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124496039062568972) (lf 1130514566540247052) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 111830139851395718072385586) (lf 6493992588950267789338) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13422911560))) (node (node (node (lf 2483134469) (lf 1116992772475125814) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 1117009263874179124) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1130525563669954602) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 8191210149419573297200) (lf 3547567) (lf 3547567))) (node (node (lf 11879456909) (lf 13422362664) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372703) (lf 119855223881786) (lf 106115691372703) (lf 106115691372703)) (node (lf 9445746397716005191840) (lf 738672804676943880) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440955)) (node (node (lf 14966579351) (lf 13691240524) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 1035951066711900256) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609002) (lf 118753161953288) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506547)) (node (node (lf 1400875) (lf 1117015860944044072) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130500273559961622) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7010510435711887654948) (lf 8121147495) (lf 8121147495)) (lf 1138794))) (node (node (node (lf 1138699) (lf 1035933476472012864) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 100062672142390) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 1130511271360757822) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 127555697705030) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389089) (lf 9150566950839874437184) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906709701) (lf 101165807435784) (lf 15906709701) (lf 15906709701)) (lf 3227975)) (node (node (lf 2885984291) (lf 1032298) (lf 2885984291) (lf 2885984291)) (node (lf 7047159881) (lf 137998104625160) (lf 7047159881) (lf 7047159881)) (node (lf 8523735147) (lf 7969759128750899150860) (lf 8523735147) (lf 8523735147)) (lf 3473789)) (node (node (lf 24741897609229) (lf 94565114003500) (lf 24741897609229) (lf 24741897609229)) (node (lf 598033) (lf 1130507970409906202) (lf 598033) (lf 598033)) (node (lf 141303956300009) (lf 855785095276511268) (lf 141303956300009) (lf 141303956300009)) (lf 109960491499560))) (node (node (node (lf 112711552868493) (lf 112159515033676) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651826838) (lf 954863183674900534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810651) (lf 1130534363252768862) (lf 1810651) (lf 1810651)) (lf 3244321)) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1035937872572366920) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 792724797103849480) (lf 61029808136231) (lf 61029808136231)) (lf 3277145)) (node (node (lf 29140078370853) (lf 1035927976698888232) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 16844898312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449976881) (lf 972858889278636052) (lf 7449976881) (lf 7449976881)) (lf 136348502523915)) (node (node (lf 8707655931444491223180) (lf 8265096202707324796972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623812) (lf 1130525562998865952) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056429) (lf 855785095410728998) (lf 2056429) (lf 2056429)) (lf 1008900883591462956))))) (node (node (node (node (node (lf 548869) (lf 3892740107) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 981879283881033772) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 138001058660388) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105533) (lf 999900283486847014) (lf 2105533) (lf 2105533))) (node (node (lf 7527046280383705464964) (lf 1008926172627337306) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136352328261814) (lf 1035927978309894198) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810645) (lf 738667307118723080) (lf 1810645) (lf 1810645)) (lf 3227941)) (node (node (lf 10404369013426299748362) (lf 13422362682) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 6644359235) (lf 954875279644983372) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777063) (lf 1044926379994693640) (lf 131407277777063) (lf 131407277777063)) (lf 3490139)) (node (node (lf 1368103) (lf 119852807700520) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 138004682096648) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958563) (lf 828753600967917590) (lf 958563) (lf 958563)) (lf 11543085067))) (node (node (node (lf 1335435) (lf 8456142859) (lf 1335435) (lf 1335435)) (node (lf 4362477609) (lf 981890277923356724) (lf 4362477609) (lf 4362477609)) (node (lf 14967005335) (lf 1130525563401519142) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 909828291207708714) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 126453166358630) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244527) (lf 1008918473160097850) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338081) (lf 101165002031112) (lf 6510338081) (lf 6510338081)) (lf 3375413)) (node (node (lf 990895282853200012) (lf 116561655005256) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13758931139) (lf 1035944470984310868) (lf 13758931139) (lf 13758931139)) (node (lf 16712016103) (lf 127555697704968) (lf 16712016103) (lf 16712016103)) (lf 3441003)) (node (node (lf 22542605918217) (lf 1117004865827602472) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1130491477332590612) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 738678304516898848) (lf 2056419) (lf 2056419)) (lf 14228217940))) (node (node (node (lf 13221601413) (lf 119856096297018) (lf 13221601413) (lf 13221601413)) (node (lf 100067571941522) (lf 123152416636980) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711885013) (lf 1130514568956166192) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 882809992917844030) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 15435874344) (lf 1812127763) (lf 1812127763)) (node (lf 12819284126) (lf 126452293746746) (lf 12819284126) (lf 12819284126)) (node (lf 7181492323) (lf 855766396733407240) (lf 7181492323) (lf 7181492323)) (lf 3309887)) (node (node (lf 158336117121040) (lf 14228111444) (lf 158336117121040) (lf 158336117121040)) (node (lf 1646665) (lf 136347898544234) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 1044953867785797640) (lf 893035) (lf 893035)) (lf 3424633)) (node (node (lf 90068884478223274941366282) (lf 864785690750517292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 137998776188950) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 6494019616045590200356) (lf 16712130791) (lf 16712130791)) (lf 1032203))) (node (node (node (lf 1155211) (lf 105561572507659) (lf 1155211) (lf 1155211)) (node (lf 105015777091735) (lf 8043645207327418089526) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844702937114) (lf 138001863196740) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162391) (lf 882809985267433534) (lf 3162391) (lf 3162391))) (node (node (lf 14295408773) (lf 12885426228) (lf 14295408773) (lf 14295408773)) (node (lf 106115557171377) (lf 8043699260418551283784) (lf 106115557171377) (lf 106115557171377)) (node (lf 129757943185572) (lf 1071944679626637320) (lf 129757943185572) (lf 129757943185572)) (lf 3260747)) (node (node (lf 11476967587) (lf 1035922479140667432) (lf 11476967587) (lf 11476967587)) (node (lf 14497161412) (lf 82471626653704) (lf 14497161412) (lf 14497161412)) (node (lf 8523735087) (lf 101164465569804) (lf 8523735087) (lf 8523735087)) (lf 3408255)) (node (node (lf 11068532857727317475340) (lf 7527172396562072010796) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1745107) (lf 1130531060154433562) (lf 1745107) (lf 1745107)) (node (lf 1153058410315186360) (lf 972867685371658276) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 9329000488)))) (node (node (node (node (lf 548899) (lf 112159514787892) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 1008900882987483180) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1130514568150859812) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058959399813308) (lf 7969849215037097885734) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 1216014783430656010) (lf 1117012563684425818) (lf 1216014783430656010) (lf 1216014783430656010)) (node (lf 34638576115755) (lf 918839882200645690) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451407) (lf 101164465094664) (lf 69825364451407) (lf 69825364451407)) (lf 3309863)) (node (node (lf 10805797013) (lf 16643981370) (lf 10805797013) (lf 10805797013)) (node (lf 14161584323) (lf 9150566957436944203852) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 1044928579017981960) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3244383)) (node (node (lf 10846928735012546469922) (lf 136347495383080) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1679437) (lf 1130493675819008012) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 101165136658454) (lf 974947) (lf 974947)) (lf 12214919222))) (node (node (node (lf 1597603) (lf 864791188308672523) (lf 1597603) (lf 1597603)) (node (lf 106114751766673) (lf 1008916274136809524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621060246) (lf 1130500274902138922) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3252619) (lf 1071950177185087530) (lf 3252619) (lf 3252619))) (node (node (lf 2214731785) (lf 136347898544139) (lf 2214731785) (lf 2214731785)) (node (lf 34638576148527) (lf 1008922871206674490) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345490649) (lf 909808493555515400) (lf 141302345490649) (lf 141302345490649)) (lf 3522869)) (node (node (lf 10805829783) (lf 136352864600136) (lf 10805829783) (lf 10805829783)) (node (lf 14295834821) (lf 1008926170412744794) (lf 14295834821) (lf 14295834821)) (node (lf 136355080093896) (lf 972881979022753800) (lf 136355080093896) (lf 136355080093896)) (lf 3375473)) (node (node (lf 57727112241161) (lf 116556688949288) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097415308) (lf 1130507970007253012) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859763) (lf 101165807747104) (lf 1859763) (lf 1859763)) (lf 15033491552))) (node (node (node (lf 1237127) (lf 9329000506) (lf 1237127) (lf 1237127)) (node (lf 1387172460461588500) (lf 136347495776308) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709622493385) (lf 1130534360165761072) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 1071961177267748926) (lf 3195149) (lf 3195149))) (node (node (lf 5570256915) (lf 11543150636) (lf 5570256915) (lf 5570256915)) (node (lf 175926223028256) (lf 8265042170506912530496) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859747) (lf 972859988789870600) (lf 1859747) (lf 1859747)) (lf 3440961)) (node (node (lf 15100813471) (lf 126458870415456) (lf 15100813471) (lf 15100813471)) (node (lf 7047028807) (lf 137999850315814) (lf 7047028807) (lf 7047028807)) (node (lf 892973) (lf 720652910891106316) (lf 892973) (lf 892973)) (lf 3539321)) (node (node (lf 11544125578) (lf 94566456131628) (lf 11544125578) (lf 11544125578)) (node (lf 5302231113) (lf 1130491477735243802) (lf 5302231113) (lf 5302231113)) (node (lf 16577781943) (lf 828759099465662500) (lf 16577781943) (lf 16577781943)) (lf 9328558120))) (node (node (node (lf 1155085) (lf 109960491778120) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 864791192469504054) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 138003205521478) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 1044942872669372484) (lf 3293463) (lf 3293463))) (node (node (lf 18656452626) (lf 15033172020) (lf 18656452626) (lf 18656452626)) (node (lf 141300197695665) (lf 918844283602698312) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 101166075904008) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 12013854883) (lf 109955995041832) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 137999715434504) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 8560262104693537964044) (lf 16040902862) (lf 16040902862)) (lf 1105931)) (node (node (lf 103915460059277) (lf 900814490588217388) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794259) (lf 1130496975696117792) (lf 1794259) (lf 1794259)) (node (lf 1040507) (lf 828755801064947750) (lf 1040507) (lf 1040507)) (lf 9060728872)))) (node (node (node (node (lf 1204357) (lf 126452897726516) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 900819985864507444) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 1130500274633703462) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69826438225983) (lf 1044926379994955814) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695889) (lf 123154631311456) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909018) (lf 105561572507706) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1576329145188302926) (lf 972854491231649800) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3260715)) (node (node (lf 12684845197) (lf 116561118134336) (lf 12684845197) (lf 12684845197)) (node (lf 1017928978064244931) (lf 1008918475173527628) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1908841) (lf 972874282441244680) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 10847144912193109418018) (lf 1116998268757737512) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 42336231399437) (lf 138001058463756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 1044917583901933590) (lf 1007667) (lf 1007667)) (lf 1138746))) (node (node (node (lf 2483101701) (lf 1035927978913873974) (lf 2483101701) (lf 2483101701)) (node (lf 105564995944592) (lf 981901273039798324) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 1130511270018580522) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 1044936280431722544) (lf 3416479) (lf 3416479))) (node (node (lf 270353) (lf 12214255656) (lf 270353) (lf 270353)) (node (lf 11732696719620923932718) (lf 1035947767908483130) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 141302345441441) (lf 1071938082556772360) (lf 141302345441441) (lf 141302345441441)) (lf 3522871)) (node (node (lf 12819095707) (lf 126457528238156) (lf 12819095707) (lf 12819095707)) (node (lf 13758931077) (lf 1035947769519194202) (lf 13758931077) (lf 13758931077)) (node (lf 61030076604459) (lf 999906875724562440) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)) (node (node (lf 57727649128457) (lf 119855223881768) (lf 57727649128457) (lf 57727649128457)) (node (lf 778319) (lf 1130493676490096662) (lf 778319) (lf 778319)) (node (lf 958549) (lf 6272640672762163413028) (lf 958549) (lf 958549)) (lf 15435874315))) (node (node (node (lf 9740205152083120300036) (lf 900825487650652224) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 34638307581975) (lf 918834384642457654) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554312) (lf 138003608961118) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 1044942878038360132) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 112161729380396) (lf 14161191059) (lf 14161191059)) (node (lf 106115691421873) (lf 8265096213702441074752) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638225061) (lf 738678302235164680) (lf 15638225061) (lf 15638225061)) (lf 3195205)) (node (node (lf 1008911880453079184) (lf 136354877866086) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5973286981) (lf 138003608412254) (lf 5973286981) (lf 5973286981)) (node (lf 15906480301) (lf 828753600296828940) (lf 15906480301) (lf 15906480301)) (lf 3391869)) (node (node (lf 26941055131685) (lf 864785690750566444) (lf 26941055131685) (lf 26941055131685)) (node (lf 794701) (lf 1130500273828397082) (lf 794701) (lf 794701)) (node (lf 1693419988264583272) (lf 7969786163542802956324) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 105562176487464))) (node (node (node (lf 9887797121270329483274) (lf 1035940073541779532) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9076653869361651925158) (lf 918834386655871030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 1130534361910591562) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 1044957166320730182) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 1032244) (lf 12282159251) (lf 12282159251)) (node (lf 9445602264933595545760) (lf 1008916274808094792) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808365639) (lf 1044925280483049480) (lf 61029808365639) (lf 61029808365639)) (lf 3391829)) (node (node (lf 8338730055520019054755) (lf 8456142888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 16845832200) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902862) (lf 101165002440724) (lf 16040902862) (lf 16040902862)) (lf 105562176487435)) (node (node (lf 130303739076749) (lf 918828889097732140) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1130511269347491872) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 792724798580326438) (lf 2056411) (lf 2056411)) (lf 94567328546860)))) (node (node (node (node (lf 1204359) (lf 136348502523956) (lf 1204359) (lf 1204359)) (node (lf 4362477615) (lf 109955995090996) (lf 4362477615) (lf 4362477615)) (node (lf 14564352151) (lf 1130507971215212582) (lf 14564352151) (lf 14564352151)) (node (lf 17249018081) (lf 8781695105466144456742) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695879) (lf 126452897759334) (lf 1695879) (lf 1695879)) (node (lf 1581245) (lf 1008916274136809530) (lf 1581245) (lf 1581245)) (node (lf 14967070879) (lf 720657306387382280) (lf 14967070879) (lf 14967070879)) (lf 3522861)) (node (node (lf 14832377997) (lf 12885770304) (lf 14832377997) (lf 14832377997)) (node (lf 97926090784102505085681668) (lf 981901274113589332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032777) (lf 107764488110088) (lf 8121032777) (lf 8121032777)) (lf 3424615)) (node (node (lf 1035927981061849222) (lf 109958276907048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 1130525561656688652) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056439) (lf 828753601236353050) (lf 2056439) (lf 2056439)) (lf 13691314252))) (node (node (node (lf 4630618117) (lf 100064618856502) (lf 4630618117) (lf 4630618117)) (node (lf 3959857203) (lf 116556688949300) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1130534359763107882) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 882802288686039088) (lf 3383707) (lf 3383707))) (node (node (lf 11879587985) (lf 13690830888) (lf 11879587985) (lf 11879587985)) (node (lf 105565935550622) (lf 1035951066443415610) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214564941984) (lf 747680004065902600) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3473723)) (node (node (lf 14966841503) (lf 123159530176596) (lf 14966841503) (lf 14966841503)) (node (lf 1468216364308684866) (lf 1035951068054077536) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 109412288176133265261412394) (lf 122052099489800) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539315)) (node (node (lf 58827026571307) (lf 126450951569448) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 101165137092630) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 747687702794911780) (lf 8121147447) (lf 8121147447)) (lf 16644104312))) (node (node (node (lf 106507) (lf 1035933476740448320) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 1116992771199549494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 138001460543550) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 130854232637510) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 126455380754476) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744825) (lf 981890280339488832) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709669) (lf 87965628104712) (lf 15906709669) (lf 15906709669)) (lf 3260743)) (node (node (lf 2886000675) (lf 16644030584) (lf 2886000675) (lf 2886000675)) (node (lf 5973286921) (lf 81371712356360) (lf 5973286921) (lf 5973286921)) (node (lf 7449960527) (lf 8560054939110678544396) (lf 7449960527) (lf 7449960527)) (lf 3506557)) (node (node (lf 59926403964965) (lf 94566456180780) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644405983100600336) (lf 1130511268944838682) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 141303956185273) (lf 101166076182564) (lf 141303956185273) (lf 141303956185273)) (lf 112159246352424))) (node (node (node (lf 11610988677) (lf 1117004867103031372) (lf 11610988677) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 954863185017077814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 666609712007053320) (lf 15101305045) (lf 15101305045)) (lf 3277089)) (node (node (lf 50031738707987) (lf 116560447045686) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 1035937873914544200) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 101166210138120) (lf 65427854647335) (lf 65427854647335)) (lf 3359067)) (node (node (lf 10773096719422698307588) (lf 100062672109608) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233317385788735498) (lf 138002265882632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909361) (lf 1044916484390305812) (lf 909361) (lf 909361)) (lf 9060728843)) (node (node (lf 8707709976289488486540) (lf 954857686116761644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974708232082422267924) (lf 1130534359092019232) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056413) (lf 882806693175001126) (lf 2056413) (lf 2056413)) (lf 1116987273641295883))))))
set_option maxRecDepth 524288 in
private def p28188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c7ad81870c5608440318131027e1b9c5f88c49078a2dd401b80af00a6023c605cefd0c811b9e2bf8eda8c6f09940cd462b80a2066c1328c32830f18042fe80671eb607ec76d85f7003200ac0178f21030e3d2c04a80a1027e04c4043838d071e18ac09d86368c5700ac79081590c0217f47ad81fb00c608446058f1d0c562f5c6248c47018e0f1422f853706fa1b9c0814f598e5a19da315c1b103ae2dfc10880630bee0efc29b8a07038e1a4c315865b011e02d45e7845f17f93c766028bd117d6304460780c7016a3c727a5c2c704ca301c79bcc4103622dda605c6010bfa3d6c0fd8c0b058e09941388bc0981700ac790802f0bee028409f813b071a2ef45db8bb317922f2c0eb853708be281a31bcf371775061e30085fd00ce3d6c0fd8edb030e09940cc86371816259c6194ee98c0217ec04a80bb1dd1302e4df898b8ac6270a4bfcc0b16de0d2c6064967838226442b4898a8c6f25a44b6856912cd061e0158f21005e019c7ad81870bee0a8c16082c70592028409f813b02620e3431b8bbd17762ed45e58bb70416018c7a546378c0217f40fd8f371eb214dc31b897e9eb308440318c47181e2fec63a8f4b83ae02d41e28efe8c6f17dc2f6853712d226344d989c30482170c12e86b30c6e1aec14b845f1822075c6244f3797de30bc5ea8c3d187602d41058061018e3c761e28f369db718042fe8f1d1e96019c76d8ef31eb207ec7adc16d03a53d667798f1318b53d5627783449e270b6c13282c09de73b6c6098c2d1de6069c5c34ef39db6304c616815b1e96019c7798f1d1eaa313c0f58c3f00c608347ac8f13058e0b0c12882db031e1a2c3a08ef70cba028c1d8808e9e273c747a581eb187e0834031813f18fa3be4047865d0c5e1a2c78182511e253d667aa8c4f1e662ffc0578b869e273c4c1604f559db6304c616815b1e96019c78e81d50c0217f410c81fb03a600ac7908be900c23d547a980b517fe3b7462d4f559e96019c0e980211de60ec477c80a3027e31f27a9c207011e3bfc32e82c90c5e0b043458251031d3b6e7a58f1d03aa07b40f88c3f189e018c1028f55027e04c463e8bff1df202d4047865d0c5e1a2c76d8c2d1ea63bfc7818f57859209441604f559e963c740f88c4f03da30fc102806303aa3d5416182c91df53c5678a86889eab3d2c78e81f1189e3b6c6168f5383562e1a76dc05102ca3b6c0cd4f518c4e199c0774f4f8ea21a227a5cf1d1e8e3ccc30085ff1e963d3609b81269e973c747a38f1305853cde22f8f369e931d4c3394f478c0217f40ff82031e8b01ac7a24ef39e3a18042fe8091012a0b0c1178ef303fe080c7a2c16703a53bce78e8095058608bc62782c91de6025c04881d50c0217ec2fb807d01760e2417d8b8718ee09940328c2d040e06ac77d4f43874631cc63582ff06923cfa7a0c7510db13cfe1da8f3d811e197479dc62f0dba0cfa79cc7530cb53cde08186730c563cd632d808e9e6704c417082c29e3b3c7462d46e78cee1cb43734f318cf6051a797c0c71e493cb616180a305920ec4795c145011e3bf433d4ef78b56167c027805104f63bda78ecedd1e3a313c16d82c3012a08c276ec1311db93c767888c3f17fe2e1c05a820500c63c7409f813b026e31f45e68be91df23ca60638f27811e3c9632e8f238c5e19ac0774f1d840a018c16382c304ca0b2478e8c2c9e4304dc7704f1f81a203ea78ec1ab016a051433d867d0c4e18bc32c8645011e0f4402d4f1b81da063c78cc66d0e5a1a3278bc0ed00a6199c78ac7510c8119963a986649e270b6c62d4f1180d6073a754c06d1d513c3e318868e9e1b1d9c392c7590e493c2e13380fa9e1302f411a4f078d1e023c31886609e0317dc7804f0580d23c02781c15f031d3c0606c810c9dff08b404786a11dfb1d4432c4efb817208b435086270cb2023c1da8c729df30f046394ef7813a0b1a77aceef18253bce04a82c69de30144777c16503353bb60d588b29dd7103c07447338b0a18ee31d87329dd30bec1614ee78b76186c74385d49dcb006c771c02f030918fe3b1863f0eab1d542fc4ee18bee3b7e034810c9dbb0b741614e898b763a2276dc26518b51ade2d4859f08610cae1958485082518f631e86b69d933b2435c4171888e17a20b7c16f02e216ca76cc5bb1d953b5e3a28ed58eb21aa231cc7470c721b3c1664ed38b96188414085e89da33aac0184ecf8c7e1b2a766c5c30c391ac63b286b09d9717bc30e4ec98eca1a9a756c24b0d5717e475686aa9d8f16d42ec46f98e921be237ac6f50dff1d9437f4ec582aa130a761c7490d553b0614f860e8e2f1d1c3a487169d7f139475ec60908253aee00b802d06750736035816703993ae675a834f1a793ade14e860e9d6b0d741a68d409d671b7c758c72d0cd93abe04d809f00613ab63a4875a9d5705a40b585b29d530f1c1c64ea78b921792752c5e308ad3a8e1e580a28e171d443854ea189020eba74fc0bf08670bb411c442d8866168c2164e9d96fe117c5c14e9b8bf20b343ab87590d993a6624482a10c1d3a5e23185f90dfe3a563b287549d2717cc2a483730a7d3a460f18e8f8bf21a7439a875c9d1b12043074e8b8be60dcc2344e898bae186c743c7431d0b1d943b14e838b6a16fc2ec4e8187d60fb40184e7f8abe15840474e7d831a06e22eac5b50ba92c561ea83d91629) (ReplayFast.packedGroup 6 0x2f74805c95d121a0aa448f498b96d6097c5ed828101c22d34464895d121a1eec479895b13161d643a290098a421b2a4c5c23f169a097c12888c90bda1aa435d8249052e0a6c0bd817d034e0acc0e38bd30d2a09ac3a08bb30cd6262a803c34b17bd40160f88234a007175c800c5f90e8a1d643ab4ffd828a3c8c33e4fa98d5a1a4639a86909817023c605805484bf243412f89030562257259ec57517d1291e2ff85fb097d1c5e2ba8bcc89571c5c2554a1b83622f4212fc25f12191c0616d82c084bf097c48146cb8b76175a12fc6cb0bda090412f81790e020b045a88fa914551c063808c51058e04dc5ed47018e020b1c3808137027604fc5f28fff05111c0612f8ff517ba1c0462182ed0d7a286c14446bd80d217dc35e810c943703ac09c8fff18c51af630085ff0056005c06986bd03091c0603486010bee17ec2fe821905f204b408681110056005c0c281d303fd1af60f8812a8d6b1b9c60b46b38eb21c0212fc95d0b86090446485ed0d6616e414b86b90d7a1b043b287490da61a9c35a876d0492097c12e81a701d6063450d828916ed286e2f68ecd0b4e17f450d848b0bee167c2d48b35091a3ff459e4a1b8a4e139a359c95d1436293c52385ed20021aca523c2410b8617b412f80eb14823b348008766948317dc520859f0b52122c2468ffd148d286e2e185ed0b6a286c2eb874520031d6435d8fc69437169c2fe851709cd1b2e46485ed143609043654fff891617dc2cf85a912ba252424689511ffb112c2174a1b919217b450d823f0d970a5c35c87650d963fee11382cc9ff31d243a34ff78cc2023a7facbdd1e022f0a7f9cf331e8d3fc65e08fef9e022f6a37bc7590ded3fb62dc8feb847e092a7efc1d3186929ae1648a6b1fbe2b227f4cbe90afe2f5a7f3c44308293f964ee8a150552278a7f1ca6b15253f86781818f1eea2f52544c2db17b529ae53582a505622b8a535ca89055229aa767c2cd1d9e1ae27efc2ab14b93f767b9856f89de15ba7edc23f04913f6603481ce9faf04dc1634967837a0bb40888967172a07746024f01826a3c027eac033006a2e6408a8bae9f8f090415882968ec71d943b18ed89e3b2f5429b8be28f931b9c3e48fd51e3a30740d58b769d3b3a745b54f1d9e223f1c2cf85ab058e1f247ea827b1e023ba47a682c305923c742ba4fd59f8e0b1c1388fd38b3e16a47e8c4351f9b0f2c2ba4fc78b3e16a409d8fd29e9b08141038c1498530f2c2504b4f9e9a03ca4b6c30300211f263e486e71dba1564151896d1f9a3f447ea8265169e2dc40d881b7180230a4024818500563f1a7eac6e71f6a0b1a7e8cedd1fa13f4e09f84349fa318042ff81249f9f04ec13382c69f9b04dc79082c70056005c1328b71030a3f2e0d88c0092db1f243738fc90bee258c4b68edd0bfe17ec05083cb058e12fc1328965091a309a7e4c5750dcd3d860698f209ea716e47b04eed812e15d23e4c6e71dba3c4430085ff1f421f2400b8f211dd23bb47a98fb7008a049a785c04f02763c2a3e4cf110f923c8477486e71dba3e842ac82a31dda3d4c0d581ad1f6e2d245c28fc78c0217fc2f685a911ca3a2447185e3024a03a427084129ddb3bb45b94f5382be3e6c7a947c98dce1f247dac0a10ae91f2601586e71dba3e8410382c3059206147db87c91dfe3e6e1d885749ec308fc7d44ba59ec215b24c5c0ed018e030c5d2456d8cbe1a34047856d032d259e7da8f9b172518be105808f0cba18bc345815f1ee63d4c277896713153f1603581cf03a607540ac8f529f87057c27e81969f83023c7dfcf631e053ef63a0868a9f7703b45dd4fb9816202ac5ae4fb7834a06ac5b74fb583c207646014fb38cfa3ec63a086449f3306ac7cc4faf84a23d727d6c53718493e9606080c71f493eae05c808e9f53092476482969f4f1d9435c4fa59e422f4a7d1c0a1058d3e8605a80b116d93e7e2b18ae29f3b16e41248ed70bad3e6e0eb8b8e9f3300d40294f978b56167c0988edd04f60b1a7cacc2509fa31b27c9c7530c9d3e461288f029f1f2f4c7c6c4fd17c13a562ce85f91d2a1cda7c5c55b16753e263a986929ec73d8c3454f8782aa0bea7c2c08f00e63e0e32c87510c993e06563855d1589189e019863100ae0644320800f0c4e1b641a04f29877e0f0c63646358dc6023c31a86628c631a2434786270c6219043708f289eff18bc7bec65d011d3dee04786590cba189c31786410dba3ca679480569ef3023c1a0865d1eef1d0436e4f7582b2074a7b9c15f03213dc627e830306893dbe27e83409edb00ac0e94f6b831e3c0c0ac81d3185d3da60888bf09ecf0f0c6224f5f8a6e0c0c22f837e9e0301a47804f4d8182031c7908bd49883031c7ae41878dce061a31bc053000603b20c3c187188218042ff82651dba3d34163418780a2061c0b286371ebd26663a0866a932b26542ae89989ecb19ac7b1c7410cb93d8675880ec9ebf3b6c2bf8c409ebb023c32e8f4b8c5e19ac0794f29800e0d0277ec20b1dfd3ba6030806317a9061e0338f5b00a23b6c30085fb030e0b0c16382c904ca3ba417d80a302223d2c77e8c3318822f6c10880611e3b0ec405c8efe9dfb310460381d7186518ae3a88666830f061c0338f5b00a23b6c09f813b026e04c4315806304223c7477e819b04ca3cda78ecc05176e2f445f58c11016a0f147944efd9db6)) (q (ReplayFast.packedGroup 6 0x1d0433a80c712fe040c080845f1806301462481bd027e259a601ca4120323044601813f1e8a30220c9c0af014218dc0298207041a08540028037180a064c52084ef0af230fa610c0af2066308431b8207041a2f5c5208bd4984340cc0d581a71dc525fe78b8143015e191c610897e9dc7406c5eb4c218d1a197c30085ff028640cc09380af014202642fb803918420e241d1808518ce073c1da8c37041a023a610c037000a303c77181ab18413b8e05780a10c6e064c109821509de31842bc8ef292ff18042ff9033024e049402980550356069c4bf8c0f18434064623497f8086028404c85f707120e341d1897f010a3b8a153c6010bfe050c8198127015e03ac05080990bee2f4c03080c70d76199c336866b0ea21cb43a086410cbe19d40808103054e30941c483a3184630841a8903980720152153c0610b56167c22f8c27027e09fc60f8a6b054e0dd40475037841e08146214ba9806600d45c88115175140d610b8c3e9eab25248168c028347028404e80990bee31841c68c5f005e0bf47aa81a2a06704e4818cf01205f167c2d48434a05b02747774ef584a2027477a502b86960d02814c4ef0339405e15c8f75859208e2283c0a10a0e15e278bc72d202d192604c8f03031e3dd45f746378c6e1c4c347818f0016001478b46378c9219bc31b50279e3203b2812c3c51df13d8e7b18194a04717dc54082a914b5405e33680f0a02b023c15c865f0e5a1b12802cbef03d22faa5c6c095015e029c5f59005171940462ba8bfea01b0754118500b94822e22804c3c1178d3fce06180ee9fd70edc0474f839886095c5de4f53814a02bc0538bcf17160bb480b4f45818e018c148825702021aec4cc86749e7300440478f390c511a663898698980b30147a28c2e9e6f057c79b82b505720a4459ec61716793cde36186c70e821c4c3458661032e023c27783c50aee3be277bcef717d107a60b381e89def0a4461f4ecf871a311a5d3c0d11e15293e36486e2948f0b6c11c4a4180ce07ac0e74a2b9f06023a510c04503da059c0c24967985e0a44621494980d63d6a0f4c06b03d207423a3cfb302891cfe14881008e37029c03880550d973ec432846bb818e03b234bc2910389132609b82c282f7018c0e2408984be262c0bd84c9011106e60dc86910e95132678080690c0216ac2cf85fd02223fcc26482788c3b16d436545d98c0217fc1188095017a162e77080d3025505ee2c5817b180e05ec2c5808913163f6460188f311c2259c808458b9316097c2c581851e0216ac2cf802b02ca3c8413f458b80d218042ff85f7002e0124022810d025a04aa264c27f1eb63a7c0ff417b931601a4464817902f602240968ee1022200ac2c58a5102fa28520bdc17b0111077e15482cc82f723240da817b0b6a1b2c3a387490d9e06c40bc898b1e0201a412f8143025a077c77081110056162c7ec84c902fa0b4c515896705da30ba264c98b00d205e409681111dc200ac2c588e082f723240d8817913163c04034825f0bda02240a1812d1dc2044401581df099205f42c58a1513ba284c0bd828113c5162e30085fd03a60802264c98b1e02097c2f68a51149e2884520828114560b4c15486cd0da21d6436986bb0eda0a5c2c9861c83bf16ac2cf82791e663cda0bdc2a9047e3d4c14b81b11d9d02264c580890272097c2c585d905020b2478085f712ba2524479895b03be13240bd8bca899302bc4ae85bb121a08fc2dc88c90bda1a5c006800b0196030c7f586af028a1b4c33e874f0e7e1d04365859d0e361474264469784be09447ff41df8bee25244ae8bfd02f7123452389508113097c2c585d905020b244c58f0100d2094446485ab0b3e17b477080c101a6257448687bb11e6256c77b8fff174e03b433681df0e5a02247d0869717e20b6c35e827f17d605ec0be8f5b038e2fba354c7590d75077e01a823f0b72199c33687510e5a190434b80550a4a1b2c3a287590eae1aa435d85f904920a5c14d81df02f60acc0e34fff815e051407689990cf93bde2c585d9131623cc3dd890d12ba3c0446486010bda17ec5da80af1dee2ef417c81b105463d4a77bc98b1e022ed4034825f059223242d5859f05b61af413f8ff5176e0acc0bd817d1eb605145dd90150cfd1ae639686968bb3162c4c58f0104be18042d5859f0bf60bec13c81370d7a16ac2cf898b1e02097c13c8ef704f62324790802b033a0a8c2f685fb12ba2434479823f052e1ae43b287430bb2256c29385e68bb316e436581b5180d162e464900b123e162c16681b1202223ca2c5c5f7129224344ae898b1e0217fc2f685fb0d9a1b3c36887590e921b4c35d87470eda0a5c2c585930c3a122c7ff848d12b625442ec843709792f9e04a823893172dac464898b17ae06ac5e981b717ce3fa45a6c5070ae1262e5b5900d151240344c58b4d04be23242d5859f204609e4140895d121a256c479823f04961abc369874f2011408e806825f119218042ff85ab0b3e408c13b8bd305da069c5e88127017a4012811c25f04d62f6a810c0bf0471195e3648656a01b4034161813b027e2f945ed8fff0519407e34c901d8e26195280dcbd1203302f480bc1f1046140563968697038d404e7998bd6a01f3fe4367498b91e6403c4c590118bda2574486891f05523d4a807c98b11922f6c5b581b1034e2f5c5e98f13201b) (ReplayFast.packedGroup 6 0x19262a8830906163a522b6c2af20662ecc03080a1013217dc1c68bc705fa0c3427e8bc500720d2c1a086db0dba1d4c3a086290cba004404780c5015e029c5d18bb502322e220c5c189206616ac2cf813f027a09fc5e18bb31772062c0d581a7177a2edc0f48bbb05223ed45e6856d031a29842b48a5c8adb062409e8bb9031606ac5de8fb520662ecc09f8bc3034e2edc0f48bbb052219542b68649158d19562d3859f0a2a2b12324c13d03123ed42ae8bcc8adb169c2cf85148317062409e8bb9027e2f0c0998bb50142062c38b82af20662ecc0308213015e15b434787130cc20ee4047456d8426063c15282ab1321062e0c4813d17720abc09f8bc3042602840c5819109de15e45e6856b89fa2f1a157c09902b2057c0e98bba8317062409e813f178640cc5d98133176a02bc03085ab0b3e09fc05086010bf61a3c389866103160be47f18e7f0e2d062e09e818902662ed40579033176601845dc813f1786084c34787130cc2023c34587410d861a5432a80a103162eec0af8291056e072c2b58716831740cc09e8bb300c204cc5da80af0132073c52081d51dc62e220c4c5ab0b3e03ac0c4818b055e1b84151827f0d1a095c2b6882f018e084c15180eb206619240a088f914ce056c78d464984ae084c2b6882f018e04cc324497987862fe247cc2a32066050462b8c4905da3e94529468d8312062c15786e104ae03ac2d5859f054609fc2b6882f043202c47da88f90d1a25e463e468d84ae15b441782a30c0217ec09982f90d1925e6030821314d230f4148897894d3028404c85f703a6073c01781d5071a3bfc1df8c7491f3084c12b856d01623ed441780612066026447c8a690c2e0f1480a4a699df63bdc0ea81ce905f084c81980a1013218b47f0868b0e821b0c59e82b88adb095c1099033014206ac0d3856d179e18b45ed8bd717a20bb40f48f53105e3cdc5ea456d834e06ac12b8213014201845348bf1171a40140af829114c20ad436186c50e821cb4345856d032e15bc5ff4a69834e06ac12b813314ce3d4462b82ed1891299e47c8291180a299c176819314de12340a78a6894cf30cc0f48c068dc3062c0c48a6717ea1b840d58c5118860bb482046e1a066299c5ee818917ea062c075901d1f920abc811814d0dc23ed463246e1a0662f740308fdf01d617dc10a83c51f3e3e0c81f81910d1e1c4c33086e1011e409c0538c611732117c5208adb0a6e30d27cfc2150162023c32e87410d1606442ad8f9e94cf03ac0c4901d1f92062c8198f97179e299c7f59033179e01840508bf305b62fc4058901117e20f147e2862f17dd299e04a81ab17e6291c5f842af831203ac81982af203a299c5ee8f97179d4076099813f17e9299e15782c9031606240758095203a06ac8208f9714cd410604a8239188540760758189055e3f24164818b01423fac80e8fdf00c2028405983b7011e19743a0868b032213bc2bc8c65207f13f462f5027814202642fb838d18be0bf41e083448e731d6439c859ca0473f7c0638f1b0142407610a857518c93fae0c5818901d602847cb82c104a23fac10a90109fd7031c324d0270c913f266318f9717f90abe0c580eb0b56167c151827f055d3e96030821301320a4461e81d3039e29040ac81d5173e063c053803300e240743474f51812a06ac11c8c488d1b095c109868c9807057c14881d503891a3609980c7012a03cc336872d0d1a19240d58a6784722fc2316cbe502662f3a157c25711f20aa448242a78bee408c15282ab1579064e2fb8a6715be0ac4548418b83122fb409980eb205d062615382af0312062c0c982510e0230720c9c2a7055e06247d28ffe83170abc153818901423f2460b4189827e02bc81980a1013217dc0c98c031ea219f433f87410e5a18b4322866b0cbe3fac02981ab031606245eb8c4900c2031c0478011077a0bf47674feb800603ba7a8c0af02893cbe06380ee9807064c128813f015e40cc3808bdb18ae031c6018c071ea240f2601d03317b6018405781e918663cbc1068fea832740cc78b8c0317ae2f6c16d8192a07b069c01b8052855f0abc07585ab0b3e09fc15390330142169c60180890aea2fa47c785150aba2a1a601c0c71ffd1a9614882b4855f0a9c6018c1f207a2e448198bd3054e02bc04c8145203619fc15782910e5a305435281d3039e29040b381d5182e30040d8822ca07b40cc5e98061054e02bc04c8145203619fc148872d182a194c0e7903b83aa3b8a80dc0c71e8b01847a24c03a06602bc12b8bdd018e3ff2153c2c9054e300c80d4f519ea219027efc09902b2057c7ef4c03a0660944160825717ba031c07786670ea21904601835118bd300e30085ff028640cc09382510582095c5ee80eb0282122c057805500b600dc0d58c031f05406e16482a704a20b0460f82a5055624427a2c1011e473c8c33a4ee3806601c20c9d033012a3c5c0c9823917ad064e78b8193015e018435d86670cda1d4439686410cbe1a345f38b951dc600cc0d380529e2f02bc0d582070c6d308661f81e91825064e05780951842018435d86670cda1d4439686410cbe1a340c981ab034e08e4771c0a1180a057c106808f032e3d9c277897f8af2313a153c2c9028640cc30085ff024e0a9c61080610c0217fc0a19033024e308435d86670ea21904336872d0d1a064c0d381ab0cd6))) (q (q (ReplayFast.packedGroup 6 0x1a3c8198ee90c0217ec2b68309011e076c32e8bcf17de0be43a08291152e2a4c36e85370789076e099868f0312061c4a4868d034615b48198ee9011e196432f87510e5a1a8436286110c2e18b461e8291056a094481681db18211846819818912923ba40c3868d011e197c39686c503460ae412882b70cb21d44320868f0ada18447aa80370362014a308d033031225247748291011207048168a1b1df915b6819818912923ba45ff8c3f1dee04cc63e8ef9011e196432f87510e5a1a8436282b51dea076e0d881d70459068e0c48949030e1a3434790331dd2028404c85f70346076c5f48bff1dee04bc0998bcd18fa031c77c808f0cb619743a987410ce61b74083845f18ee0e3463982fd061a0cfc1a58c6a83b740cc0c4868f030e252434681a31dd2028404c85f703b6184429b8309011e19743a086dd078a1b0c5f1838d17c20bf41869007067d0f1618480a1013217dc30b8569078a04cc5fd838d17f20bf4186834106962fda1e2c0a1013217dc63a838d18e20bf4186856c861325e41e283088d870a44347903303122524774859f0b52023c32f872d0d8a0aec128830b129218042fe902d17d607ec0eb89de8c23167c2d48bef061704bc099843483b73ba44c58a6b04a2076c5f783b9025e31045dd41db85222b2430b81db0d261d4c32d808f12f20c261e1813318e1076e0e482211319068e4a48ee90bee17b40c5d01d17ea2f745a88c65186a318c097818b1786023c063865b0ea619cc34986e5034614dc22f837f06122cec0078107061618440e3829303b63a520d1c18b011e19743a086dd1f5e068a347c1891292028404c86010bee17ec2fe81430aea061c17c868d11f21a3c165822718ca30d462886c3005e05941c681fb18c214dc4b446c3831240cc5ee89491dd202740cd825104d6317c5e183c318811a3e0c480a10aea061c2fd860102860be447c89490d1a40cc2fe868f13062fa461f86e103f605940c4894920663bdc5f4809d0336316c128826b056a2f3436180c71e95260e819818912923ba44c18f2a932b19ec0a2468fa06606244a48ee917ba31944c1808f0d1e3bfa4c1c55f0aca2b8a47cc0a10aea089411188f9132a319247cc223044a260c1118225014215d481981891292265477b468f83621974604868f0e8240b45e1866b04a21aea433cf2918e60eec63b482f98c604f45e147178cb2023a370c2cb0522275a347cc0918a209ac816468da06e082461a4189814215d40c446619dd22f540af8654855f0a4455a418b8782317a0c4c1890276062c12cc259042a085c60f4259985a084c632418b8166062409d818b2066026412c8c2d17d2319463e8ef900c2023c32c87510d060abc61f81d3039e05640b381d51826069c324c03702fd0abe8198be900c23be4047865b0ea619cc05080990bee0a440808105001a117c63b838d18e60c34635834b1e7d096605981890276062c8198259184e318c5f282af187a0a4432483c318e119261578c3d02be40cc5f28061014202642fb808f0cb619743a987410d261b740e5853718ea0e3463882fd061a13f42b6d02b18d10abe8198be500c2028404c85f703a600bc0ac8167071a304463a81a7077e195427e8c7084b302cc0c4812f027618042fb85fb078a15b417c82590c920184047865d0e821b74157866117da307c6128c170c2e1a32330c68f0cc206ac0d38c048d1f17ec300813b025e0be404c85f702b2056c7ef81d3180a185c5f78c3b0d1b0b2c22f8ade8cc30f14030808f0cbe1cb4388865d0e821a2c2fd8601027604bc17c8655031e094434786170cc21a345fd845f054d1a3e1e28c6108be158c24b46618c2e1a341658661054d1a3603083c50bee2b7c7cf866188be311a324c5fb0c02062409d812f05f20f14819809917a62f745e78bd717aa185c0d582cb03a6219c0ac8f9e84b317ec3008189027604bc2b682f9078a40cc031825917a62f745e78bd702be06ac1658f9e8adb0f140599033014202642fb856d01122f4c3248ee91e3a023c1c6865d1f1e2f8417e830d0e822f7c36e902a8c9340cc04c81d3148207a40ac8b8b17a2017c0d38f8d0ca915b61e280b300c2023c32e87410dba0964157865f0e5a1c4432c87510c9a062409d80990ada185c24b845f1876073c52081d51dc62e722b6c061013230d40e78a4103aa3b8c5cc42af814202642fb838d005e0bf418681d3186e30541578c3884b302cc12c42af89fa40aa12cc099014217dc0c4813b025e0f14030808f0cb61d4c34986e50cbe1cb43628259071a0bf432e87410dba0abc5f68bf906a23dba157c18b031204bc2fd85ff097e02642fb80a102760f14030808f0cb61d4c34986e50cbe1cb4362825907120e3c32c87510dde0abc30b82910ad7129c56142af98be129c1a883de84b301841e285f70bda096460f8fdf16a2318422f85371572071c59d837d06fe0a4c308864884b317dc2f6861705222af415d8ac908be117429a8531184a2d54129c25904a63a520c4c18b031240cc04c8bb317722f2c03082af201215b45dd81d302ce2edc0d38fb5179a08542b586550162029c8058bbc8cab3c1c0c8456d8312028438b8189177208340c58bcb20120abc8198bb300c22d2c2fb85ed0ada2f2422f853716762ae4308861705262f0c7cb8bb5015e023c32d87530d261b940e3837d06fe) (ReplayFast.packedGroup 6 0xb1c1a8850718ea0c0c1d98ae314d12cf616d8c5695c7094463a83b30166018436e86df0e821cb432e866d011e0834613873f84e21aec39f4a9382820b1c12880b31eb6074c61381671822069c5494a978a0e31c41a8830301360ecc0598061031630f4107808f0cba1d0436e8a698682286e277857083173d6c0e98c2702ce084c0c58c1092db02c40538b948c230e3417e8a1a8313062404745078aea141c22f859f0b520f2453484348a0f29ac308820f152e141c030873f018e02cc1db808f0cb61d4c33981008c23117c03085f712da184403683c900460e3254bc04f0a0e18441078a6b152d2b7e1db8ac386a20d0a54bc06108be02cc1db808f0cba1d0436e865b0ea619cc6368351020229be006833e8c23117c030896d14ce184461c496d876e0c24636450781fe29bc2838bcb028225b463182c7058609441648fff17fa3b7462b450794d6141a530c1d70f91141e283845f14de03fc0a0873f18c20b1c161825105923ffc5fd8edd18a9141e22f85f705222984010801d0046027c0e9850694df03fc537896d18c63f3c62b4a9380c20ecc5498c3d041a3f02549c3b300c203f430085ff1f8a31245208f33024d25b60308291187a01ac7ad8a6703a6309c63a815902ce084c608803701660ecc047865b0ea618a44b68c7094df013c530845f14d229ae1e4857494d331847e78c5494c3117c1488a61187231b4533c06b03a600bc2fb83c90719298614886118782117c03081410bfe17dc2fe8611061330ec0358f5b01660c22308c06d07920e241c6802f05fa0c341d786111437018405983511e7d184610480a303a602f4617430983a60d4461281670426303c0c5c08f034e00dc0c4c65d1f62015a0a0c0b32066062c5f0818b206606244a48ee9061205040978131026620bc308808f0cb61d4c3398bc71872317c06389698522041a331cf131865184e4a48c3288c3198c0474309831640cc0c489491dd2028404e8099028204c40998c5f105e1844047865f0e5a1b147da830882c30a442f6853708be11841e28ac90392072c1bd8b570c26058239fcbcb08be2f22184c94918720a442fb8c7318e2117c30b8c6d05760e3412883088283050409e813f031640cc0c489491dd22f1c39f80c71e4520be417820f18bd20be4a48c388e7f2f1c61c8c5f018e1cfa0edc3b918e5058e3478a6a8283076c0b1818920660504789818b18a518460508575204a31c20edc1891292062c61c813b1f6a31c462f829118e6185c488418ba06606244a48ee91f6a0ed40c58be917aa25a4108808e8317076c7da8189129217dc417818b0c222ae450d813f186a3194530853718c1286e533902e8c2320bc0c58a6703b6184409f901b178518464178a67076a3ed4819818912923ba40a08edb0c22023c1088a69018e2eea308c611105f299c50d418b94ce076c1da8fb5206606244a48ee9105e062c0478a6f205d062e53381db02c640cc0c489491dd2196c3a986730206031c0c58bc2905f299c0ed83b51f6a40cc0c489491dd203fc417808f14d229be09f8a6b986a08446324a698312252481980a1013217dc0a08edb04222eec61e845f01de30ec336838d0e5a0bf418686df067e0d2c61b482f83b619743a0866b0c22122c09f80ef105d184632e87410cd619643a8867b14ce058c0c4903302823c4c5f98611028a3d5c35d461194ce0ed40c480a1013a02642fb8bcb08be2f241c68611061a2f12533c1db076a3ed4819818912923ba4075813b105e30d46328211011e196c3a986e514c23d7c6304a61a06606244a48ee9076a076c7da8c65186a084404780a1013a02642fb86c3871a18441868c5c892f185c24b41db83123ed481989491dd20ed4347808f12d2076c3614a1b826640ba4b4c3b51f6a062481980a1013a02642fb8969071a18441868bde8d8740cc0c489491dd20ed47da868f011e197c39687110cba1d0433586590ea219ec5308c3f17de286c3618c3d0c2e129c2494a61a06606244a48ee9076a3ed4347808f0cb61d4c349867302c602541488101001607140ea823494a7103c22b4a1ba06606244a48ee9076a3ed4347808f0cba1d0433586590ea21bbc33d80a1013217dc5f783510d8630f422f84a718760f7c1c7838893bf00dc02a4983811e19643a8864106a201524bfc095046925e60d0823104a20b2415a49698312252481988f981121b8678e8be886ff14dc1bf46c3a06606244a48bd5027a2eec35d901b054a0512347c20f206918b6245902e8c2319743a086dd05fa00bc1a59029068115b6128819a8a0f0e3461d430b9e26315a0c5cf131781058e0c490330142062c5eb8163188604ec09f8187177a31242bc8507018e13bc6268c4506aa0f040778eb30685058e0c580a102c63d9c2ba8c4e82c7062c1858c4482c3058c0b085511d290f161078291001a003c083837703950c2e819818912923ba40c58c2f041e023c32e87410dba028404c85f7061631341aa83c506820bf41818ece878b028427784f112fd0c2e32f872d0d8a40cc0c58bd70312252461782910142027404c8507189e0c2c624813d20362ef2185c949185e083c14885f70c2e2af415d845f04a2311c1c68309805e066a0edc59f0b520c2a0c5c0a10aea062a0d1c6350685062e34790330312252477485f70bda061c346818b034606244a481870d1a)) (q (ReplayFast.packedGroup 6 0x30e418586dd0e8219740478a6b0d1d192656283b9158a085c030808f0cba1d0436e8649129230ec2838c388c932b1410b8ac715be2e3c0308c23042e19240474b9f8afe3112324c06b039e074c0ea815902ce19643a88683188a30340d58648971f085c030808f0cba1d0434586dd16a230947ca8c4703560644007834496a301845a7c08f167b19743a086dd0a0d2b7e0358061011e07a452081cf03a607540ac8adf0cb21d443268061181a2e6c01b807095bf018404786590ea2193456f8037167a01c45c84b3d89fa069c32a4adf8cb21d4432680611dc62e3a563c21700c2023c32e87410dba30ec60a8f7118712b160b08fcd18ee0ecc61f806b1eb60a8c12c8061011e19743a086dd0a0e31ca4c8c65d0e821a2c61f806b1eb630b41518259028230840d3815b03a6063c010802b04a2095c07d8bcc90ab06ac31bc2570c6d18461da83b318d915ee1048213182d15ae6118c39188a01ac0e981ab02b20642283c30306170d4419f4253818e062e12b8f5c82c3141c129816118e2062c059829318c60ade63e830b04220f0c030815f09f613f42bd8654852702cc030829118fa0adc2b58c7d18e20f0c108808f0cba1d0436e829300a2197c39686c50cb61d4c349861114d213bc0ce81a102b209440e5856905751846108806d0bee0bf4007838d0396025c2ae8bb2852731f463883c3184e13f41a1418b8a0e094c63e816118e20f0c0308c3d01660a4c0c58c628af706ac624456b86a231c20c5cc7100da0d440c541618166058229ac4fd15890586283825318fa31d41df816118c614d4185cc270616061a29ac50704a631f41498c3d00c213ec29a8c4889f7050459e82c2852701840a0806b1eb6309c0e982c7042a05640b382511822069c783818e82c3141c1298c7d077e018410b808f0cb61d4c33986930dca0a4c4a4816118790a4e283825318fa0efc0308217011e196c3a98693184e0a4c61e85370522057c0e5429384a6141c63e83bf00c2085c0478293056f15fc624429380d619643a8864d04a6018452081cf20762e7a129c0b30c22141c1298855056e2ee414984f7830e15fc62142938a0e4094030861104a6215415b8bb90422023c32e87410dba19643a886ef052617fc2fd8bed159215ac22ec55b15850a4e030821108ba0a4c04786590ea219ec0a08ba3011e19643a886ef0cba1d0436e8bed06a22b1c27d84f70b3e17b42fd855b0af62c0474a85b50b6e2d445a38b291e26114c2f442b780c20a44059820f037a4094047865d0e821b7456f82b70c2e2b24812855b0afe2b0c62242b7a04a083c047865f0e5a1b1432e87410dba19643a886ef18e6313c5a782b7044e264256fd025011e197c39686c515be185c15d82b704a20b2402886010bfa08e405e8eef040208ca56fd025011e197c39686c50cba1d0436e86590ea21bbc0288c73169e0aec1288ac709de0682563c08f0cba1d0436e8ade90ab02cc3088507158e4094030885517e240940308bb90422023c32e87410dba2fdc27e8ade97ef1ad460f4bf19772317c61185351889215628390250c222b1c42a8bb88ad7317c7998bf9097e15aa42ac0610422023c42a8bc297db05045a78beb98be0b0c16d8c5290ab19643a8867b028221545d1cc5f17463ccc2538bf89787050460f8bc30585215632e87410dba21525e5c251058d2e8e62f82c31e660b240a48bf8958f141c2cf82530b4e1454308806105222b1c30b8ba2978b0c3405e83ae958f02cc616820f0b3e169c28a9025011e196432e865f0ea21d0439686ef0dba1b146399025158e2d3e1a88b4e958f2b1c15d818d13212d3e03685f7091a0cfc1ef82fd071e0e2a308c1410b3e16a43088b4f129230d45c6c2c704e210d25a7cb4f0a0e18445dc8253028202cc5c68259041608541618c1717870b6c60e4b8d8bee01b40e9802f07160e3c0b381cf03aa40940308b8c97733b6c6324b4f8c22141c8128061187e305461a821501663dfc3358141058e09445a78bbb1f9e30ca571c7510daa0c8239fcc2d18e6313c63581ab00720d2c02b461184a6141c059873f129230e44a4868f00da17dc57180970c212ece4a4868f1eea0ada571c949204a0184347808f0cbe1cb4362865d0e821b7461f8617158613bc5718b9d8afe30ba571c0510342094480b473f8a0e0a8c12c85f704a601b48128061011e19643a8864d0e7e2b8c0e781d3005e059c5ce838a97472b242ad8ac6974300cc03a4b9d871e07545c6c08f0cb21d443268077010a2e445cd8b8f16970d4427e81a71ef52b8e283902500c20a8c12c808f0cba1d0436e8c39182a215627e8ac28e7f01b403085f7187e073c0e981d5005e059c1c58c13071e3d0c01b8075174118be04b82388a6b06ac317425388be02cc2838c7708ba4094030814115c62d2c61d8211011e196c32e865f0ea61d0439686930cd61a2c362825300a214d463082c704a21cfa29acc770522185c42a80a30a6a02fc5abc57f188d14d62ff85fb097e15ac5fd425384220504612825318c20b1c1618251152d094e612815f04222d5403085ed0522185c0e281cb0576152c29a8252969701ac7ad81d3184a05640b38215181e069c7ca865495c7141c1e64a979e0606ac62a82db188d141e53585070ae92a4e1d9830314d30d441a045078a0e31d404d8c71152e318c5498c3d0282) (ReplayFast.packedGroup 6 0x3fc03086db0ea61b941bc8395186629045cb46e382820b1c128808f0cba1d0436e868b143629a4007819686fb13f456240cf957a041c29985390c2a033606780cd1d29068e1e2837d183e068c07f86e30aea2ee462f85f70b4e167c27e8515158b2cdc2ae8b348dc703fc03083cb078e317c5dc8c6109fa0c0c54989b70db61d4c372437d86fa0f161d883b503b50df60d1837d0aea09641e2465780d6028a1e2c5f7028215d4030808f0cba1d0436e83090cb61d4c37286930ce619643a886ef0c8212842518c2318e6094c5e3842318de0d7c1ef838f078a31b427bc06d07110f1607f806109ee0e541bf8b9b148230e2184c35106110df60d1806107960f1c12c808f0cba1d0436e837d1846141c612437d80c2023c32d87530dca1a4c32c87510c9a0f1c04d80ff078a0d445628c6d0cae0df41bc8537000e1b8a1e2c061011e196c3a986e50d2619cc32c87510c820f2c1e380ff078a31b432b84f706f10f16030808f0cba1d0436e865b0ea619cc07f83c5052229bc08343c580c2023c32e87410dba264456384fd03d23dec54981a7181d068e0d183c518bd2f0e1db8c70878b0f140d180ff0aea17dc2d3859f18e231cc28a86171f162cda5ccc08f0cb21d443208057000a19521e2c1a3078a317a4dbc37f06f230d41ca8a4117310f160d180ff078a26da5cfcb330aba2cba4dbc0ff0bee31c46118c730c2e2af41488c3903d230340d389b6878b0ec404d8061079231b46118213011e196432d87510ea6193433986930dca195c1bc8007078a1b8e61c8a41039e2e6c0ea80748caf084c04b809b00c20e3c1c8839518ce2e6c52080471872300c04344f780c2001c1e280571872069c0f48c0c8347068c2ba825906a20ed4030808f0cba1d0436e8308855f17ec2ff84bf01fe17dc63e8bff1322129c1574309867e0d0c17e830316ae3e5463b41a386a20ed40308309183e13dc5dc825909fa068a27bc3b501fe01841e48c61060613dc2b3ca1b152513de36d86dd0ea61d04372865d06f2023c1ca820d1732290461a4309876a01841848259011e19743a086dd0cb21d443208351076a0e0a184c3c901360d441da806106ea023c1078213061230541818a41039e0cfc5c881d50dc60e5432b8ba086eb196c32e87530e8219cc36e833f039303fc030800d0606041c148830881ff02cc07f41618aea2ee207fc37501fe05040e481610aea2ee41dc894900c2159c163825104e230e45e38211188105860e48161028203fc1ba84f71772159c5cf88ad8bee12842ff85ab0b3e17ec79982c3058e130c16d842304f5159e0e4837518bd13de07f857487070154003833e8393072407f8375070615d427b8bb887070d441da81c90bee05840a080ff0942128c1ba80610aea2ee4331808f167a0e0a0e4c1c9028217dc0b080ff094214c44a4837500c20ed42ba8bb90ace318461d82c7042209441388c411791159e1ba80ff02c217dc0a084a1094607241a8857517720ed40308303067e1b6436e87510e821bbc32e83df072a0dcc04789490422159c5c988ad017a2e8a5abc5f7061701b41c641c981fe05842fb81410942128c1ba857517720d441858383078601840e44383878617dc32c865d0ea21d0437786dd07be0cfc1a1838f05fa0e0c7ca430b86a20dd407f857517720f0c0308303067e1b743a0865d0393023c10a8bc281ff0dd40b083cb177203fc5cf814106ea2fac07fc37502c20f2c5dc80ff09ee05841e58b5701ff0dd40b083c7179603fc6308f1318a903fe07f8bcb06ea05841e58bb9061608441a883b1012e027c03083030a6e07240ce815903963cec34a41c989de2a4c36d82350ea6075434981c881ff2f2c0b083c706ea050407f8bf118c20b1c1618f3304a209c41648bfb1ffe2f225f8c3b100c20dd40b083cb17720c2c1088b4e97db0c0c19f4bcb86ea05841e58bb9061608441e383b100c20504047865d0e821b743458bc302be13f4549819717963182185c16107960dd41858bed1292061c61a4bed82c20f2c1858b5786ea2ee41e383b115bf198c5a88b568cc7082c10a8c1686170dd418589490cc630d2185c375076201840a08bed06162b7c5208c3505860b6c6194adf86ea05841e58bb907622e4c56f8b9097db0dd40b083cb17720f1c1d88c3b184a2b7e10a8ade861700cc181839500e619443a086dd06150dd605983749747014405146498ce61a4c5d1437586ea19245f68161078e076e2ba81da8643190c3a986d706412fb61da86498bee05840a08375078e1284251806d071a0c3417e8389071e19241078061011e196432e87510e821bbc36e830b18ce0d6c1ef453180da17dc1c6830d00460e242fe80a3017a3a821bac531076a31b4324853105220dd44864b5580b63ecc0a545318c92083c030808f0cb61d4c33986930a622d545d18c6c96ab14c40b08ac50aea31ca129c06104a52b161e58c728a6319241078061011e19743a086dd0cb61d4c34986730522058424585ed158a2e8c5aa8351067e1a4c030800f060a072c2988e969767025c11a4ba38522083c03085370396002c0804b8f9f2a3e02562c161158a3f3463b4ac58c92083c030808f0cba1d0436e865b0ea61a4c33983c5061519260b080610c922b145c78a67076a076a5c7c3b518712b162fb83c700da0e3401781d30bee0f1c036838d05fa)))) (q (q (q (ReplayFast.packedGroup 6 0x3340a085f717ba30d403481a2852703340a085f717c2068c61c41c9819a05042fb8be31876068e7b6810c8327286c0b1c0650c6a2a4a066c0b301990416153819281ff3eb461640f380d6023c32c87510d422b1432a825102b20a9c0e881d5045903361e280f3019a04142bf8c7281e703cc0828c44819b04140a080cd058e03fc1328c5281ff03cc6228141058e09440308c230356081c7e2808f1f7e30e2066c10501e603fc03085f70bda058c0d189490aea1a341e583c916a631b46388c5f019a30e20d1c10502c603cc0308c2318be084c0d5808f0cba1d043458a1b18463dcc2b5416381e63112082c0f301fe17dc2d3859f034604140c38ef30a2a15fc1be8c16820b068c082894901fe03cc0b14105834604140308259011e19743a086dd0611068e2ba810581fe03cc08289490346061c0b1c1c902c60d44030808f0cb2196c3a887530c8219cc34982b705260a441bac57f17710a4e07f8061020e000c0058057044607120e4c5f712ce10cc62741a3879604140a0859f0b522e341e480f300c2068c81b808f0cba1d0436e835106ea2fb463041a3879204144a483510525041607981a306f201840a0808f039219743a0868b020a0b1c77982511f861ad2082c0f303460de40e481bd00c2023c2cf85a70a2a0d4407f810506fe124c6138c1f185a0f1c1488b3d171d0dfe2cf85a70a2a17dc60b8967189e13f455b4105837a03cc1bc80ff06fe124c60f81051859124e030808f0cb61d4c33986590ea2190407f80fd03562e6402b84fd00062ee477b810686ff310c0828c4e86f309643318ef2839317f430080f30136068c15b81cf03a6059c101802f00c2023c32c865d0ea21d0432086dd03920de456f850718ed0de62fb838b074615fc39f42b7973a30fa0e4cc17180a2d2c62741a381e607240de81a3055f3d341068c16834707240a081a3058e094416183c900c2023c32e87410d162d4454b8c248393068c1e4809b06a203cc03081c903a6059c15782b7040e309460080370362015c32087510db2159a15bc0f3182e311c6028303006e069c02b82b38c821d4436c833e855f026c1a8814105860b240e481cf03aa0f24047865d0e821b7434582af0ae23bfc27781ab15263092157c141058e094404d8c17180a069c7b541c9985e305410381ab14362e620d1c3c901360d44079806103920abc0e981670346307c6218c09040e06ac01b818883470d4407980610af6068a0e4c3c901e6018481b81c9011d0abe1e4829381e601846178c350412068e1ba808e81e7050407983b10bee0ed41d98bc3094214c463641058bee0a4430b8abc819b0a4406640f3820a068c0a082c704e2094478982a301e625241598160820b03cc0d18293020a15d462f894901fe05042fb8c71094231cc2988c3905222ae429b8c6c820b01840d18293105e023c08282af18bd0a4e07981a3129203fc03081410bee0d4415b857502c6023c32d87530dca0a4c61a8bb918c60dfc250853118c10a4e32e87410dba196c3a986e50ce6068c4a480ff00c205042fb8293094214c419f8379001a25a2149c0ff00c231f461e829306fe31d215bc0f30346252402880ff00c217dc0828163011e196c3a986e5055e30d45dc837f18c201b436142af81e6068c4a4805101fe03f40a085f7055e02fc05188471122185c77b42af8cbe1cb4388848b0346252407f85f7055e185c55e84930522129c5f741058aea03ce0d181051e2603cc62942b380c230cc108808f0cba1d0433586bb178103ce08281a302820b1c1388251129201841a882b31db618b415b83c7092e0844047865d0e821b7433580f286ff0c0c1bf40f3867e003418180f31791125e0d18f130c250ade15b8c3c856716a408281a302820b1c138859f079610d2082c10518be068c4a482b3020a03fc2fb8c7318720a44219cab90aba2af2082c1a312920acc0b180ff00c2023c082865b0ea61b942198c6317720f1c6308303136d10ce0d189490566058c030808f0cbe1cb4362865d0e821b7432d87530d2619cc082809700a203fc2198291020e00340058a69038a13bc0ea89788867252461e83c706f319743a086dd1292141c61d410586a20acc0d18061011e19743a086dd020a18b41bc8c50820b0184047865b0ea619cc07f843305220412219c65f0e5a1c4407f849713210de6028826b034213bc1a142b38346252407f80610bee17b41e583c90566317c5a98c3918e231b4148820f019b2ae455e808f0a6614e430a865b0ea619cc0668106856701841bc808f056610cc1078c508867068c4a482b318650de615983c906a20dd462842b387920f2c04b81a31292018415981c9011e10cc5fa820f17dd0ace0d1894901fe01842ff85fb028612fc0e4808f0566129c631820f18790ace2fb8ab516662cbc0e182b31869072650d865d0e821b7432d87530ce62a4c53481c918c1068e0a081a306f20ec41da88ad17850de61bc81a3028222b41518161158e3ccc2ff85fb097e265427d4ac782820b0c16d8f3317e5265607f85f7094e2e7a1bcc37903463b6c0a082c305b630740a081a305860b6c1648f3300c2085404786590ea226545f94ac59ec6023a1bcc1a302820b0c16d8c530346050416182db06f23072371c20d1e050de60d183c902820b0c16d80610dc6083450d8c5506062a4c0a082c305b6) (ReplayFast.packedGroup 6 0x68c2648fd705b609ea0c9c0b1015e03fc0669013179d058607f81410bee16ac2cf816105860b1c1648251032601a4780810d1f2e09ec01580c105b6074c157818a832703fc0a082c3019a2f4c1038a8917ad05860b080ff019a02240c9855f1db5064e7cd816182c205162fb806902820434060802b1e0203fc16182c71f2e074c16482510316018c04786590cba1d443a0867b0cd605140768bb482c3058c07f82a3019a2f5c5f18bd303260ec41df8160832706ac0668be300ca03fc0a0808f1f8a19745ea87410d163e44163416381fe03340a085ab0b3e0b0c16382db1fde09ea07fc0cd028217dc07f816317ba310c034810d005a064c630838d07920dd20c9c0cd02c63fd45ee85f700d2050408680c1003e00ac07f81a300ca096460f8949032613ec1dd8c5e84b303fc0b18c43019a3fd45ee85f700d2050408680d3175e068c7cc86410ea2199c06080ee82c703fc0b18a6b0bee01b40a0859f0b520a4c12c861285273c043094259821a00b41c683c70869076e06681410792299c5ab802d061a3b845ef8bd717c22f4c5ea8039069602c40d580570c821d443448fdc82c7058c12c89490a6217dc0348141021a030407f81a31e021a3c1bf8293179230ec0318f25011e0ec40ed429382c609644a485310bee01a40a0810d018203fc0d18f010d1e01942b580cd011225241be425981fe058c1bf82590526068c78082a707123112153c16304b203fc1bf82931e0216ac2cf827f0ace0ecc7ec81d500ca17dc0348141021a03040d18f01011e196432e87510e821934320866b086615b41538ba900e22e4402981ed1f950a9e032808f0cba1d0434586590ea219340ea80cd011206ac77f855b054e19540ca8373000a056c12b8075176e07b45c4456d977a0f1460b45678ada31ca1bfc16301fe0dfc4a4853103461a3c29885f700d2050408680c11e02219c06680890ace0194047837d8cba1d0433580ef06fa2f322b3cc3b1792018c793437f81fe058c12c86130bee01a40a0810d018200ac2d5859f1e0209fc0d185a906fe189c2b384a08c4f058c07f90310c250dfe0e9837e8c2703347f4456b8766023a22dc45b1d290e2661288551791068e05780b11ed225b20b1c1630ae9064e81b868d185d058e07f83cb2062033405983b117ae2f8c5f0820900ca2d3a07fc0cd011205042fb819301fe2f745dc8069021a3f54016816300c6084429b8c61071a317c1d880b31305058e0d180ff832605042ff85f70bfa03fc0b18949092614c40368389071a2f145d1416381fe03340a085f702c615ac036838d17c200b4086456b8326096407f8141092615aa2b6c5f700d2050408680c11e0203340448065077e14dc60a8bbb04ae03b4336872d0cbe023c05780a717de04445c9456b819a02245f48bd317c614c403283bf03d229045e88b8b02b6069c053855b0ca9058e0c980ff019a05042fb816300da0e241c6838f005a0bf41868ee117be2fa47c7803906960f0c1a28ae30db1159e218844906a223ec49882b1120d058e0c9825901fe050424980b310ce03345f48bd317c613f40b144938c0217fc2fb84928a63033447c418b97763ffc5f740ff8762027c04d8193028217dc05980ff0316252434782931e02043401580c118722f1c03184fb811e125e0cd865d08bb09447a5418b81fe064c12c80b30762026c0a085f705263c04086802b0182074c61c8c23178e018c0c5437f87620334044837f00c6023c32e87410cd610cc29b8c25078a2f22219cbcd078a30b21bfc3b10136072460a8bbb00ca095c0478f651f750a4e0668be081ff027c04d8193028217dc149810d0056034c0e9868f01fe0674277837f078e0d4405983b10136058c0e48bb100c600d4605437f832640c414940ff813617dc0a0810d0056074c0608f010b56167c13f9031078e03fa1bec537177503fe34780b307620334044837f06fa018c047865d0e8219ac07f84fd179a0f1612b80ec86ff167c2d3851501660ec404d816318ee30940e48bc902be018c12b8ba5150d0df661f84fd18290a4e05983b1019a02245f4821705262524774808f0cba1d0436e845c852703345f4821706a202cc1d8808917a613f41be8f1d078e0a4a1bec0cd03d229045e88b8b034e189a149c0cd17d22f4c27e859f0b4e145410b80b307622f9430b88a5011e19743a086dd1585064e06681410c0217fc2fb80b303262f74034810d003e034c1bf80cd17ba3f541d883c918c2317c181837c832715d40c980cd0762027c04d80b3028217dc1498be100c6083c780810d011e2f1c060865d0e8219ac076843304ae308a0c9c0cd07960f242cf85a903262f8c780843483270f144a483b1013e026c05981410bee064c780810d005603040ce84ef1526058c36f820f0e5a2eec33680ee83270f144a480cd076202cc5ea820f03250f1606683c90762026c05981410bee125c61281c917c6084c03183c4892f0ec404d81410bee125c086802b03a613ec10785078426305227dc30300ca0d440598f3c892f03341d880b317a6084c0c9449380d2043400f80d306ff0dfc0514433819a05042fb8be11e0204345e3802b018215b407643c59e0204345e480c103150dfe05e80bf02550dde0668bd50bee01a40a0810d01a62eac01a808907920724149837706fb0d44184c2b300a90ade7a086408347)) (q (ReplayFast.packedGroup 6 0x74a1bec08917050de60448b8086ef02245be437581122dc215cc08916dd0abe0448b68854f02245b1428f81122d7212fc089170909663a38052825f04bc0edc04f1e3d073e254835f16a9072e35681a38e6a1a720c9c0b11f31048e2a9860e8243048c3068120830f1134753415980c60a440ac8100820f0184083815982b2072a0b1c4a107de11d20acc6b90ced04363a0864500a503fe38986c6811f041404582db17ce0b0a045c105011e022c04480ff16fe2de4032810f022202245ba8fb916ba2d8c104803b021a01c432787530cb6068a086c08903aa07647ec8b7281ff02245bc808916fe023c08689490bf6180417c808b1e0202245ba8fa116d22db416580ff16c6030c0448f011ffa2da207fc08916e62dd45a486010bee17b42fe811501a62d740ff8ee103b23f944f0813913ca275c299853901fe2e0a086c08b1e0216ac2cf827f0bf6180404782f9050503ce06180ec811f03cc028808b1e0201a42fb85ab0b3e023c096810d0056066c74f8278811f023c0a240cd840202f411c408f811603f4047825f01e62524045808916fe2dcc0ac8537170d023e079808b01122dfc0ac8b87011225245b98537077e083c03280cd011e196c3a986930dca058c2ec81d5038e003c0ae837b16de0e5480c8b5c82c7197c39686c50cb61d4c314820f0112019412880690bee0b2415c8617170604e408686bd16fa03040698b6f06062d8c0ae804100210566032894900a201a42fb8b4d030e13bc2bc819d014200ac08640f38116056478085ab0b3e09fc0448b79022203f412f8f0101e604160448b7681e70bb408280890bfe17f45b88b7f16d2095c1b983ab01e505660a2808b1e0216ac2cf827f02b103ce0798a6482b303f412f8f0100d202242fb8b7116fe2db45b4821300ca095c0ac8b87077e14dc5b98fd903d229040e981d516de2d7401580a9007a0504770837302722a0430b8b8282b3019404480cd0766023c32e87410d16286c0cb815902be074c5b9408b82c2051412c829103b6058c0458949011218042fb85fd16ea073c0c982a7130e2a4411089db16ee07ec0b2828e854f02247e68e9c8327022c30085fb05ea25240c980bb00ce02245ba80510c0217dc2fe828f02ca2dbc0fd81d713b605347518e9c851f01442cf85a9033609ac7e8419381122dd45bf86010bfe17dc2fe81ff16ba07644ee89db0756064a12cc08b129202320edc163017e076c11c421b825e028a0edc08905da2dda0b1c145019e022c0b1894901122e1c5b98537052219243a986db16fa0efc1818ac90ac60d120b1cfcd02c5061e0448b73019a2df45c2820f07660c0c1a78f7882c702245bc808b129202245b98291030d022e0b0808b028903ce0b182a914f1022e04580f3039f07242bf81c4839302245c34149894e05220c5c08916d903ce7da85fd0c02022c0c5806b039e074c0b38203039202ec010857b00c23e6c05183cb038a01ac0e9816701122dc474e80b91f6e286c07941c98116062c03581cf03a6059c0ea857b00c202247cd8b7501122dc45b68fa11f6e0b2c77f418b9f6a02240c58b7e838b02245ba41bf8cbe023a0c5c08b0315068e1d98faa83270dcc4ec418b8af601840448b7116e62dd405c83b30522057c047865b0cbe1d4c39686730d261b140e281d916ba062c08c8b63018a04020c5c291011217fc2fb85fb16da061c16583cb09421a94261825708462da20c3c5fb0bfe12fc04485f71d3a2e0c5b684a71569058e2fb8a5d14b60dcc52b416181122daa0a2c08916f1022e0448b6b01122de4030808b00d6073c0ea8a4103d218440448b7f01122dc45b78b5d042600f41ca80ad028328ac03a40ff8c2a0a3c22d408b811a022c07f86e1131503fe04485a70b3e2dc45bc8b7f170e0a4429b85150a6a2df2045c57501122dac1e58089019e022c5c140cf81122dfa045c3b1011a022c77480cf0ea6196c36d870d011e117c1d8808916fa0c0c07f8490819f1a4c339845f011217dc2f68b7116f22d240af8291019e072a07fc3db067d033604480b716d902360448b728117022c107820d183d022e2838c34811303fc04480b3011602345358186811b03fc04480b301160504163827104a20b0c164894900da17dc799808d021a096424980c10792062c1088eda811b050407f80b30326022e044806d028217dc0b1808b021a00b41c683b107920de40a2408b8112058c07f80cd0b4e167c5e98be117ae06ac10381db1db614541e184fd0cc21f8c7e24089816603fc0b08141058e09c413282c31292014430085f70bf6068c04681c900d23d84153818705f604440a88f470146022410287c906ee086c4614089811603340448bad185e2e546228035037e0d4438d42a78bee07240348141021a030407f8f61058e094416182c9019a022430085ff0bf63ccc249818b025608440e181bf1db623441e58085097e2424149c3d7121507267e98530834703fc0b08141058e099416180510c0217dc2fd81a300d20434060825905f6054405183b10526023c031806503910a4e07f8141058e094432e87410cd603b407f8141058e09940668ff084b317dc0348141021a030401580ff058e09c412882c3059225240288f330926062c04b83b100c63cb404784971769068e07f81610282064e1638265019a2f6a0b0c0ff0b56167c0b081931e02) (ReplayFast.packedGroup 6 0x204c1b98d5b03c23882423c8150aa60f5c40747ad80d6211a08fc2dd05da0a7c0358555023d1e86036829f0dae0b7404582ed0c42019c03487a1090e2d8c307812901c2151411e85b90496185476187ad0be614c2423cb69108e0a446de8cf103563742423cdc91b0a095c6db47ad8a8a16e442385f508e91e860338025002a01ac03480e902521824244847d03fe1eb411e87a104921e0c0be87888f4316e430a85f30f421e242a8853096db0dcc2314b6b8b9210c25b1c06d00d211e45b146d780ce009400a80690dae04825b4c06700d601a46a68d9b03b236725b1c3e907192d7611c81f88a07140c2d94b558b72208a5a7c621169d2d4e2a581c1053614f45a8c5ed0d7d1cce3998496969f20f415888b0969b07fc5a5c09104712d2626585b2967b1ca429e4b378bea13ea548c5f515212ad630a8ab48c7b18f43a74b35847e3ab2232c48d08c92cce036806907de0e32571c03300aa1b2c3304adf804a026407d4ac78b9217a2562c09104692b0e31d84968a0f141c1fe4ab78be613ea55ac74f0bad2a5e0b6819c9527011c0434a918a9607043aa8fa705292a262fd8a8182e605d42d94a6982ca0672187c30f07ce14a419d4a65817e0bb41184a5d877e3dc252dc1b71c11295e2e0861a874312041d0860e948302fc09980a294570d6c72a42bf9b5e38d4724813105c20afa3b1c7630e85286e027842c93cb16d48008e8293b7089474d49d98e3614f24ebc5850c761d2a4dbc39500e505ee0ec817a8ed703147a24713809203a20bdc071203e05ea108c211015a0e5403987130c99037606e8ede82bb05740ee817a8c2318443b587050bda157429d858f0c3126562218449067526460f9898b817a021a4c1cec30d9d07d60e0855d1c59047e0fd81ff023e04440fa8161011a0a440a2497985623a0c7438eca92db1224042812a92d311fc20949678aba186a47cc52d030d22b620985ad09c922961f484129123155430748678b72125a375c6eb073920be02383a3061a0cea283c5f90a0d1f8e23c83e908291d961f38fe68e83151c3a0476187d210623afc2a905311d7619984188a7f152c3aa859d0a7d1d6e2e8843484f3174413c4759865e105e1f384168eaf0cbc20d47538c4612e23a8c4970bda15023a6c5ad09ce1394026830f06751d261f384148e8f0ccc27547418aba14fa375c59d0dd51cfe1978ebe8e7b133c0184467891a119a39dc5f90e9a3b1a372c4cf0dc91cde1f784328e6b054c0a780a28e5b08940f247298bda125a391c5310b1a3b1a390c755047e3e9c14d471fa002175238ec23f05351c6e7fc87268e33400476347038e063fe476347178c46183a38ac3e308d11c4e03283bf0c511c4603380bb01451c1e00b818488e314042ec84708dfb13dc185830d1d411b6e7c986da8df70d0415b80568de7120c09544c18aae0eb225dc4c10c0a12ea376c13501f51b9626680308dc30fbc23b849907111b76056803f073601d236cc4870c1d0bae17982eb0c1d1b5e0748487024d1b4e1f384128da302fc17082308d93056c81e8f15031d1b1e32086c5876e18a2173c2e70c1d1b0e019835b07360154360c6cb00e51af609e80fa8437013c10d46b984223df235ac1f30c1d1abe321853302fd1a961488100865711141f3832a8d430bfc19f469f879615da139c27304da16ca34ecfb3028d07de11f829483eb07dc0fa860e85bf0b7c146469789de14ba34acfa70ea90a1612882848d2718a4798468f80420612346cf150dc519fe33f869483fb094414141db8276076a0fcc1fd0c1607e2345cf190d751a26038810d821a1942188c311061e16ca343c04503ee0e9c04345df8bbe0a1231fc63f0c311a160ad81e102fd19fe7de86e28cef174413f427d8ba209da0acc0c502b109d613a85a504f9050602f81408ce702a47c24159841e0562336c0630d2d094e10982528cd7017c38d46678bde3a22331c5171d71198602f8ba08cbf17d47e3465d8092061232dc5ef1dcd19662f78ecc8c9f0d7c75a45438be2150a29fc5f10a7d15062f885408a7b17c429e453b8be214ea233c5f308cd118e2f9846282030184080407580be01d20e3c063038d040e030810280e3017c038437b80ca0dea039c05f00e501de02f8076849b16e4126424b8b72092a127c5b9049d0ffe2db83fe880716dc20144018b6e1002124c5b90491175e2da85d68c3317bc30c42958bea0a52234c5f308d111962f98464853717d414d42998bea0a6214bc5f5052d176e2da85da87fb16dc1fe461b8bde186a324c7490e3d13ee3ac84fa8c8b1d6437646338e821a1a314c7510e2d189e36986d08c2f1b4c36046158da61aba309c6d30d3d184638c87068bf31c6437d45ed8e6a1ca22ecc7350e4111be3b2846e8b3b1d94391457b8eca1c722b6c6c90e2915ae36486f28acf1cb437e45398e5a19fa22fc75308bd14d63a986d68a671d4c34245318ec217e2283c75f0bf113ee3ab85f8892f1d742fc44758eb617e2239c73d0b3911c639d859c88df1cdc2ce40118c66004222fc62900210966057825888b716e47ed41718b9205c21c2c06d0709021e0338086833701440cd438780da0e1a1c5c06d0715067e028819e833b01440ce41a180a206820e8c06b03a110ce2fb847087b717dc239438d8bee11d21c4c5f708dd03ee02780fa86ff0dbc04741d380d6))) (q (q (ReplayFast.packedGroup 6 0xd1c44c86fb076a0d3c12a86970ef608544494255813a024c05b80b9193e32941768156842b329c12d8b6100a2328c0278c9b16be0a9c10a8255196e08ec281425b80a2328c0498213040e32a45238ca484ab3df47bb8345001a0c1c1828f5d04b611ba10ac4fd042a3df47bb8345001a0c1c1828f5d04b60954237c5d508de1d0a5fbc4b117eb0d346584bf38996139a5cac5ad0b4210c227fcb951a0d13e629784cb09d5032e0498555046903261038f351706117c27f84f90192032c23787430baa1efa339c46b0941144e03086728a1f144c2d0850e97e30274049815697df399c1298da297d7137430747718ee218a23aec3e7090a1d7230cc5bb0c312f960d3878097bf155c04283ae97bb0aa476c4bdb813a007c76f4bd9813a0b5616a82c497af1d1476a82488ef3017c0328779191e0e8c6914bd18ede3c9a5e7cbbf1a412f36690834f1a4d1bee65a834f1959003e00780050df52f2e0278cd1069e332a5e4cce5069e337a5e3cba5089a1e6a5e2cba5089a2ee43cd4bc397860d441ad8d7a978732b41a48caa978311345d24bbf86a20d6c72846db8db601ca3c8c5cb05021e425dec5c90bcd2ee61ec87ae976f089c1694bb580a234046df81b11bed2ec6028834d06be34025d7c22710592eb60d281a71a2d2ea604f809d009e2ea25d5c04f07ce10c25d4c43107de12825d2ca1b013e027402784a10b920fbc2184ba18c422b1a5cfc01f002603a25cec09d01260a7c0ab4b9b8b921e425ccc5630c312e5e1648b8e8edb0b34313876c972b069468c496d854225b25c8c48709120cea5c7c09304712e3623e860e971706ac0d38dce971306ac3c04b878aaa13b25c2cd21034e377a1c1c6470dbe0d441c14b83840e1952318c63103212e0623e812a96ff03a45bec48708252dce050809702ad19e61d1866d861a0e12329c0c5020505ee0b7819a80170a440ec86530202000c005817a8ca719e47ac86990ca619b4002807082f708140bd4b6987e20c542d94b55841a065a5a7c2a1024e1bcc0698ede95230f2418a83868e6b1cd443e48b18bda1c12451c051033a009c051488f87ce221e2e885b2910b188c75b487d890612fa437c3ef086920ee2a3848d107616642c8853b1e1a1862427c5711db520ee24685470c221f9a40cc5bb0ba9203e2658b7e900b174421547e7891a118a3e9c55b098e14ea3e7c2a10aae02140ff45f9864a0cc401843e18f2e047c04d809907c21f4c3f282c70af21fcc15885631c9d0f862fc83e1020e20e43f387970bea0a74033806b0aaa20ec0ff88050a8e08642dc873287c3041c3cb85f5053a019c03583e10aaa228410088190a8e05e4238c5b910f90f863cb8241023e041c2fc87cf004e066c2fa829d101e026c033802500d617140c685550ae6213c10082470f22138429684d70b660f84437855b098e30ac238486f90de33fc6ff834b1c01213e2e487cf8bf21e5c083829d023e026c033806b0aaa15cc0ff8201043205e4013819b0f9e228c41e87ed115606342ad8e0a8f9f2da42eb87450e963b54348845b100a206473e87ce8fcf156c41d45f9823e145c2fc87e70f22213c43fc8a30a361fb23f3c5f90fce213e29085190fc91f9e2fc87e70b921fb23f3c5170a46146c451886d030f18840c345f98f2e047c04d80990bf2171c16387e7107a22c4158884f11551f9e04d85210fa61fcc15887e7109f15d42ae8e4e9057132c28845f98f2e17d4083829d00ce01ac2fc85b50a4215543f382010f9e151c0bc887c8bf3047c28b87910f2e17d4083829d00ce01ac41e82410aaa22ac10088230a8e05e42dc85f88ff3171c3c8c6210bcd17e623a8ec30491041e2fc888710a2047c41585bf15be1e441518b730b7e16d43fc884f00d601a43a287430d6213ec2f985970be230c45df8bd904ba08340af80c7020d1e462fc811f10561fe456f8091004e1f54111819b046a1e266c58df504ae38ca2fcc79104821e2408f880f00da01ac4438801110a2d8c4478a9110fe17e44554a91915620045aa848515222d3c14f8122910b1e2444388010f2222144558b7d11612dfe29484e496fb16dc120889d85622a42443c29f0c42047c04c8091058e08d417a4875841a18a241ac4890f412056013819a8f4301b4033855307551e362258ac68f13047c3c4878d0f5a20d43d087ad00da01ac40a848908fa21d444388970bf307041b98e2688e711cc2fc83fc902b0a7c3d3c067004a005403480e902511e8612087ad053e019c03484870252038440a8fed0d4e3e9c44b81c1052a0ac444e478d8f121e9c2da85f500ce01a414f8487025203843d085310c2a3fb43c647a1890e01b403385450aa20eac3d047a78f221e9c21d85b50bea01b40338e830e8a13ec2a285510f422de624483aa96ef092c30a874f1d8d2dd6033806b0aaa07fa227c44f08252dce3fb87d496e308f412547ad853e019c03487ac909f152c427481d82fa08f440e82488ecb11fc3b24b6f8b6a0ac43334b698b7e16f441c487d8d56116a423c7451daa116a40ec6150e9e1fda08fc11f0511204e2df88098b6a2022407c09900da0b1c0454809a0021fde29085d68f5b120c0aa81268f43152c43e411f95be01b4033801500d6009c310819b053e1b5c17682dd02aa022c3c887a110121f3c08f81850fee1eb440e81c1108e183c244847d101e) (ReplayFast.packedGroup 6 0x1d142a884fa8d0f094c07982590f02137c2574637844a0b4a1fdc35b06c239ba18dc35f06b639b212cc2ed171d07ce5f884b5096e047430740f384a6085402880f31b5e36ac12c8dad06362d7c0f983fb03e2369c0d3837708c21f7c24183d30fc10fee5af81f306ee11841d286368637013c6c180c300a236ac01a83470046004c6a7805f014e1a1c328807100e607541c783fb1b4e40f40ad864308be199418d80e31b620fe419d46879a9e029c0288dab006a3ec4029903d035e369c6da84e10c6f0d6c6d8425984a603cc0288b891b5503ce0798253042a02bc01a805106b60d841ec81470cfa3ec402984af04b2064c70884e11c2d096671f84e11c8507f61fc80e281e718dc12980af042a00d41bb80e1012601441ec80f31c022ee45df877b09061bcc5c286870e2e4062079c3d904a60d6c10a80af068e299412c82db028e19f44cc81fd01e509661a3821504a60d6c1b0877714ca030c5cb82588eef0ddc1a380510046004c3bb8e1094cb0ddc02780230026364c3bbcb910195096601a8fff04b2095c0d38e671cd213846f2468f881a0cea31bc253042a2ee425180af006a1dec14f82a1012608c41fd84af8c6e2ed40d38dd287f7004c3474253809e332c10a8d2104a6337c1e8c0c305ab03bc4cc867d016e0f640a34253809e332c06182d517e2013c66582dd1a56014468082ed1a2a081c12b80b907a23d74129805f19aa044464942d585aa34f4257815505190b561a38be507f2008c00983fb1a660cec1c787fd087a10e40278ccb018603842448bef192600ec16a877702520a8407786691f2601cc0558a6485ab324c0708cdf025602a416a4777886e0ddc089860f0eee34fc2598ba511312fbe1a3802300260cec24487fd00a234040278ccb06ee20bc69d80650766118468a820701723c9a5f2c43701c21e8c243874894cb299468a41918046004c23f8190895f12c469f83b7096e12d40288d0106ee0d1c01180130042178c22884af0ffa0cec307838f023a0a8464981d100be00ec05680731a1a21d432642d5809e332c06180511a0202740a3867d133203cc1e2825105aa34aa5e1c4e50efb16b420c43e588ae121412dc3e7083108561f2825b17ca096c1f28215095f125469983591a8112561a78407869234e210ac2150916013c12d8bc30efa12bc1a385e31d4a101c24a4be59a422e7e1a48d1e96f701442e685108eff013c1a48cc8895f096c3be84af17851dee34e80528df7173421a43e586b60f9234bc1e100e90f961a8825b0efa08547288d7b06c21a5c1db804f07ca364a34bc3b701661a5c3bd84a70f5d1a5e0288e11009e364c04e809302ae0b740878bee87ff132c27243e5886e128c22584430f7e1e8c2ed87450dee0ffc1f283e30cab03bc182c4910ada19c212dc77d060a096c32a8351068e008c009833b081e1bea32ac013068e008c12d877d0efe178c19d8405042a122c0278495886a1744144425b8efa007c0098eeb04b5032e0658461971e0b9e17782e684b7085418283c10efe1df41a38351069e32d4199825b09463a9212dc46109c232841ee825a88c3017c0328c7f074632ba12dc0511946056c12d804f19363df42308fbd0ada125434b8655032e069412b8ca5112632a234bc09f09de158c2bb8cb6860b1a5c182489385b62e3a34bc6970ef91fa602785ad0b4210d23bfc77d0efe103c65383511aed1dfe3f483510efd1fa63be86971aed1dfe5cf8ca68efb08543bbc48b14351ade2eb8ed704950d5e04e862305890cf604f802316ae3b74045428586a20d5a10ac33d06a208545dc8893067a0a141af830701120d1c1ad8be51cd9043631b80b100a236fc6ac803703c204343304637843206ac5da42858c460a141a88b8f06c70d7c720428586a20d5c142842086af0d7c72c4285840e06ac20880b10c3e188c1b18357050a3c5a1b1c3630c6e187c3f78bf50fd11046027835f1b290d5e73984b31b650cf64498bb9042a0d1c0278a1b0d6e198c19e8d3d0842332c6a083571a661384679815b17ca188c30f84b3171e337c68a80b7034a10441e8877688232e3c68a8b7b0fde1fa42bf8666867b198c50d86b7068e0d346a38349076a34d419e84e119ea10440288d0502b6013c667809d0c46187c2598b8f19c6345c05b8207034a1ddc69782c504a2063c7de8f7d0efa1dfc2bf865a8eef081c12b82cb031e1ddc7834bf58ec618725f2c33d0823130c08d8bea867b008c00984110323120419d4141840e056c0f0814100ea0cf43288fbd03212f660d28780970706945c1496987ce25a235bc04f0d6d291e52381c496c300840ea81d116c2321c0eb8c8a96e32ad45b84bb18a8e1aaa5b0c1d903c233aa530ca6101192d7e0498234948f027c0118b57011d224e10a84af17711ff601180130aa60cea3bdc3511b611a5e2078b9e895f110c5cf44ad85421ff2237c593049510860288bb11c29100e1af8de6860f0d7c1b08e74842b2ee410a8cad06c20d7c1ad8d7d1afe35dc2f187bf0eca1e8c3e2861d0e8a1bdc2014305995a0d846bf8bc300a235d42708be51ae108561a8821484ab06ac3f04215842a2f142258bf4842b32cc1ec834d00a2328c0278c9b194e0a9c658841d0842085424c8bf7095a12bc64f80b717861bec1da825b09ba2f6c3078c9d00c2031c1298f5d195209445ec4215994e)) (q (ReplayFast.packedGroup 6 0xd1c0118013019604340bf833b022f1034095410d842a032c0a1804101c2122409540cb8022013c5b28b6701e610dc157811d00a60d1c0bf810d069e2f2c1ec85e30196226466185db0e8a160427d40418022014c020831906961dfa020c0f3173a013c008805306a232ec6648011009e014465f811d00a608541da8bcb016e138465e804102b6063c661820703223204150811683230f640f084ac831f1834305804f055e118208bc18f0126013c0098117010e32e41d180c5199a0c0c79c418f809e0084031805f198232040f781d081e70044079804f1796014c0bf818f09c232f20c7c04f002203cc1a3811d055e014c0bf81910196330c0288bd9197d05fe1a8877e8023014c1a8801081db121420c4011802203b408e8053042a0d1c0bf81fd031e115a0fec0e104b507ce2438418831f178c24a417f81da05fc22587be82ff004428f80ed086e0854061805301c21d943d185db0e8a1bdc1a483b50246128c3d484990caa34da0a0c40d17d5048e1f183fc802308541e880108227056c5c1401180a60d3c1a8834701da085408e80e102820044089818b179232142f1810d0196115c66d80b90eba014466c82070126004c04384e103aa335c020815b034a05fc34186331e9e1a8c0c7822d04a20b2414341138126008c009833d173a0954089833b081a183c26e8555010e3262089c33d0193122409140118282014c1a78351068e03b408e82150322004419e84b70192044c64c83a702aa07ca089c4e109ba178c19e83b500a2183c0fe82e903e60a840898c89191a0a1c5b08c830172081c12887731881032607684b1096e04741a3819100a60d3c1a882150046004c19d845104a6326427080c90082321a129c33d0126004c04381550aaa07ca064c0ed068e008c009833b080a047419e8053069e0ed41a8843700a2138426e82530c1e0e240fe82e917b607cc6418c9519122d6c5ac8c87191a0184181815b034a02e406440118046004c4ca8351190a0e8c028801119b1050602980ed042a047407081410eca2ee212ac2f117e1094e011809f16ae0e1426e84330226183a0fec2e705190506056803b00de0d441a380c3013e0144011801306761ff41c781fd16ae0e7c12982550bc6138412c8cd919ae032c66d81a502810966011809f16ae0e3c25b83a105d201cc143845d0ca109561a383510ffa008c04f806f03fa2d5c009833b073e094c1c780ad00be0d3c1da805100422f2468384b707420a8403981d10c9a21d46874253868e115c2f185e117922e7430741fd868e008c009833b0912008c009833b0ffa0eaa008c3b50186027c6708bc900ca0c0c2708cd70082056c0088a4f14ba0d142b78ce681db03cc029834d00a60ed410a80ed19c60144682811d03fa094412b8d2f00a60d1c1a483d91a6a1ebc0c88357098507f63b780c303fa02dc7ae41fd80a2341410382131a2e224c69740ed823a014c10a834706920ed469a825503fa094c06180ed1eba19a402f80650002199464b8d4507460f12129c0b904a507f604e8251023a08540618053076a07f40288d0504ae0b14697425580a2341410382539d3e345a0fec0511a0a0bb416e8d171a5e081c05c82570ede3d720c9c5b104fd0476029821501e60d245e68d1f023a01042708cee823b09641c7825501e60d1c10a804f198a030c02983b50692347c1298d11032619a43328f93023a2f340288cff020a024c0fe87fd09c233bc0ad845f0606348c1cf83a305d6323c056900d00e907f60278cc5018607f212cc0f3068e08540278cc50186014c1a48d1f032619a43328bcd0046004c19d83f909c233bc02080e284ab064c334866501e6014c1a48d1f042a013c66280c3068e00043bc838f0789094e0278cc500a233fc10380b917a1064e0798215009e3fcc662411d81e608540278cc501860b5466e410d8046004c1d2868e81e70d44029c25300a62efc129805301e60d8472e40f380a6094c0288e01016603cc320825481e7014c1298215009e363c06180f3021a02cc08e84b11cb60edc0c982a3028618ac0768251057e014470081ab040e1dc212ad03d09c2377a0c9c04f1b1e014470082751c92084c12b87751eb9047602980f3009e363c0868517086e01447008bc507b2226408e81930546095c13a8832832738d40a18e4905c2216c168900f0bb50476129805307b2014412a8e00821b094c142805381e6094c12c805306c6014c1a3831b01e60854129803506ee02c420880c3021a0c1c21081ab040e064c321866509c2100c3648251078a0e941d3811d0c1e0bc42ef43c58046004c0fe833a821b0c1c01a84210356064c321853309c2100c342835f1ad9014e129821501e6096418d84b509c212bc2f18035009e02cc02986410c5604345c48d8d01860f143438e3a821b12d427085e304b200d4028804f1b1237dc061805101661dbc25780530c8218ac3638e0d041218a41e783b30f3e04341d18e128d8f013c0288d890d0f1a1c12880ec8d0f0b7414344b584b21dbc25a82dd17e212c41b080511c2e390c73b820701661b1c0c944b5896a01441b08e171c8639a410380b310a912d602783611b2d0c6e12983fb04a608540708347063612d4752825b890e096a25ac25301e60c6c2f187bf0b6a10dc28b8377096a12dc343860f05d207cc1508ea10f0a1e4c2ed879f0bea) (ReplayFast.packedGroup 6 0x1c0e5bb8702947b10dc51e8414973b17342d9817f89a205fa2b4c5bb0ad12e662ae853c972f0fc426887289677157459d4a3d81c228f25c8c0fd02492e3e22387488bd711342f54b89898e17142ad8501831a14025c2c8b10a752e0e0928127008603a25bfc52112f50dbe1b783a8862f0fc418b44af8b6a12ba4c9c2250446264a0c3c52d030d2dde1e384f696cf088c2c24b6587e216ca5b0c55d11252d7e112873292c7089c4b14b5b96462d66023812896ab17e42724b4f844a16125a4c33109d12cee2ad8b3e966b0f1c1c34a3b8be213ea51bc55d044a224a079c4cb01e528ce0be89b293ff132c274473b8b7e1cec09149f593ea15442a489fe93eb2c142a589f48d0f28cc51b8a3b06e61a1a591c125025202ec0434b1f87c63a2a57fc019005e0cea42bc5f30be22cba391c5f110ad1c6639186150492165c2c9871888cb0f8c23249d993b2175a57ec5f30be22c7a308c5c30c35020624485530102184256bcb23087e2bca12ac54704a92b3611181e2950f08f42df825c94cb299456b4a6784420b32532c43f159929764a9892f0872251252bca57087610fc4934a57925210f449f43ab80ce01b41d5479b80221e6a528c5bb0b7e16f45434a4f8b6a13ea523c4c70ab614f24b7c51f0a4225ba256c5b509591b5e048809902ae1b5a51fc067075d28f62dc8eac8e0713dc38184349473049409480bb02ad284e2f985f116711c8e3a7872293ef157430c444f86e6113a40dc547103526762a3854f140d20ce2a388328fc3151c3f049798a9e274a470cb1707aa2bea3b6c76d0c3522660be82489127275c30e4875890e1f7e1f387de8d2f154c34b485b9d56061242bc5ef0be62cea42ac17d0ee91d762df875c8f0b17cc3c2483b89f61b3416948338a9e284a40dc54f14291ff62a788e08fcf0c341c547e18a9a153c4fb424b849616342cb8b768fbf111c20944d38b9e134c2d9424b8b6a092a3e9c5b50e311c7e2da871e8da710dc36944ab89563b1a125c75d08ea164c1254113816a044a3e6c47907d2013402484188f7716e427d46398c72175a3bfc6150efd1e360cd85108f0b0f8c283477f8b2609222bdc57b0e851cf627684e7066e1cf23bdc3ef10091de62e88b488a0f16dc28347518ea23a0a3bbc44b09711dd611e82488ee700444184763847a1d8a3b8c21903f51dbe76b85d48ec705e412445338a6610023aec5b90e311d4611e8bd68e5f132c394c5cd0b651c8600888708e3b004442b471b89f213b238bc5b50b72207a381c0a101f51bfe01581d28d8f028436346f58c3e183a376c59d0e5d17a62e182ab0c3516262e6851488d317d42dc8b34873f0e7c2c385890a8222c4234439f8eaa17a437f839e8d930c5418684e482eb05d40b384e68d8f074c017830a8d0f28dc3438a3a85c316f417083c48ce716ec21d87030ce51a2628c86890c6718cc3b446c3887610f457b46a38a3e175234bc32d101d18362f7860c8d1f1d142eb46878d0e28fa237c4fb08ea1d14761846f0bad1a1629384cb0d090ffe29383fe8d1317045cc4687889e28e2342c5c70a151a0e2b18b248ce70f8c3f341ef87e616ca0c8c19103dd19ae1f187150dea0ff2333c3f301ee1d6a010c02103a508be11782028cc71c74764845a8cc3156c59345698ec63b1a2a1c4c70ad2150a32dc32d09d519562ae865a8c9f0cdc326c18309d518ce7fc861c86cf11241b3424b9d86092a318c5b50b6e28f2316c56314ad184619b83ae8c1b13ec3a2861c8bd317c43a845df8bde13ec3a288188b3717bc2c0c5bb101115be3a085470e5114fe38d87408a67166c12544b58bea1c82257c5ef0b761c62256d0010bb512562f785f114a111862418b4e80170824005445f8b8625e20e7c0b3039d0e0e059838288bb02bc0a34451807a1a5a227c55d107510862a38610882302b436140eb81d618b2202c0330cd5100e2da866687a311fc2274141827205021e7c48917bd0f162a387d2874f0aac32c40d981b21bb21d2c0a70cc10d2e030806517c62f840318bd512922f4c5338be90b4e167c1a540238042074c00f809d1dc23ba402782af02c2031c1bb80230bee027c18580cf0776291c0288375040e022c7cb8fa11f5e0b1a1d0c61f0f19003e27e800e873f16642344363888a1b4a1abc06100c61c721a5c4fd0a2a1eda18dc2e906361eea127c0e1049d0d167fc85d6867b055443e431b8a8a0c6c0328063067a1d042aa8802867b15142f885b90e510c6e2f885b900ca018c29f805f00c63a3c2bf81e4860f11442f442e985d215543fa82230f990ba640d85550fea1514032805f00c6079434d859d0e82209a004c009067d0b8638d8ec685ab16c413d42d1879215e2007c00f0c610afe1e58287827e1282142c15f16a909667308e650a6e38a212ac54f13fd094e1a883fa845b08b457f855b160108b62b1855d15f908562e784cb0a1507f628c8521133906460c8866283df06443278d4683230d44183416f806605ba0c7c3e9086505fe269803082db05b40e8416f814e1a220a0c3c70ce5047606c8f0a821b006c1868b7e81e7173428540cb8b42169c2d6805382de0672020c7af08762f1c3df4011808200440298351009e0d346674041809e0044157811d00a60d1c079804101960d4465d825502fe2f2c0a08ea48197014c1a8814300820044029821501c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d6154806b044a07d471e8897091a222a083c06700d6041c2aa829d03fd143e048801d0132026c40a85750a1d222644a88a1114e2224227887898df026c2bb8027033e01b4681806b18de342427888a098df33ec29b8d0898db0f9c221843098d70a446954c699a8613cc680473d8aa61cf2633c55309c9195e10080210cad31962fb8ab88c9b155419c864c98c70ccc1e74c618be2151c3e9495392a60f5c49d4ab58b7e2ad43ba42b7856e0b9225ec15509791b567a086d48db702b417283950db530ce0598c3298bf10ec4a74c5d847e070414d45018b8a140212bce091b22095c72649d9898e156c28c89d898b706f43b84c578bea3a6a36cc2a10db13146628874897df17cc23a463d8aaa139a2f0c4850666104a12ecbef0061063615885bf0a3a063431e861c831b063412e44ff8bc213fc67b45e18bc206ac0d38dd88bc3370c0d88dfa800b38646fb80051ab10b7e2f082de98ab02c410281be8c33123430c4c0198020c34045473b88761cea629c76508fe110c628c04b0825313e1588241052931362df87f6989316dc2dc88ec8787154c27643979c9213d46fe400f8786003a180c03906020e5c1908057814e015a1cfc5f1073d106e242841a988f16dc27d4c45988a384c2788e1a988b13d42798e70902b20540514c438aaa221261ac29f024d307e18183bb0681302601980548f731ee40a5429784820a5a5f6c04d065200c25b7c61f09852cd6317857688670c541c6843309d212e61868b348937126c25c4ad18c3e307a2f5c5c90bd526962688510862b16b4219838d062a2cd21c2c3c70709236646e843b11b11ba62b1851916dd1a664b382a3186918362da860c89fb157460482f90432224a22acea908550efe0268aae86f7187c22a85e484232f4c568420b89fa13cc72e40778a8e15344d240078776019479a8f9300ed001629b820b077e0e5410881d9000e00141bd81c70d321ba20fcc06b00ce07e43e542e587762fb216cc2e505b2183a61fcc3f0d99063e23c818e988317244304c3f8d5230e2425c5f50be2212a61cc23f052d0976120825c8f733ecc02a44a1813e02742228a1b09420cbc18944ab887612aa38bc5c90f7e17343da85c90e2e14643e2860d0a8e1ee25d5c445175530de2d785a104f52f7e265805117bd30d610c82f48efb15543be84ea98632a040e94383876a0e0a60fc5c91861130604284c0867b188c19e464f8aae193a3a3c5530e8d114605584508f9311dc3e44bd588fa2f52564c555183d22962f78ac8862711e4452410d86260432619c35b20710c261c183511d6203bc0068003061130c622585e49643089c74d4af180960cea361c6c315e210fc5904b1b8a8e153458d4c2f83a60802616c48d0cb108be03c822e985701a4036838c984f03dc2184c2581ee09ea5f7cb4117dd09e62d882789847133419484e4801702ac0054c2189da139c266833a8f671ecc21f879c95cb11f457246f3853e055437943ed87d20fb476f4c1f899e0604273417582ea074a096c12d1dbd305e1228ede95cb2ccc1c4803095172a2c5724b658ba22d9260acde91a8e069c70e4c1383823a4a0f1c1c103c51f2624c8736851f07143e4828e959317d42f88ac8957b17cc2fa8abc87d70ca41f58418982306f40fb41ef8b9a07ba5fbc13117ee055a557c06d155d302e2fb8c0a981f303c7118d6103ba375a607cc0f03ae07846ae4c0f9aa607646e54a61838a022c53082b8981b02441184c0b9682221a5eac10b17a9221e1f788868b17183c2c5812698130a8c20147c99e221f240ec808c826f04dc76f470780561c1a603c023024e04ac0348c0301a63d84025808b155f0c340184a9b95362a7c21e8aae953710ec54d45df8b6a177a602c38b099a0c342754513872a144a530cf1114c1300e017802b0bee3b7c79080a118032d5c04546318b7218c2565cb3508552a2e56582a515150e2623e83f702160e245ffcb3507190e2623e838908660e1c0858eae97fb04242194a6d8b9e2d042d94a5f94be29b25fdc2a914a92e2e0be866295b32b646778b8b1b752a6e21f8a9a97f305f422d442d827e10b25fbc09505852fc6131843097df17440f749e993da10ec4f44b4184862d025ebc05117ad280613185b293e327c4506843914012fae212841f0b652f6e1f7838895b32b645f54b41848a00c2595ce311cd60a446d24b038b6e116c2a486aa95c30a340824a9597b628e2536ca95056229b256cc1b1034a33fa56bcd2715a338dc0d58e088cef17441f982450b6510562438e810062039420a42bf96062fbc56b413d857e128409e8676959f02145bc44b58b7212d2532ca6515a22b6421c8ae094cb299421e843b159d2c0e5818b2b08722d025f7c43d08762bea5f5cdf5171634425f4c04b01d1297e15582a914bd2f9607c875a97c7120c37a4be181aa035c2d94bdf8a4e171c2884bd397a637d40d78d1097b704cc09244c1891213021c4c47d07112f66423861c97af013c04e82c304e92f561fb843297a706b40db8cfe97a315344044ae787b20f5c5734bcd844e1cca319c6330c312f2e46c843d11a9250e4a1843d125914362e6850c979310c435e842a82df07840b7436b88920daa5e3c5cf0a192f162f785f116512ee615582cc903315744eb8818976b122c25c4ba587ce28f2458c8b11d1528f611e8a3d0eb9) (ReplayFast.packedGroup 6 0x8e40d6425780a2013c12b463390ca2dec319868b0e3918ce0278a1b172a122c5d4863318812dee38e844916f5311e0d88d0496f71c740278a1b172a122c319886116b314b456846338b121a2442e458980a22dec2c485170c6514460258b5884a716bc2d285ab0b6205ec28841f584a607d46a04c4587b20f5c54c4bc3848208fc50c4b238aa60ccc2428bc2915b05e442840df81be2c8a229c52d065e114c2f286030c0a22b239fc5a10b46114c39f4c3f899e05942734b65872a0e9212ecb6504b90fd62fb85b307ee0fd401849b7807626da3bbc61f0eed040e263855b020527662de89d8838f057c10681c6981314b42f5435d895e0d743064c078a5208525fec3c9070d18a60308628908f211c2ea4bfb887a10ec4f64bd39cca082c7044b81970204825dec121025611f409b4b8197022b32453c063040a3df2450c8a711412e667d481ba878f04e41e38ee1005a2d5a2f0c5e10b5a1d1a167c0fd059d10e647488ef087223b25c8c4470fd92e261ec88ee88df16d42374aa384622a8a5c2c5bd0a3a175a5aac52917e50b3e61f82ce893b151c6234355893a0d525a8cac916a92d3e2d7887e960b151c5824b4b8b5e09145aa49c38a8e270a5a4c54711e52d1e2d285ab0b6230c25a2c3d516112d0e2a78b4e83eb0d3c0fa4ae38a8e2e620f1c54b03c52b5e0318c54893711dc24d40178056005a117c29f045d296e0d58a5a897b188c25e4349876a0d22268c5cd09a10a3e7a3828e95a7029c60440578066015a4d2c5cd13491d662228758959f0f9c6294acd826a3c1238cc59f0b4e14442b844738b6e11ca1e5c29d185d04f61e5813c871316e438c4017802e0e22545c601180d221e2fb888689a7090c2694305860a3fca533c5b50b72290a52fc0491da102a6054814685af0b5c171860e85ab168c16a43a98aa60cb41d44a5d833a29a426784e686c7121c1b145c78b8e20ac7788bf28c6715643194a4789963f342854a0d833205da500c6230906130a4ebc9d70bad27e62418ec493b703845c8494189961d1a25ec483097923662a784749163149c3c848ab8a9e2b3240cc5471031229e2ae8563168522865a2855b168d0eb623d855307020c9c1d6449f8b9a10c21a0c49f0681055e05f8156912f10c40688bc8912b146c5c4488b8096103c75d80e890ff014c13d487986e622c429d486d888e3b4a431c5bf10bf16d48014309876a0c22428c32d078520f615282b115a5010e0938043024920e60e087e4852b14f45a882948cf30f2433c48358dca13a219ac5b91d3506a60d48e1f1bda069c6a541a9835234240da8dc4837314843fb8227037103b619a80ec9047132c2948b48902b0a8409244d189a2142a148ce4d1c520a446d047f9941a0f5c4fc41dd98be25020ebc1dd1ac635540eb8d5e85eb180c30582f48fe704e476f47ed87ce17823f2c547148d1f6e2aa84ea8fab1aac42a47cb8382313a3cbc557159d1e362d785a104ed1e0e1d187e685f30a7c17c41dd8f0638940ee8dd88f0707840ec8dcc8e5302dc36246af808e2aba350c3a315251a2e226828c80b300e41ad80588d0b0d4402c415b834e056c01b86af00b1109607d841f084a280231ac459092115ce057805486930d24350442d827610b20cbc68b032d143e10486288a07018c1078f7c89ff1414281446394ce260c44c440794ae29721fdc43f127d0f6e52f8a8a86f72364471435581f21744217434188fa2ff2108c0a715c506b65e98ad6835306a40d78cf8815713fc10880ab035a13fc10880ab19d908c61558bfa842313fc0d981b5035233f20d6c1ad19d107d61a8840683870aa462b41bf87ce1ca208fc553023d058e197880f0c120d8a002c0050a421e0a08fc485066628fa083c32f06c5040e1b98549170a118a044c06700d6180c3038200803b155c74c40158a9e276a003c51706aa0fea002c0050122001c0818107002a08e45ba40158f0600740818091046206d40db806d00ce017400a806b004e06140448dcf1baa374c6a88dc7033a09941dd830306aa029c2778dd10682083c31a41078f0606d40db801d0b96040c048801500d6009c03485170c0e179c3cb82a1046206140448d9d1b8e09941488dd0803b040c141801c8113024400a802704620614055401d803a026404d8091102a040c28b82c5177a145c044809b01320244036806700d601a430186050c0e187c2ba816304720f6c0ff8211012208e43ed87f30faa07d43e541038a2e1e4408f87f907c102ae0d781b7036a36e2003c8510fda22ac2f88005036a151c2388822800b02ac013819d0206001c04d85170ae621fc2e5810706f600143f2852310d9041e04d8573106a009c0ce8005112a0f5c43c4005800a041c684400580d606fc0368c4500ce13cc2788004837f06fc27984f11be106fe71784f51be5041e27a8d42820702ac00380910a2e08e43c8887e8157001c28b8215013615d2003c5170a1e0f845a5800701320b1a003c06d00ce01740358069020e1a1441e88ab10c62b7c4288897054a334c6858c911a5a344c66381c3038202ac1dd80c7000e06fc1b98f5902051a1608385170d0a1e34445885e8f1b009c26585c70f191a1634288391117026c2bc8027033e222c6344839813615e44538839114215741558d308d0b026c2ba8684912f01ac0348d0d18d63352445c4f518dd)) (q (ReplayFast.packedGroup 6 0x1624268825d09c60daa12ec5cf0b121344407804d000a0c9417784cb0a2e00442e9825d051a199c564800f0d2e1ad41c5808b04ca20aa35ac4831109199e407804d0e6909762c484d1101e0134082880f000a09722c4c0050a2e2fcc4ff85fd09a2208c12ec32505de132c2e780050a2e09740cc882a81af035c5f444d18a3e22f2008c5210022085220cc51912e907f601781fc875313a427685ad1d7905362908519029a26e21bcc5550b11085628c88c683fb00b400d8ee50aaa1cf20c8c51f03f905b629089c2802300442e780050a2e20ac0cc836905aa291c3334011802205b428b84cb0c7a060c002855518460f9c564803101ee173c523875a82db004428b84cb0c7a060c2aa84e51592174c0028457080e13441bc83270d69004626585cf000a145c0b687071dca06441f3821509c601341d4845f187e004210ac0050a2e13942fe8609083106460b6817912de132c2e785d30a2e101c4158199030a01343c084e482db132c002851709ce27fc2fe816d065206fc12186ec82db145c4ff84cb09ce154c2e785d308ae101c10a882b03223bb40b682351526303c46a43d3927e249c1e989328f0315141c446ed89960ce4376477b88920db23b9c5171846001427285ad0b4e168420c476187ce110c1aa428f851e022a3a6c0e503e51cf6002851705aa1054272473b81ee09fa39ac5cf030a30fc41547218ba2309a38ec2ef111d14262d785a114ba09ea268c5cf06761d3422b89a509a214242154719950207ea38bc4770c1d053621d89a88213053414f847d0212010c0438c3486830fbc1a047119a3a06d46ee46fb8bee0fa42d9428f811e0a3a376c18d08bd1b9615082008a13142424f80f904de221c61446d9887a23a220cc5910831004638c80108d6f12643bd41df88b6260c0ef46b585de0972357c3f109411a2e57b83d715d519ce1448e628cb3110c4b446338542049e0428489024d0a5e1588e851f4e1964245829701fa063a17cc62302aa0be2152c155140108c61188a63046220f4546423195460a941188a748bf327ac23c85f88c5b014454e8a55143e0fa423c8a3c8bf301444e489eb07d228f21c8c5f9072a0e446b245f99ca60e6c6b44041808204a22f9cedf186917ae0e0855b0fca1bb45a1409d85420272066c0cd03f50fd611289d6801f003c1fa425d801e09722c8c00f14bd16260078b508a0f003c5a544ab801e20d20bfc00f02fd12860078b9c88cb003c35743bf801e0efa22fc00f14d9105600786e48753003c5f643a7801e2b921c9c00f155d0c7e0078c0a862b003c20a42ef801e2d02171c00f0e790b5600785f8859b003c5204193801e1c42051c00f014500c60078030831b003c7404141801e028439a412d859a06f410c87ce81d3141c2c887d2813f2a6c550409d8aae021410040938b7a217a028c5f10bde2c02027c47906290106096812a802306645e3400f8022003c31088f90f35008e17f831e802300443c04021847a038435b401f8c460a7c7c340118f360e9c38b80110f5e0d1c3df8bab003e1e8c3d4804109121e7c3e28673072612ba00fc47d002300441d384a080273ac41c140118026050c1d387af0f7e1e8c3e2801f09161234008878f0f520fbc049401f8b7612aa008c00f00a2013c24580110ba21d6c16e819280270e9c3d78347003e004c01080e90f7e1e8c3c7804100461f12049c04f086a17343c9818d0f69008e74187450d66003c14f804f024a03f423287a907de1e4c0c6845f0f6a122c37d4021801e0a7c009801f01d20e9c5c18717013e0274027809312da00840bc8edf07de1d6c218848b086e15d4603802305aa1efc28e85bd108e1e4a011c81f104a1a2440b4021801e0a7c095809d00a2013c00f8021004602ac17c851705463b7c1f7875b09161622011c0230d6900860078051009e008417782e304e90086301802103f5024e007829f0026007c074812b1706024c043809d009e007c76f83ef0eb605041d445898f7e2fd43e243a788921efc50d87c509161a241d387b4872f11e43b0400f872e003c3cd8bc105190e5e3cd8b59072d15a62aa86d88a57126443743a7809e286c5ca848b0b110e5e146800e85ab212c441887710922c0c44f42c5854202142ab820284570a842aa8be2801f1e6c00787a30456095e23f81068457003c3d184a10f35003e3c5879b068e003c31682570e2e1ebc3df8041058a122c11585bb0f8908ae76387431d0a08ac3e242c58b6e013c00884350fd21e3c1f787511d061ea40bc87450be61cec27d83190a8a13aa12bc44904ad08ae028804f0ad20e9c151822a84af014402787bf14362e5424587c50b121ed428c8bf505460aac115c2750f1d0046028804f05aa1d6a007cbd704ae0274162822b0c5a027c0498bdf047215dc39082ab0022003a12bc7730457024c11c862d013a014402782c50456095c295809f0aee024c11c8397106e1f442b18baf1c710e5e31682570a560274162809f0aee024c11c83470556003a115c83f0fde089c3c4400f80a238cc7278e491a3a37f4113821f0456003a12bc5eb013a0b14316801100a220c443882ab17be095c1cb886a8c5b1c74319862d18122182316c68b10ba18cc0498051009e1f5c11c8b8515b21d143a181791daa3a14405882d04ea0a8c316886490171dd4405468b8a5218cc04980510fae) (ReplayFast.packedGroup 6 0x21da47cc32709f122b655f857b15811a2e022868a913f2ac4559857b14b1220e1f18738846312b4118885e8e6716d4399457b989a15ec44a487993120f5c4c248778446275a438c54f0a9a2582424c54f16bd186e2ad861a908f211c4244685806e1a12107c20f041a383a437c0930c1a25621b7c5bd12b10b861b782e0846316f42df82308d07010404380951dbd1986330855d0d0521ae2fb8b8c801f006c017806d001e13da330c661165118fe2f7863e90d3153c501484b962a212a38bc5f70e2d21960ed8fa3050e10d22d8c5b108690e460368067072221a241ec5ff0bee17f40458c0110790f361e680a288ab2f2401684548e071c0c016838a8d5f15c40d445379cf214dc71841ef83de1abc018486185ba022a42ec4130c1213aa425caed07ae2be2424c92507ae24a2423c3d907aa24d241fc83f19fd13c627884f309ea397a278ce0109e2382a41fc3511c0106ae41f8bad19ea06ac6eb483f9bf2311c6e0483d875e13da29bc5371cf507d62ef89ae800f001c0fa4359907a0d841ac8d1e907b349c1ad8e56905b20b45e7483786be0d346904835934e0dcc4da48318382186a416cbbf173d20ae72f8e0b09ea3992412c19d04f5207e17d82f712fe0b1a40bc4490d6d202e2fb847d1121143620a871c872f0ce40738396871b047c199850c831f0fa40c7830d07191fbe2de85bb08fd1fa62dd88f68fcb30c404e47d7858a1f3c37fc3cf0f2e059c37f83be8fa7153453b47d18a9e217a3e5c06b00ce2d3218ec31d00a11f160358067040117e629485f88f6b14bc56444f98aa613e41e145e9856219520c7c3e917fe063a2bec7b512061ed400c85bf123e175c3a1874f1d0a189c4ae85e9177215f430647b580321ed42a387bf8c1a24123dac0190be2151c43147af91da10ec47747a98b6a1e8e2a38a3a8f3f132c0df479b89c20f3a3c9d02105891e3e31285688eeb039c07284148ee70f3c1c987968ec702b44db451d8a8e27620a4c0b702910c2605783088817151c28e42e38d320b8a079c52901e50646294819081af102c06b473f8a5a1cfa00bc02d002d1bb62ff8a8a8d3313343b946018c0217f4617462d8b722cda30dc5f116790436016810c8b8f149c2e3450f8a9221e205ac0b50a1d147628e860c88e317d4238453393e227a45fd843f13f9106648b843d12250ea62d9831108162bc2129c43d128d066e2fb8b330f1d058e45284ac829b157439887670d32161206fc15509061bcc0698c34813f18242fe85b317c2037a00cc6ed0a32148400c801112fa004400c809f0d2e23f4008801907ae240200cc019013e058c0a640198a4214cc00c4109812a042200cc09f029a1a5c28b85190a421d8c3768011000a16d43aa859d07520644079861b04a615640cd8019005630fc2fe84a107de18b44d189651376262460989b08753148404f85190ec627920a6c517013e146429087630dda00444df85f108320ea40a647638a8e26fc34b80768ddb027c28b877a829b16fc04f8517029a1d8c3a888ad0dd91d8e0a687d28e9b121c083413f827e0b1a355c10b0f911a2e0f8898a8c5b10ec1eb89a087530cbc4be89bf0be216d4298875d047a185421b83a90491186e56485f9833606422a2c24116a514ce2fa85f1131914362d6874d082913461f18b6c88ff2c9c21d8b3e84632a0c21d8a7a83231734415409f813e06420b6c33309a1027e118896f0a2e132c31e8179013e151428f8051002216d423f87750c2a14c40b685170462132c31e817912de1dd43538e850a3e16fc04f864d159200140c680110ba6241c14482b1020a186c2ac850c88ff01445398a1714e229542a48470846314cc28f809f002217e423f879300a216d41f382310c5a28f435588f30aba28c2316c05113a2005453145338a3e1e4c02885f90c4614cc2df87d3086e16d428f879300a21d54742809f08fe18b44798a31176a27da316c09f0a3e01443c98ba48bf3147c28b809f0a8a14cc2fc8afb07ae2bba2fcc51f0a2e027c2a287930c5a17e44f389ef089e27b2316c51f00a2145c04f80110a8a16d43c987551f4e1a2c3e58a9f1532113c31645338a3e14ca355c0510b6a1d5451e8e85144617a4518454589961622286c5cd02f61432003c007069e0d6469944af88860a9204fc4cb013e145c4b7851f00a218f40bc80110b6a14844bd899f17621dd204fc09f0a3e14844cd409f895e027c28f8793002201442da84fb0d9a23ec5e58913044a2ee449840e98f3603a204fc4af087a1e4c28b85330a8a25bc3b1809e8a8b10f402885b50d5514ce0088b7e813f27fc5f985450c0618242a98319053e10f402884370b6a14c423a86150c2e1be429980e116b603f44fc89e90ba61b0c62e809e8f27151c2a789ee895f1e7c0bc80110a3e1e4c3d188f31462152c25747a382f200443a88b7e8f3f145c4ff8bf30a8a147c18c805101d11e6e2ca83fc8f2727443a889c88f1f0fbc250478b86520c523c4c5f50be227723c0c2a111211dce1938c668e7b15345824735808a012409544198a421062376c519042912ae07280e709551ad61f987208ccf0ca437645898666319a1d4c1790751134624385170aa62c8c1e180e50ee50e9e44384cf074d126e24186231d810dae2a3854f142108562a3854d1631004629080110429097622486e109360e1a008c0110a2e))) (q (q (ReplayFast.packedGroup 6 0x1c6c19483390bee005c5b183e91312117c28440878ba606940bb800b0212063405e8a93010e039c12d418d92fe2ecc0c68273159a0fb460b84930ef2174443f4273890e30d40a88234831b121c14f82ed186a04ac0728ede82132b141cb82db06521c6c4c88ac51766042416d83e90652005c1cb8415090e0c5c0c685cf0e36180c1f585f71e220a7c15c83a7021e11ac17b827308690e9e61a82cd0e6d0b6e1cb82bd85de0e9a15cc017072e10541f485f7090e0bb41738c350956063420985cf09b2117c21281ef08d60c5a130c08b05b604120d2c5d3126a155438d8ebb108e155414f848302aa126c38b86ed0f06022c7908b828317155414e820100d6132c3ed85cf0c9a0ca417783cb12921bec602808f150210240d24177801614ac26585cf053e24d42aa81fb04061f6c5ba807f0b320ca44a482ef0df61f9c0898177020a223a0bbc2f105ba022c2b4411389de223c0e282b9019e062c1ba80650766044a021c3390652173c26582ef0df61f9c53086671e22136200fc487053e173c265801f02aa1eb417c8261057a0994788857b0bfa05dc3bc83ed0085166657f81d28af7188c3078717097f3014530441d897e107426144d9848628320f7c5b103dd12ae2fe83290672136438e4269853e121c311801f0f5a0be4130826904ca3c4429784af0af606342d684ab03e515ee2fe833909b205da295c5d3126a155414e837b03f51426297863c8a031f840b144af89ce169c30743fd980a022a1cec52f0e36011c610437b8a5e0dce56481d285af142427340df82aa120c06f85f2852f03dc29541a585ae0b9c13b408985120412005c00b00321f4c3df40778a8e207a005c8a5001616fc00c807710bd0086326878a801716fc00c896900160dcc14b837b0042155460285d70e861ac4380856901120f4c19788710b7e1c8c4044021886e121c2df87e1034a00843ab41a58b7e16d43fb87451ff23b5442a81a5087e23521bdc2970b7e00642ea87431d0a1c8c1bd83d710121c8c2df854712f62c744b78b0c86f725a40058373052e00641bd8555180a16fc2ea87430d621c042b4808907a60cbc1ce85550afa0a7c2e981fb129225821e9c4870fb61dd43be4297801625a42df8019052e10dc01087e2852f002c5b18397002e10541f485f706e615f414f89690b7e00642e985d50e860dec2aa85690fb618f419783290a5e00c41e983d7130a0a5c1ec8aee87a716fc2e68a8903f60e7610c839d162e2a9c2f48b12873b15344eb88e107aa157457b437b8fc21dbc3c4881286e715f4257800a834b2fbc502400b92d208f42df837b0aaa197c2be8c05034a1fdc3a287430d621c0424d800b0fb6131426583d30b7e16d421d885711061662005c65f0b7e0f4c0d2843b087a0c6432f857d06f615544b48c050b7e1fdc3a186b10e02126c3a287250d66191400c85d307fa2d5436182bf10e22bd457483730aba100c449839d163e002c3a043fd8afa0dec2aa89690cbe30142df87f70e861ac4380849b034a10ec48041a586f606943ed84cb098a00642df85d50e9617643a287250cbe1554150872307fa1cf42808661037a1dc44eb43fd803216fc2ea87450b6a25a411e837b034a1f6c26287390996197c1f183fd161a15ec5854599965e15ec59643d38e7a2bf440441a58632197c2be837b0aaa25a460280190b7e17543a186b10e02126c39183d317e62b242b8819f0b321cf433089d71bda069470f45998b7e17543a585d90e8a1bdc09183fd1616225458643fd8b7e2f421e9c0190aaa0ff439e859916aa0f4a2ccc5d30a5e15c4330836513ae35240d88dea87fb0c6400c85d50e8a1c9437b855505420ff409185990eba2c34588881918b62b8a3aec72317a11c0604582a3150e04147db87010389197e1bd8555054225a42df80190b6a11f440585d70e8a3fe476a86a90eba15f4452881d12fa227c7f680e1102a03f432f84750a8e260a44fca9b16aa22b421d889e93131554267841500fe0f2a4c2caab154e15ec1ec8aa916aa2a624bec96900320dec23e82a1101615542be881d114a16fc2eb87450d522dc4070881501fa25f432f880918c2260e2a68b1c92fb22944bdc80918c2207e2a68aaa903b0a8417981fb12920bcc1788ad88ebb11f42fb8555110a15f21bdc9690b7e207440f85d312d20dec3f087890eb9207e2be81550c460a7c2e98289103d25e621b82a492eb0cbc4b2496f856230b22cac59509591f4e2a387d292d323cc2a380190b7e125442f49658a5227fa46bc3d711ad25861448ad88edf16fc3b7885492ab183446649358fc200640b148718a8e1534575843f1625177e2a3854d127107d62da84fb0bbe17c458e40e990e203a40fa43458b1a0d1248fc3fd13ea177c48f492788762552066ca97019914f62e885b30862099c04545018cc21cf429e8a7d164a14044d549258a9a2c8248fcb0707aa2bca28ec9590a3a257248bc52906d9241622482a489d315ec4ea43a98a5e097c1d4425384a624c20c6c52f09d1026619c8329111e143426a8099181a063238bc6230e2d0976311825c9147151c4bc47fd8a8e1ff2236c46d0f2d024e04984ac831b01ac048809b11460014033818c8127024c0ee417782ee16ca0fcc06b00ce02445ae418d83ae02ac0fc417782ee0632481c94b06e624ea480c951129e15ec48048778a9e) (ReplayFast.packedGroup 6 0x153c5b344038a621dfc42f43f582f213e21f6c7470b1205e428b8bd8852b0ac414a41cb8442072a1e9c22303950f3629088768797006430641e38a8e00645b041cb82fa078c0e58bf88787060c0c0803087830c7c07d405b815e016a188c0d1062216421d7c5270c79066e00c819a8753089c0ef43a78aa6196a1cec62306390e5e47181c1121d0e4600c85d686f7230421d88c486df18ac7a083c114de03ba1a2c223044e234a18ec5531d190c5619983c2862722cc11288ba860f0a8c04542e78ae20722161c2c305a90b6e2d685a7099a035a16bcac90062060c17140d78ba20bbc06b80308587067410142bd8aaa060c19c871a85731554267818109d5080e2e8820284f30ccc1e9427796ee2012139c4430fd908be2e5822e84df0fa42fb87cd10b509a62a78ac316cd08e624485530b1508de2db85b90d0d08be30f8306845b2cec4a84203848a30920fcc0f9026609e43ad41f5890e039c28881f283d7158c31f41998ba205fc0cc81ee83bb1b5401141ab80d6019c0ff41a5924e251a0c7cbe9075d062e535879682833fb44ed8c38823b2e9c08e8124827304e40a04175887e12b20adc86314fd04ee2da86cd0d9e0d1427d412b8bde11d2091c6d911d903d622186b681d311e40c7407f8e7e114a03cc54709f9010e1218506803f0a7c435400b8ba6002c00f807f008601e4265864d0fb60ca40fc82ef15c21e7a03cc07f0996010c3ed855516aa007c1508aff185e16640fd80790471021e150880a808701fc04389750085027e41683908087007c00c800b00fe021c3f08935086e027c391823307ce010c3d9876501c218342378828813f17dc5b183e90626134c333408780fe021c2948965003e174c00c8233051a378c71b81a50ba60a3418c85290bb61d1437b8d27036203a2043c01f00321f840c587e1010e176c3a286f70b2a247a04cc54d13f501fe04c82a10aaa007c00585d3013e1f6c0fc85a1099e04ec07b81d3082a01fc100409f81320a8400f800b013e0cc419281f905de08bc21b85d30355026604f874d01320ae206bc0f710fd027e04c801f0ba6189404f80d70ba6002c04c809f090e006449a84370da61ecc3a485d106720ca4072812a81af121c2aa82a10a5e12ba04fc5d30132007c00c8625013e0a8440580f50bb61d1437b80d681eb174c15f88710c19035e3918555095a08542de80d706321c6a06bc73d024631842a68b0c813f1f8445284ad0ba614cc532809f0fde0fd204cc48301ae041c2e9800b01ae007c00c809903f20f4c19c83e70eca110c390815a8133174c00580d7003e00642e886590ec21d9456784430d6e1f9c07280f502b60244161823718da022c04c826304de20dc56c87dc82b70ca42e8812b85de10541d440f58ba600640ba40d78906007c00585d3025603d421b815b05421e9c06b832506620bbc0d5c5d10aaa03341468277085a0b0a0adc0190fc2229443740f5803e002c2e9893501ea035e3ed84cf051a035a07ac9350542007c2e9812b0906002c19887a702b618f420a863d0b421554146813b019a1e3407a82c282b715540ea834706ca0a346f08d2502b60334702412b80322294095894304a6151c0cdc5bb10bd04ae00580190ba614042aa871b0aaa04ac15084831d762fa41ce804082570a842aa84830d6e1b8440584b70e36222c417812a8317250c20c8253146e2f2a0bac52f051a398a09dc28d04d1035e0ce85d104d21e3409d82c2810f12b42c68086813f198421e822c810f17543a2871f03ea0c745e2401f8016007c04384cb12ca14a44118b550c7a18242fe8325065e173c265829f0f4e117c17780d7013e2d6c0cd8682810f007c3a68086812716b43ba81f2810f007c00c8093010e086415e8555054a126c2d3818a810f024c10182a30aaa0a7c00f801903f6021c0de8a9702ea0d9415281ab03ba07ac201851c835700642ed81ab0e8a1aa443c81f711e619544bb42038126155413982030432006415ec22f0fde07740f585df13ad08be00c88a5045d09ce14f849b0e2e0ff2117c5df0959080e00f80930aaa0a7c0fd8b75040601fc54b800b0ae2155411785d1057a1f6c19282730fce0bbc13f80f9011616cc21383cc857b17442d7873b1311024e00f80190fc2229448280928573229400c87e1012509ce1988325057909a62d685a7169d09862eb825b8c3a0dba043c555053a021c0fd41eb8ac6156c4ae418d803222940c641a5886e245a0c6c5df10dd062e3ed83650c79021e3ed84cf03a5007e04384370016174c00f829f054a06942aa871b080e0ce4194818b00ce07ac18a802b0319069604384370ba60a9400580191e22295c24387b30da617443a48339065203941778315082a13641d441778a8e2d82089c3e70e42042619c83290a19007e04384370016174c084829f090e007c2aa81fb040601ac4a4807f07a60ca418a82ef099e1d244438119180a044c1bd401f890e021c21b800b0ba6007c3d986d30ba21d2419c832901ca0bbc20a850d0df617f425f401f803e09a2021c4cb00862172084c0870032174c203843705f212f4151848b17ea094a043c29f02ee002c00c85d3034a121c04385550e360ce41948109180a062c03381eb05de063407b825b04c21e7a12dc52f04be0b9c16b418d931200c431e84d90a5d062e2aa8201031614bc0ba41098aaa)) (q (ReplayFast.packedGroup 6 0xe61a4803f07360772011c4450046111c03e4023881e37fc06a83f919fe00e461986430a6a008c700407d881e37fc21b80e1073233fc1ad88e9049624ba03ac35306060eec1598ad280e3380417283431c0619e427840598792086a025ccff00660c347018e01107e1b6a00ec04b1e660072017c10d1c061b6c700400980da380460e842b0b2200bc1c784b8800301646ab8cff017a37d40008e0700ea36a42538071076e002441f80a5012a02446f7807d03da2b6402d86410c8e14e406e814b1b3e087c3144091894e0edc56b88a70a723ec40a5822700b501f603e800880b3000470380751b52129c02c40758012025c04a8193017e355c6fa807503aa07646f7807d82e6074203ac07d0ca2025404b81931aae33fc0198071014a1b745b280751bfe380c1c7866c80fb025404b8193026e355a038c4590002049c052883f0002381c1db807d1aae02446d48cff017e37d424880330e1e1c347d88f9300ae088c03840918002381c1db80a5094e12442b68681028d01f60008e07076e002404a80bd017637d46d484a700fa02446fe82cb029219ec38584908123036c13680fa80fb000470380bb1b52129c41f80a51b0e051c33d836f1c01000600080379bfe33fc619864100073d041a48e00800300dc00080031c0a33fc0558da9096205445fb40038002002467f80030122361a001c09d1b5212a4151883f014a306460d80030ce22664758856b0cfa191c1ef814b124a016a001c09d1b5220fc05280f101de094400182c1059201f204ec83f012e02540c98d5715a61904315809d1b0e3cbc6cf815109910276004809184da036c35e4001812e02446fe80011aae02746d482cd1bea082467f80331bea017c41f80a50142062204ecdfd19fe00046ab883f006602ac70284a90ae6191c29c845c800320fc05280bd017633fc6fa8da9059602ac70281cf00fa000404e40ab8302380203ec4a90f7100260048037876a3802004c07d1aae054c6ff80470156381467f80bb1b5212a405e8df5001220fc0528c1d006e15cc325857f0b0615ac7058e0907be1a7c1c7830f09fd00de0a98dff00fa355c05d8da919fe00240488c1d006a00dc6b98dbb1c020c246c38429084e0c4204ec0b5013901f60c58091012e00240a78da9059a37d467f883f00fa08420c7c3b31c05062e1c781e10011053e67f80330156381441f84a90ae6191c29c80a88157062c6ab8e010012025c0488cff031e36a41668df503ee053c01780ab1b5220fc17f820500ae09e411c865084f3024404b82cd1bea088c1d242399eee0d22102c033064100be6fa8dbb005e1b2c22841f7871e00240c58d5703c30e54701839b097237fa0c7c18119fd062e0048e0119fe02ec6d4818188460c246c3415399fe380441f80a5007201543208f41069100260048127824e38020a7c5831c11049e70383d7012a025c2538da90326355c05f8df500fa025404b84a71b52064c6ab8cff017e37d441f83a50ca23ddc7d88127005e0d24055c4e11bfd01f60ea81e10155002670380091aae016667f83b7107e029404b800f0de21c3c1ef838f072a0e6c7018dff0c6a19b2007c83f1f622b4a004ce011c0e00247038e03060602f46fa83b7107e02940078def1e76229a007ce03017a003c510802f99fe2b643428dba801f0c0c1db883f0565002605e8df5076e20fc05280090c82192c7a0856b005e0f7c2bf82fd071e2ff47054009817a37d41db883f014a025c00483df0b0615fc1c78e091c162a445fe82d10a0a003a017c83f076e0cfa004c0bb1b520edc41f86f10dde3ddc01780090e5100be05e8df5012e08146f78059070e00bc0e94059817a37d41028def19fe01f41d181cd1bfe2b6402c41379f6233fc41f8ad2824f296c02b410b86be33fa06ac35b19fd02c62bf8df4815707646dd81cd1bdd028652d84e115b1027633d80b10952089c0a5402d83522cd4055401d85de09f200dc2a1010a006c4b6812701a600b400e8087047204dc050883c805b006c4b682a1024e034c016809d18c61c4a016c02d0bf6006c4b682a1024e034c034808501aa0f0c19383ad09822da436380dc81ab006c4b682a1024e034c0c582c501aa0a8400d8127005a17ec2368c30805b17ec00d896d0542049c06980690b4616942d0864f005a0b8c3ed85dd065a128429740d597ce3b7a016c6ff0b42193c00d896d0542049c069809d03021dca00dc0d5005e00b400d877281ab02142aa8b7901aa12241d5810b031618bc3eb410b82a6053c15085550dfa21ac2598bd50786195a06ac18b16e6021406a8625003a2fdc41e40d58f2e063c34c84890f42042c0c58b7306162d5c06a418f83161e6c3c9410b83160f0c3c940d58316021424482a102160fdc5ea8129026603542e483cf02ae16cc26d82c48317062c3cd81f7091202141628279059e25b4150812701a602142448555031d0b3e150855505d616a42cf85a70b561804601846b00562fa4094418b831607de036879683171a6415082d7031625b40698126831712242aa83730f9e0bac17982ed0316167c2d3825f0392179c285842c825b0b3c0708fed0d4e3b547d386cd025a07da167c489010a0a844b6812902860b3a237c17d115502be057869288d713ac2fe85b2870b11ac1c2445380c61ae2216c0191141109639a81848833174c47c800a8813) (ReplayFast.packedGroup 6 0x256a01fc5c10ed900f604d85788077154423a403989e22f4a006c89d0b0e003201bc5890666047c04940358b721f52019c2250382152c2f885b500321ccc3aa85311d22217c09d855f0ac23e9c2ce86130b1e164c31b854103ca0a6c01e8512805f0884155876c803b151c2a78a0a80271cc4204400d8a9607041208294801300740c88003000200d4004801112ae13d4009802f001a359a017c009003a000400181910022255c27a81af1a41004e00e8203002600bc00481fd07860732006c01d0322002400880030002255c27a8d21001200740008003032200444ab84f304a20d1c01985711c55002601a801d000209441a38d27001a00246b580331c5100d6082801d002600bc10185d1008a10541bc8ee505de00dc13d4009801a349c00e8191002600bc0008251068e059c51082c31ad6395c02b81e90602190471b8e611e9e081c0ca82d10011003601a8105002600340b58169006f2fac1b6400d805e00741018191002600340c182db06f1003600e8191006a00040d68c59020a004c0bc8003030a08cc5d98045009215dc3ac86f3053e2e0417980c90012003201ac01d035a004c01782030ba230dc13d827506f2090c02186d10c12182c21240338d1a015a017c06b000a01b401782590f7900be04d801d032215da00ec013068e059400e84ef0bf20944017806900d6019c03680051ad6349c7148e611cba36840538c1f07761b7c7bb8eb10d76364413885031c9900be00e84cb002605942fc81050cee0b541b4401d94d2004e428800b0006004c00e84ed0c12041c4d685b7138200cc4ab855b098e00bc4b58b1b1062263a00ec00310a2002c00989c10066255c2ad84c7005e25ac00e8331065e0c944d6803507de002c4e0801708fa1054219831f01fa26042a2898e806b269c18c89c10ab6131c4b589b5006a20d41f181030a1e01bc1e2848b01fa1c9c39586f90c4e10041eb80e1137a048419e81430c6e265a019c00310a2002c00989c1134e00742e6896510462d542658191064a17f401983ef136a2714227877b1379004e009896510a2000c005801d0b9a208c265819101e60c945aa85fd00660fcc0178a470aea3ed41b68bb3083e0664163803707b60a2c3888e4c806f0a2417a403388be05ea009c8510016000c00985f707de22842b881a903421744029401390a2002c00188a1002615c4019401390a2002c0018a1312ae00bc00e897f176615dc0d481c903422e8c52e85d1017e180c3048053020e107411b851b002500ce01980371a9606c46f64037836e06cc67c40339c8a346c0da8dda805f000c428800b003a2b245c3863d06320cbc16a84c50996255c0ce803300de005c0178035963627044d388350ab61bac29d40338aaa2b24150863d0996067400584c5163608040de802f135a16dc4e0861b12ad00be45086ae803b01ac033801d00471554372401d800a019c0358ac503ae2002009c7e1092e17b43fc8269138220d41e2400d8c621f844ab801909f61d1430e8a4d08fe0e22004c20b1055000e226836c800338040008e03001235cc67f883f006a02cc0064001800237fc0018641006d000e00080031bfd000600080131aad003615b8054800320fc67f8023006601340048d73001a03146cf80690186361c06080ad0076000400e8ad3071e0e547d88e03061a0e4c1c281671c0e37bc1db802f1b5201642298e0a806700cc67f883f0809003601180091ae600ec0068e0500720c340858cff003a2b4c202838f0c86199407183f90066013419d84e106d900ce0ea8001046a00ca01cc00d1c0a00246b9803b1c060e5467f835f003900360048d73007633fc0068e03072a20fc00e400d801a008e0118dfe806733fc6dd8df515b205ba009c013008e0c34702806d0066381c25283b70f06381c0048d7308b20d045ea8305082a0f046c34033874612e2009c3a3008e0c344ca88471c020e8c0008a93001235cc1a3836519fe382401a80b3076a2b2402a84650c8203047a0801300e2361c2118bd4801b33fc056883f1c020ed40048d7300760e0c02a8f590c82190c7a08f93067e00340098d870846381c0178da90066367c329807308b20e3c3f3402f894e00ba019ce01107e02b40048d73007601541da86411e820cfc00680131b0e04d42118e0700da000401983c9014500ce0048d73007602b402a864100be382c0198dfd042e1b12019cf330161003e005884a80130024251800f1aae04646d480331bfe02dc0a3867d1f6200de6198cfe8067003c6ab81191b5204546cf80610012128c05b81470cfa1a047d8856b1c020ed43498cff107e016c4ef8033043a36ec3458df480670e3c1d1818f07bd00be053869d15a5003e0178da919fe002425180a9001e19f2017ccff0066008c6ff8009021e1f24025883f003a0e3c1ca838b1c05008e2088cfe803b2b4c05386c08027004c0774009806e002470080d101a6361c6cf8f2f1d620e0c67f400997d2380401f80231c0a0fe41a683e700fa034402784a9094a36a47038119025e10a467f8d570f3a00e401980751bfe00bc701801d001101f66c38cff07060c247588da91e5e043c6cf404f804638141a68929007f0d1c0118e0507f20cac70080e701ca0d8c1918cff07063ac42b38441095212946d48e07023204cc0878d571b3e01d47978e031b0e01b41c5804f0781)))) (q (q (q (ReplayFast.packedGroup 6 0xe040654005848a16ac00280670211001601483e7000a110c1aa80f508c100160418245048616ac150855502120cbc617800509c201743e5886d0f661f0a041c0290542103c08b404985420f9c2ab808301da01246174029805216bc3264029805216ac2b4402987ce00a422184b3100900a630182a100520bbc0d582f30dad00a630283eb0c0a180c2d5802905d6174415083e7023230c40ff4029848600a406986030b5e16ac15080d50142046406280f9026604c413a809714d1028630280d30c060a841f380d101420444062c1570189035630282430c060a841f380d481a7091412182a105e21b5c069803081ab30bc08c811101a1034e01482450b56042430282f10fbe0a32068ca9517ca28e2065c2450fe62f9476f40558dae00c2015c0f7048a00ac2e88054818b2d1c0ff40c19636006c41940bf8e26006c38340bd86be00b205dc187017e02f414f8621019212242fb80ba817f061c310829f0b52032405ec2a5108d012e2b1804a81772e84769859f053e115404582dd023a10c2058c223044e278a053c1b11bbd01b61f3889680d7116c485405d9cc60944034806b00da3694718805d1b3209ac1338e1d1cd62cac0af80a71b0203140ac81010a6e19d47de803d09de0a12053ce6300ba3664131806b1c6209ac133820f00d22cac0338d6f004a31e412880a70e26121c1f3888f09b6104a053ce1d1bd2305433f815c80bb01ac71880691b4a398c12886bb018e19a47a480b11b02017413286a51cd501760348da50d7619bc78786691f263e24063806d1cf2019c6b7806b1c6201740138e1d041a1b8c60a865d03aa351c0e380a7074a0dc47ae40b184a201a46d286bb0cd23e4c0368e7900ce1d8c6b7404f809e242c05880b587b200b2058c0030155013e055804f0a5a2b44055404f816a243402789110bde02c400d88d10aba09a405140b5805a0f5448440b1814602ac2918003005902ae488890f00a2243204dc593012b00442eb40518f5216ec00c868e805b00b4496403582fa11c2017c5b9066a11c4298821902f2185c60881fa805b028c01688d50156014447d8035122600bc4984035812a145c016803511a9025602888fb0156028c01688d508121cc476a8855008d014605580510162028c01688d50a2e1e4448980470396241a028c0a3005a235411180b100a2025449585271162244c1198c4b1091025601688d50146102439887251072241a016c547016200b4310829d008e026c14087911162145c48389311256170431680948137026c055c55d1261026e04d80ab1261026e47d8047014602c43b387691daa192444a892b0176026a055c8fb0156241a016c02d0a2e028c48982270a8e02c402885271256156c2c287310f76011a016c0a31226089c2a380b51256146c2ad85850e623b54023802d017705e422d8906805b155452e802c816b244c49880470162026c0bc80a3044e077c48340358a96028c05880510f22011c01a88fa816324bc02880b1126102ce2f0800a8163151c0cd40ad844e078a055c2b10c2102a65c7860502e1029624187808147028c052825708861fb445e83d5117d029605488cb003202944aa40a9918216dc05280a315a2149c4638003117a0f5445f84810eee233424585c103d502962a388c881472314051800307b222f2051c8cb0146029421b87ed001600640bc88cd1196011c5ec88b8814b232c0518047015205e405288bf0a9a0e22052c8cb0146011c05587451daa0292055cec70bb616fc00888b68153002c18a89410bc2111429740a5849e0ccc20d844507c9028e465837b014622fc00581790a9a232c1c48046814723342a988cb06f623141ec88bd0d2e0cb44638689091a230c23d82e1119100be2e1802e814304c40fc409d8996032a04dc4cb075d025e2e681ee812b151c0a640918a9e1cb203ec6d3080d01d62da840280e7004430e406f844e014a009c547102500360098073149201d4514806f139a23cc48588b114322f0c0068a4a802701bc4e6897311e6291428d890b10721c940094075939a25cc4798075148a146c2f5890a80eb25cc0398a4900ea148c0018a2e80eb23cc4e6806f12e601cc5248527059208cc11185f1189609a2037c06f11e501ce4e688f30a960f2c5254071864a203a037c55d1495016e1a2831280b3088c0be8b99113101561468824809f16e4023404d8e8e002a025c95d0ab62562023c04b00aa23d4023804d009d011e02a88f500960e3c199804711d20f6432c88ee80ab012c03f8b9100a9015e11381c28097015c00188b5009623ac2a688f70bde160447a40578096015647583d511d1012e02a8003009501560258055189223dc21c8ad10c3e145c29388f1116a158c02b82e70639015e47b85ef054209a446740558096015447480038a5a000a02ac04b18922e2447b88f30aba154c2f7848108962b4428b85270ae222d463d826900aa1bd2025c38f11da23dc2f788f50b76011c474804b0d461d1424e88f280ab0a844674009851a0022029c5310c4e0b4c0a18b6e809f23ac1eb88ee809b23ac2a6825711d20d7447b404b886e1fb4091404791d6154c34b832d11e2011c02582e111e5012e24488ea808f1a5c47885bd008e175c3a78627086e0cac3d7848111ee1a242458753097622d44738143176d011e28f851911d21a5c47840439206) (ReplayFast.packedGroup 6 0x188c24181550086021c00b88e3004a0fa403180e907a20182031c04711c6256c07e804f072e317435f81a308de232a012c047004e248414f895b0a9217c44a28b83004a03f430b8c5d009d010e4a58063128a01540218027124224ec4ad833d09161344210895e80c7015449d8659065e01861ea802c80bf05542418623186a04e406f405592b6009c49080550036238c2a5829f0c4603242a9886b0b4e252c3a384eb128a0c644bc878480bb11a4023405580ba3b0c02a405d82f200f601e804680ab011c4ad85470b7204ac4af403d88b6013a01cc8e3009e0f4c465402792be02ac46582a9008e08fc23188e3004e04b449d40278a9a011c2dc8056804b16dc2984023804600941c880230b761f1a012c025004e1d1401c80550a9a00f202acff9004616d409587c6807b006c43d40398be2151c5278022804f1d14013872500c601943a08ed51006209c3f888551081009e3a286a9004d00c63a285b5156d009e01388f2804b1d1401280310e8a009447940318e8a1aa4013c357109900963548025104e0d5c429402580460194031853f00e5008e3e08025004e008c01c80310f0d00e601187fb10860184031803c806300c401c8794807b2034331817d0fb100e6154806100c60a6435f81a300be0242018c0231006214c0308063104e2e2c3f840238036008c01c803100c2018c439889b121624fc2a685ef0ebe16dc34a403980c2018c42c88430a9a12d4406403187ae0184032806310b2220443d87410e56185c3af8844804f00c415080270696300c0e9834b1e0201940318bbb187603ac1e38c3c8063187c032805f00c600c41a58fd9172630ec08883c710f900c6012844b0062203417487f517c6201c01c88110906187c5c7811b098500e62fa85b700be018c048854f1d1d00c602f80630f321e1c3ca83570d7e068c048402786362f8a012c025004e00a622580ba804f22a401380250c4601840328063010e03041cf888c804f1ffc45487eb1042152c02f806302fa009c34d81e6804f0194031859d0e8222ba012c025004e22bc01287b1004e2234030806508ce123445480650841009e05d87ab004e111c3d24027863602ec21b806100ca018c38a866b0e0a0c642f6802711e6209c2a183ff0f6d009e03280610e2a1c2430b83570f29009601286210636007a012c8210b7222bc2f7806500c615bc4544021888e02ea007c0050046003c01280270042121c150800f025202143a683e703e604943b2802300521554265810505d606fc16c803d01b6212c00581ed09c200646bc82911b421dac6c84029804600a2013c023000a0a240138021090e0a84007874d024a008c00285550a5e041456482eb033e06b40514027801e008c002802585160414012400f80721d340118005001e0a2c2be82c107b6347405e8e4a801f0f9c01c8b7d0652001401c8055090e0f9c01380e500461d3401885910fca310c00740318b9a0f9c150802103ea0394002803900aa00c43a680230f6901561f38adf093e0f82024c82d005900e6002803900920b0201cc03900931554013840f01ca001402484cb037e0ae4123404980420a841f381f501ca00141f08415000a0f84207802701ca008c1f382a1004207d43a68005057213940188247172e14ba01ec00505420f9c2e681bf048e05a438c4039881e1d340118005051615f41ed8e471a3a0d6c0164027800a0f9c0138443081e17dc2cf886501160f3c38140278bee167c22a808b03b60b047d1842f054a0a1a011c487000a0f9c22385c9112e2e3a010c00507ce0364010844716d50086013811501ca039c034800507ce00a401085cd02fe04140df824702d22a0401140218e9a00b43a680210a5e00a41ac4021804e103c00280d900d21d345ca87b5004100a60028288804f006c3b2874d108d00962438b8f0eca1e3a003c027004a0152002c0490e9a001c2aa82a10f8a001407b81090051001615080050092223c01c84cf07ce1cbc2e88b95007a1034448819d05be09fa01ec74d000e1554014c0290e35001e0028049111e136c26b874d000e00b201cc74d000a012444784cd099e0f9c3978029054200e4242803d057a035a01ec5550f8a136c04f403980920a8400283e70e5e223c26784cd0aaa00a415e803901ae310c3e54039800a0f9c024872f111e133c26680290a5e0af406b809d16c61e84444803d0071012608280670092110c014800500fa022c132826704a2033c02e82af051e0dd404780651ec204640e281611f42081c0638f5d0dce0ec42bb407d80ce17fc083801b0bee1554014838b0a5e1b22033c049088617fc08385a7003617dc01480050ba20f9c277810500ce2ddc27b8435079209ac28a4067820a094404580cf04ce09941bf82af06ea0714103805d14a63d8415c816103a6065c0af808c80bb0414045826506ea033c1bf81c5040e099c15780650bee094415380c3051a0b747d08f5d0dce0ef409e837c809317fc00d85f7000a0f9c20987e707ce04142d3853c805300141f3844710ea0ccc01485fb0b4e17dc0b887e70a7900a62aa8875088e0014150888f09b61f140894005800a21d400285af0aaa13ac02484e50a2e05e4014865904760f9c24381f300fa038442585db0e8a3b541268046809300141b14029800a00a412282430b5e0f9c2428557147e012401883170c66)) (q (ReplayFast.packedGroup 6 0x42015c55b0799002605180310066002401680250032128c015803b001605e405683d5144a2f64547403b801605e400c803b07aa2b5201dc61d0e9e189c3a586910b76089c5db8639055a224c0dd83b9004500ae0058179003218743a28ed50129002601980250afa00c400585d30076155415080250f960164224800909c2135c01583c3062e0fc413b403b8a521dea019c03101461f842cd403180be00b4018854f06b900c602f802d0036011400c861d0e8a128c05185d30062188c14f815500f227744798bd900760fd2018c021003218743a18e850afa00cc4fb89e300622f7404d403380c615f41288021003218743a2848f006602b40f18547138e08a410e862d00e100ce031848f003218743a786270162278c16982ad0065018e00c861d0e863a142dd8967016218e44f1405f865a0d9a022c5f70aa6011424d857c808b01142a9832d1d4212643e48449022212ea022c4770ba6011420c84f9066e017c26a8b33063d017e2a9847709ce16b42d08c2b052e0b8a022c3ef0aa61c1c2fb85d10dc23aac1df8185008a3a8200bc01700be0cac00685d104de015202fc32b00bd005e23c810700be002c7728b63002e1f3423c85f7020e1434006405f800a003202cc5550d5612645ed83c30d92205c29740578122023a00fc01f0041009624186230f5a310c043805f014200940f881c50dce3f3419e40258906310c2d3863d004a02ec2f18104804b006c0058024803b17445f885b2801f003402185d3005a15f4051852505120414007801d011a115c24d84e306b1007600e85d3008600340168289001e04142be84df09c2126c22b8a2a803b174c021800d014600b42928289001e04142be8d271a4a137c24d8456801f00b4021851f001a05e421e8123156a23fa006c00f008e00343f0804300320212006c553008605e42e9802d0afa0034044849a801b047c1998093003605b400e800d12162ad41f68a84803b00744528174803b023c21f801c8087002c021800b003600640168057013a026202bc57d053e002c2a9849b02aa1c5c2d4859f0b4e16ac23586ed0f060cf409f808a808300b421e886902b500ce1ee807c8043015c48c802100660e3c02c8846806700a40194021806602ec22580330c4202ec14f802100c61224064801b0aa602042d381050bc6139425780bf0e0e06140208c0300f61a844308b8280c701645738b0880430084019405780ae011a017c2a9005d015e02b88db00c600cc115801b129a019c03b82a915a20514293884f0ac60852033c0a30066018c2258033129a17bc24185b900dd018e02b88db00b200b400d8b4500b2006c5734059800600ca02bc94d014605f41d4804e8067016402b857d003200543a5874f0d22189c031801b001605e44a685bb00662b6c58689b30a9a089c5db83d703723fec44981bb042615940114033929a018c02b801b001605e402c857d002a1d0c74287451daa094400c85bb02ee27dc4b3803308b6019c10482b501fe01ca019c05700b200cc5134063814a018c02b80590afa00543a28ed508b61ea455c4063814a01640318057129a078c5198a06814b015c02c8a2711e6272c11281e31299019e02b80150e8a3b5400d800b02f2019c4b8845b130d019e02b801b00ce00cc4a6406780ae002c0bc80150e8a3b54124845b0b2e164c5e88aa480b3015c4a680190c3a3fe402c85b5133a04aa02cc057129a006c00581790032011c5ec8057129a00642aa8059053e188c0aa849b00f2319202cc01b05262a9202bc0ab161e153455d89b51486284c53380a50aaa0a840558b0f0eaa11d42388fa71d8605e402b8add07ae2cc4241888502aa0164033405780ae2532052ca091672029455d40ab9576006c5048b39014b290c1e989b4806f14bc01b40a18036188c04380a505f21a2c033409f853e032204ec43d07f5026e2a7854713b902663fe8162812f05e427d80959692116c03b4091803a10ec12a406b80d6011a047cb490ea2228a046c5d30ce500c6018801480e702e41db807280e3025c15a40358a9e00d202cc2a3028100ee76a8fed01c21224354829f073a1bcc0aa83a3060e0502008c0150e8a00442da84fb0c1a2af2019c971015a23ca00ac015006600442ed843704e602cc0bc8015000a004430e803b139e0264041403b812a1fa404a858d0b6a023446c4033802a001400885db086e18740198a0f0166153c0bc8083001900ce00885db087e00cc00a80050022176c21b80950b1a18742da87ed0166245c577817913e600ec51840338022096c04a4015812a16f4008861d12b200442ed861d04a60054150808f0022176c21b8555099600e435a80710f960f0a00ac0110c3a206c04a85bd002a256400880950b1a164c2ed861d010605e42da84751d86132c01c8033087a0d7c5018059135d00ce4f9889911790056008861d103616d404a858d0276023c1288091145a23cc00a88490c6e00cc2b083b9016e0aec04bc0ff00e50246008861d139d023e04780110bb618740d2408f802225e42ed403b807602367618ff901360922042c179010701d42c685971f39008e01180ae80fb008c349407380463fda034cc451215019e2aa801b07f9019628d840880c7264c4b189e080ab002c021c081071a013201cc3a70015009e012895312b6011c00d8038804b015449d80271242) (ReplayFast.packedGroup 5 0x178c004401f8016234a00ccad10011005e150800b0199005629380088007000c004400f8552013a005c0050016003c499801907ae24fa005c8a5004a155400780170016005418c85df004100560048015050223f42aa801f126e1714023823d07c602ec21b8473098e24e2005c009004a155400b80bb086e153400580218012155405d80150bc6011c01084ec804b003c00c80a3008e0094013c035009d009646b88dc804305e4238804e801f002405d80150bc6003c310809e803f002400a82810b8d00761d08008802b002400e801502aa0a7c310852d020a0324423401d9736002200ac01f004a005400e8846803f0024310829f05ee0bec00e80151e12001405d801f1d76222c5de401f802a012200ec0090c420a7c08280c8802f0024310801e802b061c004400f8012061c00b825e800f001c6908007001e3972003c0150022349a002c0090b92111c002806d088e02ec002828301510016004807f088e00145c880070cb2105c07087e100ba01a2003c009088e008435a8005017608cc5c885d107ce0ce419484d509c22b2c530850d003a08bc5638607000d00860048447017617441f38ad10bca180c2fd86050c0e308c3ef8c51000e044a00cc0290011005e1bb8015869e00b2009c34d005900461a8802c801f0d84016400d8a4600b2005c3190f09002601380090016003c265804d02f2003445280050b9e00543a18e850e8a3b542da826f00d6008400886190ab203cc05a400f8016005c010800d001601540bc85d3001e0cac01b400f802a1d1476a8ff90b6a02545f7400d80161d34006400b808e002c00780130062155401581790032151c04140318aaa00ac0bc801911e6020c55a801b0fa500ae5aa80428027002c0078009002600c4265802a8063010c47981790032015c04140138be2003c265800b001200642a38051002600ae01c85f902ca0642009c5d3057e12b2007c00b00120064452800f00260dac118401380360632007c18d0016028c00d8a510026003c50a89d30dd22772009c8a514a200643e8400f8056102c274400b914a002c0074011903613ea007c0150e8a16d43fe84fa8017229400a87451daa16d400d80970015002600782730012004440d800f014616d400987451daa13ec2cb85f1142a226424a40138032005413085d70bb61a5c2c680408023006c007c011001e002c0bc80090062205c030400f802211dc2fb857d1886002c772857d04ba003a008c00b02f2002405187230022004c2a6803310262872019c54d0065004e53c8013163900ce00c8074806300543a28ed5146a116c5564011802a1d1400485b500221e8c58e40118a9a))) (q (q (ReplayFast.packedGroup 3 0x346400b833510762f341568565016a008a00bc7fd0027004402380130036177a009c2a10aaa17bc017804e8023004400c8013003600c2009c3d700590046002801f0a9e00ac2f78c49008e14c430a80a302fa00f2000c0210001001e2ad8064800300740098033000e00540008013006615c469480b504590006051801300660044024800709ba13846ef803b034e009400b8000802700d4009403b814e38d2009c0131a4a004472c4013817a004c690400b8016016a004c053001100e60058344806f08ac004403598120022019c44d001100c60058914805b002c48d402b8016248a014c00b1239009600582328043) (ReplayFast.packedGroup 2 0x2e27780370ae2012c0e4400780162394023800b014605f42a78007008e1ab4124859710cd001e31d800712b9002e0518563001600e4007803e8017001428b85630bde011c2dc8269003d0016002800b003624f400180608017011c47280270145001600280130bde011c0088c490146002c0128003001a)) (q (ReplayFast.packedGroup 1 0x1c0008061003624da000c00712b217bc02380a30052089c00280010b72237c2a784830011002e0028015000e02d44a74007800e000c005801b108d) (ReplayFast.packedGroup 0 0xc0058005002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28188 : (runProg 6 (evenMask 217) (s28188,get4 s28188 0) p28188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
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
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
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
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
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
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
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
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s28188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,Z5275,Z1127,Z1127⟩,⟨(R Z2161 u46 46),Z6352,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3199 126),(R (R Z7590 u28 28) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4551 u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1427,(R Z5487 u127 127),Z1427,Z1427⟩,⟨(R u126 Z2388 126),(R Z6714 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3475⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4806 u12 12) u76 76),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u1 Z1666 1),(R (R Z5704 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,(R (R Z6811 u68 68) u99 99),Z2635,Z2635⟩,Z3735⟩,⟨⟨(R u114 Z897 114),(R Z5100 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1902,(R Z6016 u68 68),Z1902,Z1902⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7168,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4307 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1193,Z1193⟩,⟨(R u107 Z2221 107),Z6420,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3303 126),Z7637,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4696 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5530 u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2451 u127 127),(R Z6734 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3545⟩,⟨⟨(R u78 Z699 78),(R (R Z4836 u12 12) u76 76),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1735 u50 50),(R Z5770 u117 117),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u56 Z2684 56),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3789⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5138 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1956,Z6100,Z1956,Z1956⟩,⟨(R u121 Z2955 121),(R Z7360 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4367 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),(R (R Z5393 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6496 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3351,(R Z7714 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z387,(R (R (R Z4758 u12 12) u76 76) u84 84),Z387,Z387⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5568 u93 93) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2505 u104 104),(R Z6752 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3596⟩,⟨⟨Z754,(R (R Z4863 u12 12) u76 76),Z754,Z754⟩,⟨(R Z1788 u3 3),(R Z5852 u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2744,(R (R Z6867 u68 68) u99 99),Z2744,Z2744⟩,Z3854⟩,⟨⟨Z1032,(R (R Z5188 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z6196 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7497,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1368,(R (R Z5430 u93 93) u127 127),Z1368,Z1368⟩,⟨Z2313,Z6580,Z2313,Z2313⟩,⟨Z3388,(R Z7757 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z440,(R (R (R Z4780 u12 12) u76 76) u117 117),Z440,Z440⟩,⟨Z1640,Z5636,Z1640,Z1640⟩,⟨(R u114 Z2602 114),(R Z6787 u68 68),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3649⟩,⟨⟨(R u1 Z828 1),(R Z5062 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 Z1837 40),(R Z5959 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u56 Z2829 56),Z6988,(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3879⟩,⟨⟨Z1088,Z5239,Z1088,Z1088⟩,⟨Z2083,(R Z6268 u99 99),Z2083,Z2083⟩,⟨Z3116,(R Z7527 u28 28),Z3116,Z3116⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4260 u90 90) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1137 7),Z5290,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2167,Z6368,Z2167,Z2167⟩,⟨(R u126 Z3207 126),(R Z7595 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4632,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5505 u117 117) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6718 u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3498⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1677 1),Z5725,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2652,(R Z6817 u68 68),Z2652,Z2652⟩,Z3741⟩,⟨⟨Z919,(R (R Z5108 u84 84) u93 93),Z919,Z919⟩,⟨(R Z1921 u117 117),Z6036,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2936 57),(R Z7220 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4312 u90 90) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u56 Z1201 56),(R Z5345 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u107 Z2234 107),Z6444,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3319,(R Z7650 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),(R Z4715 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1557,(R Z5537 u93 93),Z1557,Z1557⟩,⟨(R u40 Z2472 40),(R Z6739 u68 68),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3564⟩,⟨⟨(R u78 Z703 78),(R (R Z4842 u12 12) u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u114 Z1746 114),(R (R Z5785 u117 117) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2695 114),(R (R Z6847 u28 28) u68 68),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3806⟩,⟨⟨Z974,(R Z5152 u84 84),Z974,Z974⟩,⟨(R Z1971 u104 104),Z6120,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2959 121),(R Z7413 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4402 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2273 107),Z6524,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,(R (R Z7734 u28 28) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1606,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1606,Z1606⟩,⟨(R Z2530 u50 50),(R Z6756 u68 68),(R Z2530 u50 50),(R Z2530 u50 50)⟩,Z3613⟩,⟨⟨(R (R Z782 u14 14) u15 15),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R Z782 u14 14) u15 15),(R (R Z782 u14 14) u15 15)⟩,⟨(R u40 Z1819 40),(R Z5874 u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u62 Z2780 62),(R Z6880 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3861⟩,⟨⟨Z1047,(R Z5196 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z6212,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7503,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4472,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨(R Z2320 u46 46),Z6620,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,(R Z7780 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4787 u12 12) u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1644,Z5656,Z1644,Z1644⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6793 u68 68),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3668⟩,⟨⟨(R u65 Z845 65),(R (R Z5069 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),(R Z5964 u68 68),(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,⟨Z2836,(R Z6995 u28 28),Z2836,Z2836⟩,Z3883⟩,⟨⟨Z1103,Z5248,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z6292,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u122 122),Z7562,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4275 u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u7 Z1145 7),(R Z5303 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,Z6392,Z2180,Z2180⟩,⟨Z3228,(R Z7605 u99 99),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z318 71),(R Z4648 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,(R Z5513 u93 93),Z1461,Z1461⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z6722 u68 68),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3512⟩,⟨⟨(R u78 Z680 78),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1695 65),(R Z5731 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u99 99),(R (R Z6829 u28 28) u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3754⟩,⟨⟨(R Z940 u3 3),(R (R (R Z5114 u84 84) u93 93) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u40 Z1925 40),Z6052,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2940 57),(R Z7255 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5362 u90 90) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6455 u28 28),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3326,Z7683,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),(R Z4732 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1566,(R Z5546 u93 93),Z1566,Z1566⟩,⟨Z2487,(R Z6744 u68 68),Z2487,Z2487⟩,Z3572⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1754 114),Z5821,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2723,(R Z6855 u68 68),Z2723,Z2723⟩,Z3827⟩,⟨⟨Z982,(R Z5165 u84 84),Z982,Z982⟩,⟨Z1977,Z6148,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7461 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1341,Z1341⟩,⟨Z2280,(R Z6536 u28 28),Z2280,Z2280⟩,⟨Z3375,(R (R Z7741 u28 28) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5596,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6762 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3619⟩,⟨⟨(R u78 Z798 78),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u40 Z1825 40),Z5918,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 Z2792 62),Z6948,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3866⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5210,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6240,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7513,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4510 u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1384,Z5443,Z1384,Z1384⟩,⟨Z2344,(R Z6644 u99 99),Z2344,Z2344⟩,⟨Z3430,(R Z7822 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1651,(R Z5668 u117 117),Z1651,Z1651⟩,⟨Z2619,(R Z6797 u68 68),Z2619,Z2619⟩,Z3691⟩,⟨⟨(R u65 Z853 65),(R (R Z5080 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,(R Z5980 u68 68),Z1874,Z1874⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7088 u99 99),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R Z3903 u84 84)⟩,⟨⟨Z1114,Z5256,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6308,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7571 u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4296 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R Z5320 u90 90),Z1182,Z1182⟩,⟨(R Z2187 u122 122),(R Z6409 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3232 u64 64),(R Z7617 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4666,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1471 u30 30),(R Z5521 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2428 107),(R Z6729 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3524⟩,⟨⟨(R u78 Z689 78),(R (R Z4830 u12 12) u76 76),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,(R Z5743 u117 117),Z1712,Z1712⟩,⟨(R u56 Z2671 56),(R Z6837 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3763⟩,⟨⟨Z958,(R (R Z5126 u84 84) u127 127),Z958,Z958⟩,⟨(R u40 Z1936 40),Z6068,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u57 Z2945 57),Z7288,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4352,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5375 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2253,(R Z6468 u99 99),Z2253,Z2253⟩,⟨Z3333,(R Z7696 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1578 u15 15),(R (R Z5562 u93 93) u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2501 u104 104),(R Z6748 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3589⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1758 114),(R Z5833 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2738,(R Z6861 u68 68),Z2738,Z2738⟩,Z3835⟩,⟨⟨(R Z992 u28 28),(R Z5173 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6184,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7490,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z4427,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1359,(R Z5421 u93 93),Z1359,Z1359⟩,⟨Z2295,(R Z6563 u28 28),Z2295,Z2295⟩,⟨Z3382,(R (R Z7750 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4774 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1635,Z5615,Z1635,Z1635⟩,⟨(R u114 Z2592 114),(R Z6780 u68 68),(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3642⟩,⟨⟨Z811,(R (R (R Z4897 u12 12) u76 76) u127 127),Z811,Z811⟩,⟨(R u40 Z1830 40),(R Z5953 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2825,(R Z6964 u99 99),Z2825,Z2825⟩,Z3875⟩,⟨⟨Z1079,(R Z5224 u93 93),Z1079,Z1079⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6255 u28 28),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7520,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4536,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1390,(R Z5463 u127 127),Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z6696,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z7838,Z3447,Z3447⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1656,Z5691,Z1656,Z1656⟩,⟨Z2629,(R Z6805 u68 68),Z2629,Z2629⟩,Z3710⟩,⟨⟨Z864,(R (R Z5088 u84 84) u93 93),Z864,Z864⟩,⟨Z1893,(R Z5996 u68 68),Z1893,Z1893⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7135 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z3931⟩,⟨⟨Z1123,Z5266,Z1123,Z1123⟩,⟨Z2136,(R Z6324 u99 99),Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7584,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4251 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R Z5276 u127 127),Z1128,Z1128⟩,⟨(R Z2162 u46 46),Z6356,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3201 126),(R Z7591 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z292,Z4570,Z292,Z292⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5489,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6715 u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3488⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u1 Z1672 1),(R Z5707 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z6812 u68 68),Z2640,Z2640⟩,Z3737⟩,⟨⟨(R u114 Z909 114),(R (R Z5102 u84 84) u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1918 u117 117),(R Z6020 u68 68),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z7195 u99 99),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4308 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1195 56),(R Z5340 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2222 107),(R Z6424 u99 99),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3306 126),Z7639,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4704,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1553,(R (R Z5531 u93 93) u127 127),Z1553,Z1553⟩,⟨Z2454,(R Z6735 u68 68),Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1740,(R Z5773 u127 127),Z1740,Z1740⟩,⟨(R u56 Z2685 56),(R (R Z6842 u28 28) u68 68),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3801⟩,⟨⟨(R Z969 u87 87),(R Z5141 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1957,Z6104,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z7370 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4371 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),(R Z5395 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2269 107),Z6500,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3352,(R Z7716 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5571 u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2506 u104 104),(R Z6753 u68 68),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3609⟩,⟨⟨Z758,(R (R (R Z4864 u12 12) u76 76) u117 117),Z758,Z758⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5864 u117 117),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2745,(R (R Z6868 u68 68) u99 99),Z2745,Z2745⟩,Z3858⟩,⟨⟨Z1038,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1038,Z1038⟩,⟨(R u7 Z1996 7),Z6200,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z7499,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4464,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1370,Z5431,Z1370,Z1370⟩,⟨(R Z2316 u46 46),Z6592,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3390,(R Z7764 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4782 u12 12) u76 76),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1641,(R (R Z5649 u117 117) u127 127),Z1641,Z1641⟩,⟨(R u114 Z2605 114),(R Z6789 u68 68),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3651⟩,⟨⟨(R u1 Z830 1),(R Z5065 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1838,(R Z5960 u68 68),Z1838,Z1838⟩,⟨(R u56 Z2830 56),Z6990,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3880⟩,⟨⟨(R Z1098 u30 30),(R Z5243 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),Z6272,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3117,(R Z7529 u28 28),Z3117,Z3117⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4262 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),(R Z5294 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6372,Z2171,Z2171⟩,⟨(R u126 Z3208 126),(R Z7596 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4636 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5508 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2401,(R Z6719 u68 68),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1678 1),Z5727,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2660 u99 99),(R Z6820 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3750⟩,⟨⟨Z922,(R (R Z5110 u84 84) u93 93),Z922,Z922⟩,⟨(R Z1922 u117 117),Z6040,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2937 57),(R Z7238 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4316 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1202 56),(R (R Z5348 u90 90) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6445,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3320,(R Z7651 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z337 7),(R Z4716 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1560,(R (R Z5538 u93 93) u117 117),Z1560,Z1560⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6740 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R u78 Z704 78),(R (R Z4844 u12 12) u76 76),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1749,(R Z5788 u127 127),Z1749,Z1749⟩,⟨Z2700,(R (R Z6849 u68 68) u99 99),Z2700,Z2700⟩,Z3809⟩,⟨⟨Z976,(R (R Z5153 u84 84) u117 117),Z976,Z976⟩,⟨(R Z1974 u104 104),Z6124,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2960 121),(R Z7416 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4406 u93 93) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5402 u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2274 107),Z6525,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3359,(R Z7737 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1614,(R (R Z5586 u93 93) u127 127),Z1614,Z1614⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z6757 u68 68) u99 99),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3614⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z4881 u12 12) u76 76),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1822,Z5886,Z1822,Z1822⟩,⟨(R u62 Z2781 62),(R Z6883 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3862⟩,⟨⟨Z1049,(R Z5200 u90 90),Z1049,Z1049⟩,⟨(R u71 Z2023 71),Z6224,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z7508,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4494,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1375,(R Z5439 u117 117),Z1375,Z1375⟩,⟨Z2336,Z6628,Z2336,Z2336⟩,⟨Z3425,Z7792,Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R (R Z4788 u12 12) u76 76) u90 90),Z493,Z493⟩,⟨Z1646,(R Z5659 u117 117),Z1646,Z1646⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6794 u68 68),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3671⟩,⟨⟨(R u65 Z847 65),(R Z5071 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z5968 u68 68),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨Z2839,(R Z6999 u28 28),Z2839,Z2839⟩,Z3885⟩,⟨⟨Z1105,Z5250,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6296,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u122 122),Z7563,(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4284 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1146 7),(R Z5308 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u122 122),Z6400,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3229,(R Z7612 u99 99),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z319 71),Z4654,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1464,(R (R Z5517 u93 93) u117 117),Z1464,Z1464⟩,⟨(R Z2425 u15 15),(R (R Z6724 u68 68) u99 99),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3519⟩,⟨⟨(R u78 Z681 78),(R (R Z4826 u12 12) u76 76),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1703 65),(R Z5734 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u99 99),(R Z6830 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3756⟩,⟨⟨(R Z941 u3 3),(R Z5119 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u40 Z1927 40),Z6056,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u57 Z2941 57),(R Z7265 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4342,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5363 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6456 u28 28),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3327,(R Z7688 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1568,(R (R Z5547 u93 93) u117 117),Z1568,Z1568⟩,⟨Z2490,(R Z6745 u68 68),Z2490,Z2490⟩,Z3574⟩,⟨⟨(R u71 Z740 71),(R (R Z4849 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1755 114),(R Z5822 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2729,(R (R Z6856 u68 68) u99 99),Z2729,Z2729⟩,Z3829⟩,⟨⟨Z983,(R (R Z5168 u84 84) u117 117),Z983,Z983⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6172,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7470 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4419 u93 93) u127 127),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1352,(R Z5418 u93 93),Z1352,Z1352⟩,⟨Z2282,(R (R Z6544 u28 28) u99 99),Z2282,Z2282⟩,⟨Z3376,(R Z7742 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4771 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5597 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6770 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨(R u78 Z799 78),(R (R Z4887 u12 12) u76 76),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1827,(R Z5926 u99 99),Z1827,Z1827⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6955,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3868⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5218 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u40 Z2041 40),Z6244,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3071,(R Z7515 u99 99),Z3071,Z3071⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4527,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1386,(R Z5450 u117 117),Z1386,Z1386⟩,⟨Z2345,(R Z6652 u99 99),Z2345,Z2345⟩,⟨Z3443,(R Z7827 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1652,(R Z5671 u127 127),Z1652,Z1652⟩,⟨Z2620,(R (R Z6799 u68 68) u99 99),Z2620,Z2620⟩,Z3696⟩,⟨⟨(R u65 Z854 65),(R (R Z5081 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5984 u68 68),Z1879,Z1879⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z7097 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,Z3907⟩,⟨⟨Z1118,(R Z5257 u127 127),Z1118,Z1118⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6312 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7577,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4299 u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1183,(R (R Z5323 u90 90) u117 117),Z1183,Z1183⟩,⟨(R Z2188 u122 122),(R Z6411 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3233 u64 64),Z7622,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4671 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1472 u30 30),(R Z5522 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2429,(R Z6731 u68 68),Z2429,Z2429⟩,Z3527⟩,⟨⟨(R u78 Z690 78),(R (R Z4831 u12 12) u76 76),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1713,(R Z5748 u117 117),Z1713,Z1713⟩,⟨(R u56 Z2673 56),(R Z6838 u68 68),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3769⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5128 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u40 Z1937 40),(R Z6076 u99 99),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2947 57),Z7308,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4356 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R (R Z5378 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2254,Z6472,Z2254,Z2254⟩,⟨Z3335,(R Z7698 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1579 u15 15),(R Z5564 u93 93),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2502 u104 104),(R Z6749 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3591⟩,⟨⟨(R u71 Z748 71),(R (R Z4857 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,(R (R Z5834 u117 117) u127 127),Z1760,Z1760⟩,⟨Z2740,(R (R Z6863 u68 68) u99 99),Z2740,Z2740⟩,Z3839⟩,⟨⟨(R Z996 u28 28),(R (R Z5174 u84 84) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1990 7),Z6188,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z7491 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z4442,(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1361,(R Z5423 u93 93),Z1361,Z1361⟩,⟨Z2306,(R Z6568 u28 28),Z2306,Z2306⟩,⟨Z3384,(R (R Z7751 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4776 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1637,(R Z5628 u117 117),Z1637,Z1637⟩,⟨(R u114 Z2596 114),(R Z6782 u68 68),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3644⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1831 40),(R Z5955 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u56 Z2826 56),Z6976,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3876⟩,⟨⟨Z1080,(R Z5227 u93 93),Z1080,Z1080⟩,⟨(R u40 Z2048 40),(R Z6256 u28 28),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7521,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4539 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨(R u126 Z2382 126),Z6700,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,Z7851,Z3469,Z3469⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4801 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1658,(R Z5692 u127 127),Z1658,Z1658⟩,⟨Z2630,(R Z6806 u68 68),Z2630,Z2630⟩,Z3713⟩,⟨⟨Z866,(R Z5090 u84 84),Z866,Z866⟩,⟨Z1894,(R (R Z6001 u68 68) u99 99),Z1894,Z1894⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z7145 u99 99),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,Z3947⟩,⟨⟨Z1124,(R Z5267 u127 127),Z1124,Z1124⟩,⟨Z2151,Z6328,Z2151,Z2151⟩,⟨(R u126 Z3195 126),Z7586,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4256 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),Z5285,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,Z6360,Z2164,Z2164⟩,⟨(R u126 Z3202 126),(R Z7593 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z293 78),Z4584,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5493 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2391 126),(R Z6716 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3489⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4812 u12 12) u76 76) u127 127),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u1 Z1674 1),(R Z5713 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2644,(R Z6814 u68 68),Z2644,Z2644⟩,Z3738⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5104 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,(R Z6024 u68 68),Z1919,Z1919⟩,⟨(R (R u56 Z2900 56) u64 64),Z7203,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4310 u90 90) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 Z1197 56),(R Z5341 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2225 107),Z6428,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7641,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4707 u127 127),Z334,Z334⟩,⟨Z1554,(R Z5534 u93 93),Z1554,Z1554⟩,⟨(R u40 Z2459 40),(R Z6737 u68 68),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3548⟩,⟨⟨(R u78 Z701 78),(R (R Z4838 u12 12) u76 76),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u114 Z1741 114),(R Z5779 u117 117),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2686,(R (R Z6844 u28 28) u68 68),Z2686,Z2686⟩,Z3803⟩,⟨⟨Z971,(R (R Z5144 u84 84) u117 117),Z971,Z971⟩,⟨Z1968,Z6108,Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z7393,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4379 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1277 121),(R Z5398 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2270 107),(R Z6508 u99 99),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3353,Z7732,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5577 u93 93) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2507,(R (R Z6754 u28 28) u68 68),Z2507,Z2507⟩,Z3610⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u15 15),(R (R Z4866 u12 12) u76 76),(R (R (R Z779 u12 12) u14 14) u15 15),(R (R (R Z779 u12 12) u14 14) u15 15)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5868 u127 127),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2772,(R Z6870 u68 68),Z2772,Z2772⟩,Z3859⟩,⟨⟨Z1044,(R (R Z5192 u84 84) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6204,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z7500,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1372,Z5432,Z1372,Z1372⟩,⟨(R Z2318 u46 46),Z6600,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3413,(R Z7768 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1642,(R Z5652 u127 127),Z1642,Z1642⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6791 u68 68),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3663⟩,⟨⟨(R u65 Z840 65),(R Z5066 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1858,(R Z5961 u68 68),Z1858,Z1858⟩,⟨(R u56 Z2833 56),(R Z6993 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3881⟩,⟨⟨(R Z1100 u30 30),(R Z5246 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2093 57),Z6284,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3118 u122 122),(R Z7532 u99 99),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),Z5296,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,(R Z6376 u99 99),Z2173,Z2173⟩,⟨(R u126 Z3209 126),(R Z7598 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4643,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5509 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2404,(R Z6720 u68 68),Z2404,Z2404⟩,Z3503⟩,⟨⟨(R Z651 u93 93),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5728 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R (R Z6822 u68 68) u99 99),Z2661,Z2661⟩,Z3752⟩,⟨⟨Z926,(R (R (R Z5111 u84 84) u93 93) u117 117),Z926,Z926⟩,⟨(R Z1923 u117 117),Z6044,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2938 57),(R Z7241 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1203,(R (R Z5351 u90 90) u127 127),Z1203,Z1203⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6448,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3321,Z7659,Z3321,Z3321⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4720 u117 117) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1562,(R (R Z5541 u93 93) u127 127),Z1562,Z1562⟩,⟨Z2481,(R (R Z6741 u68 68) u99 99),Z2481,Z2481⟩,Z3568⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1750 114),Z5818,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2706 114),(R Z6850 u68 68),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3823⟩,⟨⟨Z977,(R Z5155 u84 84),Z977,Z977⟩,⟨Z1975,Z6128,Z1975,Z1975⟩,⟨(R u121 Z2961 121),(R Z7437 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4407 u93 93) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1312 u28 28),(R (R Z5411 u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2276 107),Z6528,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3372,(R Z7739 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5588,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6758 u68 68),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3615⟩,⟨⟨(R u78 Z787 78),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u40 Z1823 40),Z5890,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6918,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3863⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5201 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6232,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7510,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4496,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1379,Z5441,Z1379,Z1379⟩,⟨Z2339,(R Z6632 u99 99),Z2339,Z2339⟩,⟨Z3427,(R Z7799 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1649,Z5661,Z1649,Z1649⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6795 u68 68),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3672⟩,⟨⟨(R u65 Z849 65),(R (R Z5072 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u104 104),(R Z5972 u68 68),(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104)⟩,⟨Z2842,(R Z7018 u99 99),Z2842,Z2842⟩,Z3886⟩,⟨⟨Z1108,Z5251,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6300,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3124,Z7566,Z3124,Z3124⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4288 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u122 122),Z6404,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3230,(R Z7614 u99 99),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z320 71),Z4656,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1469 u30 30),(R Z5519 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2426 u15 15) u43 43),(R Z6725 u68 68),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,Z3521⟩,⟨⟨(R u78 Z683 78),(R (R Z4827 u12 12) u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1704 65),Z5736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),(R (R Z6832 u68 68) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3757⟩,⟨⟨(R Z942 u3 3),(R (R Z5123 u84 84) u117 117),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u40 Z1928 40),Z6060,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2943 57),(R Z7274 u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4344,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5372 u90 90) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6460,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3328,(R (R Z7690 u28 28) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1574 u15 15),(R Z5559 u93 93),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2493,(R Z6746 u68 68),Z2493,Z2493⟩,Z3575⟩,⟨⟨(R u71 Z742 71),(R (R Z4852 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z5828 u117 117),Z1756,Z1756⟩,⟨Z2732,(R Z6859 u68 68),Z2732,Z2732⟩,Z3830⟩,⟨⟨Z986,(R Z5170 u84 84),Z986,Z986⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6176,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7472 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4420 u93 93) u127 127),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1355,(R Z5419 u93 93),Z1355,Z1355⟩,⟨Z2285,(R Z6548 u28 28),Z2285,Z2285⟩,⟨Z3378,(R Z7744 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4772 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1633,(R Z5604 u117 117),Z1633,Z1633⟩,⟨(R u114 Z2589 114),(R (R Z6772 u68 68) u99 99),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3632⟩,⟨⟨(R u78 Z800 78),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1828,Z5930,Z1828,Z1828⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6957,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3873⟩,⟨⟨Z1076,(R Z5221 u127 127),Z1076,Z1076⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6248,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R Z3092 u64 64),Z7516,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨Z270,Z4528,Z270,Z270⟩,⟨Z1388,(R Z5453 u127 127),Z1388,Z1388⟩,⟨Z2346,Z6664,Z2346,Z2346⟩,⟨Z3445,(R Z7828 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z531,(R (R (R Z4797 u12 12) u76 76) u90 90),Z531,Z531⟩,⟨Z1654,Z5680,Z1654,Z1654⟩,⟨Z2623,(R Z6802 u68 68),Z2623,Z2623⟩,Z3707⟩,⟨⟨(R u65 Z856 65),(R (R Z5083 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R Z5988 u68 68),Z1885,Z1885⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7100 u99 99),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z3915⟩,⟨⟨Z1119,Z5258,Z1119,Z1119⟩,⟨(R u121 Z2126 121),Z6316,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4300 u90 90) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 Z1189 56),(R (R Z5326 u90 90) u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u107 Z2216 107),(R Z6412 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R Z3234 u64 64),Z7628,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4672 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1541 126),(R Z5524 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2434 107),(R Z6732 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3531⟩,⟨⟨(R u78 Z692 78),(R (R Z4833 u12 12) u76 76),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1723,(R (R Z5749 u117 117) u127 127),Z1723,Z1723⟩,⟨Z2675,(R (R Z6839 u28 28) u68 68),Z2675,Z2675⟩,Z3784⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5133 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1949 u46 46),Z6080,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2948 57),Z7309,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4364,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1239 57),(R Z5380 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z6484,Z2256,Z2256⟩,⟨Z3339,Z7702,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1585,(R (R Z5565 u93 93) u127 127),Z1585,Z1585⟩,⟨Z2503,(R Z6750 u68 68),Z2503,Z2503⟩,Z3593⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R Z5843 u117 117),Z1771,Z1771⟩,⟨Z2741,(R (R Z6865 u68 68) u99 99),Z2741,Z2741⟩,Z3840⟩,⟨⟨Z1023,(R Z5176 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6192,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7492,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z194,Z4450,Z194,Z194⟩,⟨(R Z1363 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,Z6572,Z2308,Z2308⟩,⟨Z3385,(R (R Z7752 u28 28) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4777 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1638,Z5630,Z1638,Z1638⟩,⟨(R u114 Z2598 114),(R (R Z6783 u28 28) u68 68),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3645⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1835 40),(R Z5956 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u56 Z2827 56),Z6978,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3877⟩,⟨⟨Z1082,(R (R Z5231 u93 93) u117 117),Z1082,Z1082⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6260,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3102,(R Z7522 u28 28),Z3102,Z3102⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z289,(R Z4540 u117 117),Z289,Z289⟩,⟨Z1392,(R Z5469 u117 117),Z1392,Z1392⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6708,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3471⟩,⟨⟨Z599,(R (R Z4802 u12 12) u76 76),Z599,Z599⟩,⟨Z1659,(R Z5698 u117 117),Z1659,Z1659⟩,⟨Z2632,(R Z6807 u68 68),Z2632,Z2632⟩,Z3729⟩,⟨⟨Z875,(R Z5097 u84 84),Z875,Z875⟩,⟨Z1895,(R (R Z6004 u68 68) u99 99),Z1895,Z1895⟩,⟨(R u56 Z2882 56),(R Z7154 u99 99),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3967⟩,⟨⟨Z1125,Z5270,Z1125,Z1125⟩,⟨(R Z2157 u46 46),Z6340,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3197 126),(R Z7588 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4259 u90 90) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),(R Z5288 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,(R Z6364 u28 28),Z2166,Z2166⟩,⟨(R u126 Z3203 126),(R Z7594 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z296,Z4624,Z296,Z296⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5502 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6717 u68 68),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3491⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4814 u12 12) u76 76) u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1675 1),(R Z5716 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2646,(R Z6816 u68 68),Z2646,Z2646⟩,Z3739⟩,⟨⟨Z917,(R (R Z5107 u84 84) u93 93),Z917,Z917⟩,⟨(R Z1920 u117 117),(R Z6028 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2935 57),(R Z7217 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4311 u90 90) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 Z1200 56),(R Z5344 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2228 107),Z6440,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,(R Z7646 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R Z4708 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1555,(R Z5535 u93 93),Z1555,Z1555⟩,⟨(R u40 Z2463 40),(R (R Z6738 u28 28) u68 68),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3563⟩,⟨⟨(R u78 Z702 78),(R (R Z4839 u12 12) u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u114 Z1744 114),(R Z5782 u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2694 114),(R (R Z6846 u28 28) u68 68),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3805⟩,⟨⟨Z973,(R Z5146 u84 84),Z973,Z973⟩,⟨Z1969,Z6112,Z1969,Z1969⟩,⟨(R u121 Z2958 121),(R Z7404 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4392 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5399 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2271 107),Z6512,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3355,(R Z7733 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5580 u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6755 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u15 15),(R (R (R Z4867 u12 12) u76 76) u127 127),(R (R (R Z780 u12 12) u14 14) u15 15),(R (R (R Z780 u12 12) u14 14) u15 15)⟩,⟨Z1818,(R (R Z5871 u117 117) u127 127),Z1818,Z1818⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6879 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3860⟩,⟨⟨Z1046,(R Z5195 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6208 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z7501,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4467 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1373,Z5435,Z1373,Z1373⟩,⟨(R Z2319 u46 46),(R Z6604 u99 99),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3422,(R Z7769 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z484 78),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1643,Z5655,Z1643,Z1643⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6792 u68 68),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3666⟩,⟨⟨(R u65 Z843 65),(R Z5068 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z5963 u68 68),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R u56 Z2834 56),(R (R Z6994 u28 28) u99 99),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3882⟩,⟨⟨(R Z1101 u30 30),Z5247,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6288,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3119 u122 122),(R Z7548 u99 99),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4272 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),(R Z5297 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6380,Z2177,Z2177⟩,⟨(R u126 (R Z3210 u122 122) 126),Z7601,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),Z4644,(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨Z1458,(R Z5510 u93 93),Z1458,Z1458⟩,⟨Z2415,(R (R Z6721 u28 28) u68 68),Z2415,Z2415⟩,Z3505⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1694 65),Z5730,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u99 99),(R Z6827 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3753⟩,⟨⟨(R Z938 u3 3),(R (R Z5113 u84 84) u93 93),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R (R Z7250 u28 28) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1222,(R Z5356 u90 90),Z1222,Z1222⟩,⟨(R u107 Z2238 107),Z6452,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3322,(R Z7672 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z339 7),(R Z4731 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1564,(R Z5544 u93 93),Z1564,Z1564⟩,⟨Z2486,(R Z6742 u68 68),Z2486,Z2486⟩,Z3570⟩,⟨⟨(R u71 Z736 71),(R (R Z4847 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 Z1752 114),(R Z5819 u117 117),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6852 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3826⟩,⟨⟨Z980,(R (R Z5156 u84 84) u127 127),Z980,Z980⟩,⟨(R Z1976 u104 104),Z6136,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2962 121),(R (R Z7446 u28 28) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5413 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2279,Z6532,Z2279,Z2279⟩,⟨Z3373,(R Z7740 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6760 u68 68),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3616⟩,⟨⟨(R u78 Z788 78),(R (R Z4884 u12 12) u76 76),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u40 Z1824 40),Z5902,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6939 u99 99),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3864⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5207 u90 90) u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u40 Z2031 40),Z6236,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 Z3059 121),(R Z7512 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z4500 u117 117),Z247,Z247⟩,⟨Z1381,(R Z5442 u127 127),Z1381,Z1381⟩,⟨Z2342,(R Z6640 u99 99),Z2342,Z2342⟩,⟨Z3428,(R Z7801 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R Z4792 u12 12) u76 76) u90 90),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1650,(R Z5662 u127 127),Z1650,Z1650⟩,⟨Z2613,(R (R Z6796 u28 28) u68 68),Z2613,Z2613⟩,Z3689⟩,⟨⟨(R u65 Z851 65),(R (R Z5076 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5976 u68 68),Z1871,Z1871⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7032,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z1110,(R Z5254 u117 117),Z1110,Z1110⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6304,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4294 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R Z5315 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),Z6408,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3231,(R Z7616 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z322 71),(R Z4660 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1470 u30 30),(R (R Z5520 u93 93) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2427 u15 15) u43 43),(R Z6727 u68 68),(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,Z3522⟩,⟨⟨(R u78 Z686 78),(R (R Z4828 u12 12) u76 76),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1706 u99 99),(R Z5737 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2666,(R Z6835 u68 68),Z2666,Z2666⟩,Z3760⟩,⟨⟨(R Z943 u3 3),(R Z5125 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1931,(R Z6064 u28 28),Z1931,Z1931⟩,⟨(R u57 Z2944 57),(R Z7276 u99 99),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4350,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5374 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2242,Z6464,Z2242,Z2242⟩,⟨Z3331,(R Z7695 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1577 u15 15),(R Z5561 u93 93),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2499,(R Z6747 u68 68),Z2499,Z2499⟩,Z3579⟩,⟨⟨(R u71 Z745 71),(R (R Z4854 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1757 114),(R Z5831 u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2735,(R Z6860 u68 68),Z2735,Z2735⟩,Z3833⟩,⟨⟨Z989,(R (R Z5171 u84 84) u127 127),Z989,Z989⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6180,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7489,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4422,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1358,(R Z5420 u93 93),Z1358,Z1358⟩,⟨(R Z2294 u76 76),(R Z6560 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3380,(R Z7746 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4773 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1634,Z5610,Z1634,Z1634⟩,⟨(R u114 Z2590 114),(R Z6779 u68 68),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3633⟩,⟨⟨(R Z809 u76 76),(R (R Z4896 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u40 Z1829 40),Z5942,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u126 Z2818 126),(R Z6961 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3874⟩,⟨⟨Z1077,(R Z5222 u93 93),Z1077,Z1077⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6252,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7518,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R Z271 u14 14),Z4534,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1389,(R Z5460 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6672,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z7830 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1655,(R Z5689 u117 117),Z1655,Z1655⟩,⟨Z2625,(R Z6804 u68 68),Z2625,Z2625⟩,Z3708⟩,⟨⟨Z859,(R (R (R Z5087 u84 84) u90 90) u127 127),Z859,Z859⟩,⟨Z1888,(R (R Z5992 u28 28) u68 68),Z1888,Z1888⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z7130 u28 28) u99 99),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z3923⟩,⟨⟨Z1121,(R Z5264 u117 117),Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z6320,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7581 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4306 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 Z1191 56),(R (R Z5328 u90 90) u93 93),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u107 Z2219 107),Z6416,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3302 126),Z7632,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4694 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5525 u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2440 107),(R Z6733 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3534⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1734,(R Z5764 u117 117),Z1734,Z1734⟩,⟨(R u56 Z2683 56),(R (R Z6840 u28 28) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3787⟩,⟨⟨(R Z967 u84 84),(R (R Z5134 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,Z6092,Z1955,Z1955⟩,⟨(R u121 Z2954 121),(R Z7322 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4366 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1242 57),(R (R Z5381 u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6492,Z2259,Z2259⟩,⟨Z3341,(R Z7705 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5567 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2504 u104 104),(R Z6751 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3594⟩,⟨⟨(R u71 Z751 71),(R (R Z4861 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5846 u127 127),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2743,(R (R Z6866 u68 68) u99 99),Z2743,Z2743⟩,Z3841⟩,⟨⟨Z1027,(R (R Z5183 u84 84) u117 117),Z1027,Z1027⟩,⟨(R u7 Z1993 7),(R Z6195 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z7494 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4452,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5429 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R Z6576 u99 99),Z2310,Z2310⟩,⟨Z3386,(R (R Z7753 u28 28) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4779 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1639,(R Z5631 u127 127),Z1639,Z1639⟩,⟨(R u114 Z2599 114),(R (R Z6786 u68 68) u99 99),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3647⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1836 40),(R Z5957 u68 68),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u56 Z2828 56),Z6980,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3878⟩,⟨⟨Z1083,(R (R Z5234 u93 93) u127 127),Z1083,Z1083⟩,⟨(R u40 Z2052 40),Z6264,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3115,(R (R Z7524 u28 28) u99 99),Z3115,Z3115⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4548,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1393,(R Z5472 u127 127),Z1393,Z1393⟩,⟨(R u126 Z2386 126),(R Z6713 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3472⟩,⟨⟨Z618,(R (R Z4803 u12 12) u76 76),Z618,Z618⟩,⟨(R u1 Z1663 1),(R Z5701 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,(R (R Z6808 u28 28) u68 68),Z2633,Z2633⟩,Z3733⟩,⟨⟨(R Z887 u50 50),(R (R Z5098 u84 84) u117 117),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1897,(R Z6008 u68 68),Z1897,Z1897⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7156 u99 99),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,(R Z3971 u127 127)⟩,⟨⟨Z1126,(R Z5273 u117 117),Z1126,Z1126⟩,⟨Z2160,Z6348,Z2160,Z2160⟩,⟨(R u126 Z3198 126),(R Z7589 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28188 ok28188)
