import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35853 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136347495104523) (lf 8560081965106489327636) (lf 155653)) (node (lf 11208532131) (lf 105563585773596) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874296258756) (lf 900825484630753344) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1007699) (lf 16845717546) (lf 1007699) (lf 1007699))) (node (node (lf 221195) (lf 1138778) (lf 8560262110191096102934) (lf 221195)) (node (lf 59926672416811) (lf 837764094731173932) (lf 59926672416811) (lf 59926672416811)) (node (lf 6376022039) (lf 8412724216084984234060) (lf 6376022039) (lf 6376022039)) (node (lf 69826975227999) (lf 6051198663690790535176) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10134659219) (lf 139647305891930) (lf 7969876235535350530084) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1116998268757737524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709958095064) (lf 138004682154094) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457321) (lf 1044936277747367944) (lf 3457321) (lf 3457321))) (node (node (lf 1279038238836817932) (lf 16643981336) (lf 15973417070) (lf 1279038238836817932)) (node (lf 6644392003) (lf 136352864600136) (lf 6644392003) (lf 6644392003)) (node (lf 991337) (lf 16845553686) (lf 991337) (lf 991337)) (node (lf 3506533) (lf 12349177868) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597575) (lf 11543085067) (lf 8560181044298291658772) (lf 1597575)) (node (lf 6778429477) (lf 864776896402423836) (lf 6778429477) (lf 6778429477)) (node (lf 927853687049044106) (lf 1035933474257322048) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 138001998348358) (lf 2056371) (lf 2056371))) (node (node (lf 112710479126669) (lf 864793392365174842) (lf 6493992592248802672672) (lf 112710479126669)) (node (lf 792728653582860428) (lf 918828888023990316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120901657) (lf 136347495645268) (lf 8120901657) (lf 8120901657)) (node (lf 9408965512754617893054) (lf 8559964864919107715080) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 46732801187861) (lf 1144050653854679160) (lf 107763280150566) (lf 46732801187861)) (node (lf 105015911276715) (lf 1144026463994478644) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304280644) (lf 1130531058946473992) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 6051198665889813790732) (lf 3359035) (lf 3359035))) (node (node (lf 990879889489035404) (lf 1144024264971190296) (lf 127556637229126) (lf 990879889489035404)) (node (lf 97926681079912863791333380) (lf 17046683732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176133265261609002) (lf 1130514567479771162) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539313) (lf 8191327223218675843084) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630683653) (lf 105562444922932) (lf 6272631657866327261206) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1026906483659063324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464460) (lf 918844282260521032) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1040503) (lf 16443277380) (lf 1040503) (lf 1040503))) (node (node (lf 1433745) (lf 1008911878707740736) (lf 107762877497376) (lf 1433745)) (node (lf 11879702695) (lf 8412724198492798189612) (lf 11879702695) (lf 11879702695)) (node (lf 50033349713947) (lf 125351439925338) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 7231862342004387381256) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 864785690750451736) (lf 909828291207708714) (lf 13745439023113)) (node (lf 11732696719070832476190) (lf 1144037459110920244) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029942616135) (lf 16845471756) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408201) (lf 7010456379322219577356) (lf 3408201) (lf 3408201))) (node (node (lf 14966579355) (lf 123151745499160) (lf 14966579355) (lf 14966579355)) (node (lf 6912794691) (lf 15435907174) (lf 6912794691) (lf 6912794691)) (node (lf 15906480301) (lf 1130522264463933472) (lf 15906480301) (lf 15906480301)) (node (lf 3441021) (lf 6272586620770541846548) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122439) (lf 136347495333899) (lf 882806692101259286) (lf 1122439)) (node (lf 58827831861283) (lf 1026915279751774252) (lf 58827831861283) (lf 58827831861283)) (node (lf 1071978770998051014) (lf 1008916274808094792) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1121531563521802424) (lf 16846274670) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214731785) (lf 123154362794068) (lf 828755800930730020) (lf 2214731785)) (node (lf 106114751783085) (lf 15033172020) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862815) (lf 9150621013826612281444) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195163) (lf 6494019600652427411464) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897477251082) (lf 123151745187864) (lf 8781695110963702595632) (lf 85232590957989897477251082)) (node (lf 175926223028256) (lf 139650460008506) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076843046387410583718) (lf 1130514567077117972) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 8560027917512914272268) (lf 3359067) (lf 3359067))) (node (node (lf 106113677893777) (lf 7527046286976412385308) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745221) (lf 102260621869114) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654017433774) (lf 1130500274633703462) (lf 139654017433774) (lf 139654017433774)) (node (lf 1105944) (lf 7305649324896429572116) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 286739) (lf 85771235524636) (lf 12349243412) (lf 286739)) (node (lf 11476983971) (lf 123155772080156) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874296242312) (lf 9371846814931498893376) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 679987) (lf 101166881873968) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 15301927012) (lf 6272613645666841002010) (lf 1269899)) (node (lf 90673421184014633310388236) (lf 7527136367765052981292) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12618104422856315781190) (lf 8486529206778466173004) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 14093884496544902529118) (lf 81372987424776) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403111059) (lf 1117015862219309152) (lf 118758262374436) (lf 10403111059)) (node (lf 16644571321) (lf 109957203165236) (lf 16644571321) (lf 16644571321)) (node (lf 123709823844512) (lf 1130491476527284232) (lf 123709823844512) (lf 123709823844512)) (node (lf 3309867) (lf 7453376393276635529224) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682651) (lf 1144016568389681176) (lf 1071978769453793374) (lf 121506840682651)) (node (lf 15235326147) (lf 123158993305676) (lf 15235326147) (lf 15235326147)) (node (lf 136904835915977) (lf 1130534358420930582) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 107761535320076) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 1008900880973791243) (lf 127553281785876) (lf 1335443)) (node (lf 125905692565637) (lf 900805693018800156) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263322349706) (lf 1008911876761583680) (lf 113263322349706) (lf 113263322349706)) (node (lf 9224480056518695862450) (lf 2056376) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552966797) (lf 1008908580441292858) (lf 6494001599448057430048) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 9150503889449974857772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972287513) (lf 1035953265466703956) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227907) (lf 6051252706886319079432) (lf 3227907) (lf 3227907))) (node (node (lf 10470203538) (lf 900805692213133336) (lf 8191246172719034187814) (lf 10470203538)) (node (lf 1126004372998078634) (lf 126450682986548) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678076773038304034852) (lf 1130485979237498892) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522875) (lf 7453151215494289850380) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 1026932871938015256) (lf 122059347443786) (lf 4228128799)) (node (lf 125907840344261) (lf 868442) (lf 125907840344261) (lf 125907840344261)) (node (lf 893035) (lf 1130531060154433562) (lf 893035) (lf 893035)) (node (lf 3375481) (lf 6124994653782087483412) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 5637570571) (lf 7969732112650693017622) (lf 11074084997)) (node (lf 3288653833) (lf 9371954881531346681884) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 1008916274136907848) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 1130514570432561222) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695883) (lf 1144019866924613643) (lf 118757993938976) (lf 1695883)) (node (lf 12819226795) (lf 9150611975841031946284) (lf 12819226795) (lf 12819226795)) (node (lf 12765696388194831515674) (lf 1144040757645852762) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293453) (lf 7969732104954111623176) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 94564040146968) (lf 12349472816) (lf 48929945346057)) (node (lf 140200686117023) (lf 1117019159478976564) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029808136231) (lf 693635714730115092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 8191048000041778364428) (lf 3375437) (lf 3375437))) (node (node (lf 8191210140627843104918) (lf 139646433181720) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 927851487757353094) (lf 17046683754) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523735147) (lf 1130496975964553252) (lf 8523735147) (lf 8523735147)) (node (lf 3359103) (lf 6051252713483388846100) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 12482723851) (lf 1044936278686892054) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1144008871808237612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586627) (lf 9150611991234194735176) (lf 6107586627) (lf 6107586627)) (node (lf 1007723) (lf 5460866824533992112136) (lf 1007723) (lf 1007723))) (node (node (lf 10805715085) (lf 7114227723) (lf 7231916400593078714404) (lf 10805715085)) (node (lf 97318457409680) (lf 16643981364) (lf 97318457409680) (lf 97318457409680)) (node (lf 1144037465621381278) (lf 1117019159479009382) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375389) (lf 828759097586614280) (lf 3375389) (lf 3375389))) (node (node (lf 102814874558611) (lf 136347495333912) (lf 999906881764573252) (lf 102814874558611)) (node (lf 106115691389089) (lf 12885639232) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047274597) (lf 1130534358286712852) (lf 7047274597) (lf 7047274597)) (node (lf 3490139) (lf 7010528436916257636364) (lf 3490139) (lf 3490139))) (node (node (lf 864779649745649808) (lf 9150359765465805717532) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12101532535098123534404) (lf 1035930175722438714) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 202317522370664) (lf 1130512369261789222) (lf 202317522370664) (lf 202317522370664)) (node (lf 105562444922904) (lf 8191093040436098662420) (lf 105562444922904) (lf 105562444922904))))) (node (node (node (node (lf 1106053) (lf 85770967351324) (lf 1071957876316946452) (lf 1106053)) (node (lf 15235113123) (lf 139648446742556) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 9150503900445091135552) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 1130512369932877872) (lf 2007267) (lf 2007267))) (node (node (lf 42333143965709) (lf 868359) (lf 7969732114849716273178) (lf 42333143965709)) (node (lf 97318390292645) (lf 8486367059599694495788) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973385289) (lf 1035940071595622476) (lf 5973385289) (lf 5973385289)) (node (lf 140204310388959) (lf 5903633718300100444168) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 1117018061242564708) (lf 828759099599880230) (lf 14161240211)) (node (lf 1531963) (lf 109958276907060) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 1130500272620437512) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 8560181037701221892104) (lf 3457325) (lf 3457325))) (node (node (lf 88521223348365) (lf 105559156588568) (lf 122058944790596) (lf 88521223348365)) (node (lf 14161633475) (lf 136353133035596) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 1130496975293464602) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457387) (lf 8560181039900245147660) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 1116987273641295879) (lf 8781623037976501747732) (lf 1089541)) (node (lf 125355399856260) (lf 9150503880653881835548) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495254455082893324) (lf 9150620994035402981440) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 958517) (lf 138004682702958) (lf 958517) (lf 958517))) (node (node (lf 7527046286980976582794) (lf 1116994970222804999) (lf 96767761055776) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 94565114216492) (lf 7449485359) (lf 7449485359)) (node (lf 66526426767385) (lf 1144040757645852756) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293443) (lf 7305631303900850290696) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 1008892084880637976) (lf 8191327237512327004198) (lf 1237015)) (node (lf 1564735) (lf 123151745499188) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1130494775330652172) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 6272568601973985820684) (lf 3375425) (lf 3375425))) (node (node (lf 4228112407) (lf 1144026463994478616) (lf 127558247841886) (lf 4228112407)) (node (lf 1026932878649893058) (lf 126458870415456) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 893029) (lf 1130496975696117792) (lf 893029) (lf 893029)) (node (lf 3473785) (lf 7453160227091591118868) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221601413) (lf 123154362794036) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 7046832165) (lf 9372062967922403770396) (lf 7046832165) (lf 7046832165)) (node (lf 7449731143) (lf 1117002666804412488) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 1130534361642156102) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 1035937874518523976) (lf 8560262115688654241824) (lf 1433759)) (node (lf 16040583343) (lf 1116987273641803820) (lf 16040583343) (lf 16040583343)) (node (lf 123160135041180) (lf 8486529217773582450784) (lf 123160135041180) (lf 123160135041180)) (node (lf 3260687) (lf 6494001586253917896712) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233353) (lf 94565113888792) (lf 7969876242132420296752) (lf 48930482233353)) (node (lf 1144019871287689390) (lf 105565599039546) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 131407277777095) (lf 1130493676355878932) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 6272613637970259607564) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293661) (lf 1144037459110920216) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 9150449853951027707962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833871) (lf 1130511269615927332) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473791) (lf 7305631310497920057364) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79791760533807327459983364) (lf 13422878792) (lf 7969885235038023893014) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 11543461932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308436063486623812) (lf 1144024264971468872) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056379) (lf 6272523563778688778248) (lf 2056379) (lf 2056379))) (node (node (lf 11879587985) (lf 136348770959444) (lf 8781442902787499622436) (lf 11879587985)) (node (lf 1466419) (lf 1116994970222805044) (lf 1466419) (lf 1466419)) (node (lf 193520556818520) (lf 137998105485324) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178785) (lf 8560081958509419560968) (lf 3178785) (lf 3178785))) (node (node (lf 837755303000948874) (lf 13422362648) (lf 999907981276201030) (lf 837755303000948874)) (node (lf 106115624272032) (lf 139650862661696) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047274569) (lf 1130494776001740822) (lf 7047274569) (lf 7047274569)) (node (lf 3408225) (lf 7969759128750899150860) (lf 3408225) (lf 3408225))) (node (node (lf 1008911880453062800) (lf 918820090991247388) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 110514274869385) (lf 9371954898024021098554) (lf 110514274869385) (lf 110514274869385)) (node (lf 974965) (lf 1130531060959739942) (lf 974965) (lf 974965)) (node (lf 9328820248) (lf 7969741118750436147220) (lf 9328820248) (lf 9328820248))))) (node (node (node (node (lf 1597573) (lf 1035913685531148316) (lf 8560172037099036901396) (lf 1597573)) (node (lf 29140078338083) (lf 837755299711893532) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291179273090748661770) (lf 1116998268757901376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 1130525564072607792) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 16644104312) (lf 12349292570) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 900814489514475564) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967257) (lf 9372062994310682837068) (lf 8120967257) (lf 8120967257)) (node (lf 1148555360443678942) (lf 828744803935240200) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 46732801122323) (lf 136348502524010) (lf 8560081975002093977638) (lf 46732801122323)) (node (lf 11585104751532957909034) (lf 1008918473160097844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007331) (lf 1130514566271811592) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 127552476479496) (lf 3424565) (lf 3424565))) (node (node (lf 720662262378037388) (lf 109956800512024) (lf 8560289157077627813956) (lf 720662262378037388)) (node (lf 46734412161093) (lf 15301640276) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076801099) (lf 1130511268944838682) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441009) (lf 8560199054298754662412) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630585349) (lf 425995) (lf 828750302432985110) (lf 4630585349)) (node (lf 95668720124038) (lf 85769021194268) (lf 95668720124038) (lf 95668720124038)) (node (lf 130305886822541) (lf 9372062987713613070400) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523817079) (lf 16845881406) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 918839882200645643) (lf 12349341728) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1035922479141044268) (lf 4228243495) (lf 4228243495)) (node (lf 16644776136) (lf 1026943867054456922) (lf 16644776136) (lf 16644776136)) (node (lf 3178761) (lf 6125057697579801018376) (lf 3178761) (lf 3178761))) (node (node (lf 10134634630) (lf 1116978477548142616) (lf 828759099868315690) (lf 10134634630)) (node (lf 69823216705583) (lf 136347495645236) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003056068993060733092) (lf 1130507969470382092) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3547567) (lf 6051225687487578062860) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 126450682986520) (lf 8781695136252470034526) (lf 12819112095)) (node (lf 1026932878448541828) (lf 126459138850916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693613) (lf 1130511269347491872) (lf 7315693613) (lf 7315693613)) (node (lf 3219847) (lf 8781325800401094754324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 126452897726516) (lf 7969759134248457289750) (lf 73735)) (node (lf 1400875) (lf 918828887084269612) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 109958277054536) (lf 16040714443) (lf 16040714443)) (node (lf 136905775325369) (lf 1130534361910591562) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187857) (lf 112159515033676) (lf 91270471270436) (lf 1187857)) (node (lf 4362477613) (lf 13422362676) (lf 4362477613) (lf 4362477613)) (node (lf 8523620447) (lf 9371981940512506298464) (lf 8523620447) (lf 8523620447)) (node (lf 3227927) (lf 91268592222216) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 109955995041816) (lf 118759067680816) (lf 50029725442067)) (node (lf 1144019321196232862) (lf 123157785346106) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407143297191) (lf 138001058529300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 7969714092754625363980) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919820312) (lf 1144040757645852696) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 40136939708425) (lf 8486403096093294919738) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 972867687720615972) (lf 140203773452463) (lf 140203773452463)) (node (lf 85763786211339) (lf 8560009907512451268628) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 109960357789828) (lf 688139) (lf 118757322850326) (lf 109960357789828)) (node (lf 837765199679471754) (lf 11543593004) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308436063486509076) (lf 112157300260940) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007277) (lf 7969624018563054534664) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 7114276875) (lf 999900283352629284) (lf 1812111379)) (node (lf 12550824099) (lf 105559156588596) (lf 12550824099) (lf 12550824099)) (node (lf 123710025212121) (lf 138000521404464) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211559) (lf 909828288926007304) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236557) (lf 15033171992) (lf 999910180299456586) (lf 18143888236557)) (node (lf 4765294659) (lf 123158724870216) (lf 4765294659) (lf 4765294659)) (node (lf 7047258185) (lf 1130507970141470742) (lf 7047258185) (lf 7047258185)) (node (lf 3375461) (lf 828759097855049740) (lf 3375461) (lf 3375461))) (node (node (lf 3422871587) (lf 1035913683047710748) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906181) (lf 9371981919621785370682) (lf 128107668906181) (lf 128107668906181)) (node (lf 974947) (lf 1130507971483648042) (lf 974947) (lf 974947)) (node (lf 123154631229464) (lf 7969759133148945661972) (lf 123154631229464) (lf 123154631229464)))))) (node (node (node (node (node (lf 286725) (lf 139647037456408) (lf 855785094202769428) (lf 286725)) (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 8265042170506912530496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007667) (lf 1130525563669954602) (lf 1007667) (lf 1007667))) (node (node (lf 352267) (lf 15033491552) (lf 8781623039076013375510) (lf 352267)) (node (lf 24741897609229) (lf 8412553061706957799468) (lf 24741897609229) (lf 24741897609229)) (node (lf 5570617367) (lf 8486511192379956658252) (lf 5570617367) (lf 5570617367)) (node (lf 69826975227967) (lf 6124985639985762959368) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10403094675) (lf 1117015860944044039) (lf 8560172045895129923620) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1144019866924613684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1013431976714764448) (lf 1130484879457419272) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522857) (lf 1071957875511640072) (lf 3522857) (lf 3522857))) (node (node (lf 1279039888305586188) (lf 17046683672) (lf 999917876880851032) (lf 1279039888305586188)) (node (lf 13356277955) (lf 139651399532616) (lf 13356277955) (lf 13356277955)) (node (lf 860233) (lf 1130522263792844822) (lf 860233) (lf 860233)) (node (lf 3539301) (lf 999900281742016524) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204363) (lf 11543863340) (lf 111060607123476) (lf 1204363)) (node (lf 29140078338053) (lf 864776897476165660) (lf 29140078338053) (lf 29140078338053)) (node (lf 927853687049044106) (lf 105560230543424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 138002266783818) (lf 1859795) (lf 1859795))) (node (node (lf 95118293049477) (lf 918836583665713163) (lf 828752502127362080) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 8265060173910305767468) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287332425) (lf 1026943867054456916) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 5903651732698609958920) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122309) (lf 774704900767711256) (lf 7969876236634862157862) (lf 46732801122309)) (node (lf 105015911276699) (lf 6040485940) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 1130534357481406472) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 6124985642184786214924) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 112155823800344) (lf 8191327255104513048646) (lf 1302559)) (node (lf 112713432342723) (lf 15033172058) (lf 112713432342723) (lf 112713432342723)) (node (lf 109412288176133265261412394) (lf 16845586458) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359091) (lf 8781650055176219508748) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 109960223064116) (lf 6493992586751244533782) (lf 4630814725)) (node (lf 3288653861) (lf 1035913683048022044) (lf 3288653861) (lf 3288653861)) (node (lf 8707854107422429315212) (lf 9150503904843137646664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974951) (lf 16845930564) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 1008911876090232843) (lf 8560172043696106668064) (lf 1695889)) (node (lf 12819243183) (lf 1008900881645305900) (lf 12819243183) (lf 12819243183)) (node (lf 12765696389844703002698) (lf 1144039658134208602) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 7305649318299359805448) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 900814488306286616) (lf 12349423658) (lf 48929945346069)) (node (lf 106115691405471) (lf 125351439925300) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029942616103) (lf 1130525561656688652) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 7453178237092054122508) (lf 3457353) (lf 3457353))) (node (node (lf 12819095703) (lf 125351037190168) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 136354877866086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307430383788) (lf 1130525562998865952) (lf 130307430383788) (lf 130307430383788)) (node (lf 3473789) (lf 828747003763834900) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1237127) (lf 139647037456436) (lf 12349259798) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1035922479140732972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 696403) (lf 9150593976835685220424) (lf 696403) (lf 696403)) (node (lf 1121530463204868280) (lf 1130525566756962392) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3288473609) (lf 123154631229524) (lf 7969759141945038684196) (lf 3288473609)) (node (lf 106114751766673) (lf 15301640244) (lf 106114751766673) (lf 106114751766673)) (node (lf 139653010940110) (lf 9371981942711529554020) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244315) (lf 828755799051681800) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 125351036878872) (lf 12752191550) (lf 85232590957989897410068490)) (node (lf 1441187619047604256) (lf 109964048269376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870068535266164902) (lf 9933119508) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 7453232280287582666764) (lf 3391835) (lf 3391835))) (node (node (lf 123705863938193) (lf 774704903452196892) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 102261695610938) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712428351662) (lf 138001058676774) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 1138712) (lf 7453223277486374420500) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 548883) (lf 10470088732) (lf 972878684514615316) (lf 548883)) (node (lf 12013854883) (lf 126454307012636) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 918839883140268096) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 101166881923120) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1400971) (lf 15436144742) (lf 828750302701420570) (lf 1400971)) (node (lf 11068532859376786292748) (lf 864785692495446060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104422856315781142) (lf 1026932872340865100) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 14093884496544902529086) (lf 7969660047360073564168) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013723795) (lf 1144037459110920203) (lf 127554355527716) (lf 12013723795)) (node (lf 16644571321) (lf 1008916274136809524) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 1130493675550572552) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 108860778528776) (lf 3375405) (lf 3375405))) (node (node (lf 86322065875085) (lf 900825483422728216) (lf 1071984267011932264) (lf 86322065875085)) (node (lf 13624729795) (lf 125358016593996) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899593) (lf 1130491477735243802) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359083) (lf 7453376395475658784780) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 1026915279751708683) (lf 130851816718356) (lf 1597587)) (node (lf 94569074278532) (lf 918820091528314908) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 9150593972437638709312) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 134704671424600) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 1026922976333217803) (lf 7305658338692754096160) (lf 6346382602072256233604)) (node (lf 1433647) (lf 94564040474668) (lf 1433647) (lf 1433647)) (node (lf 66526426865689) (lf 1117018059967332436) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 6125039683181291503624) (lf 3252619) (lf 3252619))) (node (node (lf 10000416900) (lf 918820090991050776) (lf 8560181054193896308774) (lf 10000416900)) (node (lf 1126004372998078618) (lf 7114227764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108474425541) (lf 1130488178260787212) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244351) (lf 81373255860236) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 1035940071326973976) (lf 122060286967896) (lf 2080595991)) (node (lf 112713432342661) (lf 16643981402) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742821) (lf 1130534358689366042) (lf 7315742821) (lf 7315742821)) (node (lf 3408249) (lf 6272568606372032331796) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 9328820276) (lf 8560027923010472411158) (lf 13221568645)) (node (lf 7046832167) (lf 1035913683316555804) (lf 7046832167) (lf 7046832167)) (node (lf 6375989323) (lf 1026930672914825288) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 16845946950) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 109960223162440) (lf 122056528871456) (lf 1302663)) (node (lf 16040452267) (lf 9371972904725949218860) (lf 16040452267) (lf 16040452267)) (node (lf 15101305037) (lf 136347495776346) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 8560027915313891016712) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 1008900880973791256) (lf 1044936280431722544) (lf 18143619751945)) (node (lf 140200551866543) (lf 136347495776308) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 1130488178797658132) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 8781343810401557757964) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 1026943867054456856) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 139654620758136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960527) (lf 1130500274499485732) (lf 7449960527) (lf 7449960527)) (node (lf 3383707) (lf 6125039689778361270292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1677860873) (lf 12483387450) (lf 107762206408726) (lf 1677860873)) (node (lf 102816082665643) (lf 109962706092076) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107586579) (lf 9371972920119112007752) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 5682227753418909384712) (lf 1007707) (lf 1007707))) (node (node (lf 11879456909) (lf 136347495596039) (lf 7305703376888051138596) (lf 11879456909)) (node (lf 864788446912544912) (lf 17046683700) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144037465621381278) (lf 1144040757645885542) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440925) (lf 7305703361494888349704) (lf 3440925) (lf 3440925))) (node (node (lf 6862900449933387776138) (lf 139646432870424) (lf 1071964475802632260) (lf 6862900449933387776138)) (node (lf 106115691323553) (lf 123158187999296) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 1130488178931875862) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 7305676342096147333132) (lf 3539291) (lf 3539291))) (node (node (lf 1008894837821505680) (lf 10469408796) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12101532535098123517960) (lf 102261695660090) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1657385143260479536) (lf 1130514568285077542) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 109960223064088) (lf 8560027921910960783380) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 1138821) (lf 85771235786780) (lf 7453367392674450538516) (lf 1138821)) (node (lf 8338730055520019054755) (lf 7084387479601361141788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 9371864829330008408128) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007219) (lf 1130514568956166192) (lf 2007219) (lf 2007219))) (node (node (lf 42333143932933) (lf 1106026) (lf 6494019610548032061466) (lf 42333143932933)) (node (lf 97318390292621) (lf 864785693569187884) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120901717) (lf 9371981929517390020684) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388927) (lf 6051207670890045292552) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 1144039658134208523) (lf 7305703377987562766374) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 1144024264971190324) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504023779) (lf 138001058430984) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 8781541966586139164680) (lf 3522861) (lf 3522861))) (node (node (lf 121506840682645) (lf 1026926274868150296) (lf 127556503011396) (lf 121506840682645)) (node (lf 15235375299) (lf 139651667968076) (lf 15235375299) (lf 15235375299)) (node (lf 136355080077512) (lf 1130500273828397082) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539307) (lf 111060070252556) (lf 3539307) (lf 3539307)))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 6051252714582900473878) (lf 872488965)) (node (lf 1026915284114751620) (lf 85767947452444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254455082844172) (lf 9371981922920320254016) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2040053) (lf 1130511271360757822) (lf 2040053) (lf 2040053))) (node (node (lf 7527046286980775231620) (lf 1116994971498381370) (lf 7969786161343779700768) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 1116987273641623596) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930377) (lf 136347495776340) (lf 136904298930377) (lf 136904298930377)) (node (lf 3482023) (lf 87970057289736) (lf 3482023) (lf 3482023))) (node (node (lf 10256524826167014998022) (lf 1026906483658555416) (lf 8560289140584953397286) (lf 10256524826167014998022)) (node (lf 35738356244527) (lf 125351037190196) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474179749) (lf 1130496974353940492) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 6493929530858903093260) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 6040485912) (lf 130856782774366) (lf 6375858207)) (node (lf 918844288368394372) (lf 15033253984) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893005) (lf 1130500274231050272) (lf 893005) (lf 893005)) (node (lf 3506553) (lf 7969669061156398088212) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074183301) (lf 123154631229492) (lf 91269531746326) (lf 11074183301)) (node (lf 7046733833) (lf 11543150636) (lf 7046733833) (lf 7046733833)) (node (lf 7449862223) (lf 1144024264971288648) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988130267224) (lf 13556949066) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695903) (lf 109960223342664) (lf 6494001601647080685604) (lf 1695903)) (node (lf 8781505959783715651750) (lf 1144008871808679980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1826911) (lf 1026943867457142880) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 828753600028393480) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421438472) (lf 1116987273641295896) (lf 108863462883376) (lf 10330573015638421438472)) (node (lf 1144019871287689374) (lf 109963645616186) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 131407277777063) (lf 1130494775867523092) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 828750301761896460) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293657) (lf 1035953265466703896) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 9371810782835944980538) (lf 1646665) (lf 1646665)) (node (lf 69826438324303) (lf 1130512369127571492) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506559) (lf 7453205263087864905748) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79174032212100) (lf 13690830859) (lf 8560181045397803286550) (lf 79174032212100)) (node (lf 783720904639398026) (lf 123156845821996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308436063486623764) (lf 112156226519116) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 208915397509228) (lf 6493884492663606050824) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 792721505079361672) (lf 139647037456468) (lf 855785095276511268) (lf 792721505079361672)) (node (lf 3959857203) (lf 900825483422728244) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401457315872) (lf 137998776573974) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211553) (lf 8781442887394336833544) (lf 3211553) (lf 3211553))) (node (node (lf 837756402512576650) (lf 13690830872) (lf 1044943977549987910) (lf 837756402512576650)) (node (lf 106115624206496) (lf 112163608428616) (lf 106115624206496) (lf 106115624206496)) (node (lf 860263) (lf 1130496975025029142) (lf 860263) (lf 860263)) (node (lf 3440993) (lf 8191120057635816423436) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 85767544537116) (lf 1335331) (lf 1335331)) (node (lf 128107668906183) (lf 8486529196882861523002) (lf 128107668906183) (lf 128107668906183)) (node (lf 958563) (lf 1130534359494672422) (lf 958563) (lf 958563)) (node (lf 6039994379) (lf 8191102047635353419796) (lf 6039994379) (lf 6039994379))))) (node (node (node (node (lf 1138823) (lf 94567060111404) (lf 108861583835156) (lf 1138823)) (node (lf 3557138469) (lf 9150422815860589019164) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385855918090) (lf 1144019866924777536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 1130531061630828592) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 16643981323) (lf 107762474844186) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 900814490588217388) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510288921) (lf 123151745499220) (lf 6510288921) (lf 6510288921)) (node (lf 1148555360443678910) (lf 82472499068936) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 29139004497941) (lf 136348770959466) (lf 12349390886) (lf 29139004497941)) (node (lf 11585104751532957909018) (lf 1035940071326974004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1035953273856082082) (lf 16845438984) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473717) (lf 8191327221019652587528) (lf 3473717) (lf 3473717))) (node (node (lf 990879889489084564) (lf 1008916274136809496) (lf 8781695121958818873412) (lf 990879889489084564)) (node (lf 55530505183301) (lf 15435874388) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 1130512368456482842) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 8781559983183671934988) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 1138740) (lf 7969714098252183502870) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1116978477548601372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464516) (lf 8265060189303468556360) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147495) (lf 1130522266477199422) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 105562176651328) (lf 1044936279357980704) (lf 1187979)) (node (lf 7449468967) (lf 94565114265644) (lf 7449468967) (lf 7449468967)) (node (lf 136354476007624) (lf 1035951066443415642) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211529) (lf 6272631650169745866760) (lf 3211529) (lf 3211529))) (node (node (lf 10604437638) (lf 1144000075715018776) (lf 7453277332776530870314) (lf 10604437638)) (node (lf 11732417495893935505438) (lf 139646433181748) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9003074083391570215076) (lf 1130511268005314572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 6125012663782550487052) (lf 3195205) (lf 3195205))) (node (node (lf 14966595743) (lf 7114227736) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878649892996) (lf 15301689444) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315497005) (lf 1130512368859136032) (lf 7315497005) (lf 7315497005)) (node (lf 3375485) (lf 5903651739295679725588) (lf 3375485) (lf 3375485)))) (node (node (node (lf 188423) (lf 7113965579) (lf 828759098526138390) (lf 188423)) (node (lf 58827026571307) (lf 94563637559340) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972615) (lf 1117002666804461640) (lf 14966972615) (lf 14966972615)) (node (lf 136904835801273) (lf 16846094424) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 1117004865827602439) (lf 7969741127546529169444) (lf 1140957193)) (node (lf 401453) (lf 13690830900) (lf 401453) (lf 401453)) (node (lf 8523604059) (lf 1117015860944126048) (lf 8523604059) (lf 8523604059)) (node (lf 3277079) (lf 7969741112153366380552) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 112155286732824) (lf 127555160834096) (lf 50031738724379)) (node (lf 1581121) (lf 126456320278586) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 1130507970007253012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408215) (lf 828752500785184780) (lf 3408215) (lf 3408215))) (node (node (lf 106113677910173) (lf 774704901304713244) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745223) (lf 918836584605384762) (lf 57730333745223) (lf 57730333745223)) (node (lf 139654017630414) (lf 1130525563267301412) (lf 139654017630414) (lf 139654017630414)) (node (lf 85771235328024) (lf 6125057704176870785044) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 109960827576454) (lf 1138772) (lf 122055857782806) (lf 109960827576454)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 6376071239) (lf 1117004865827668044) (lf 6376071239) (lf 6376071239)) (node (lf 1941725) (lf 5534689829625983565832) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 136347495645195) (lf 1044936279626416164) (lf 1812127763)) (node (lf 12550824083) (lf 1008911876090232884) (lf 12550824083) (lf 12550824083)) (node (lf 123710025212065) (lf 138001460928574) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227943) (lf 12349145096) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 15301640216) (lf 14497022040) (lf 15944730714125)) (node (lf 5033730115) (lf 125357748158536) (lf 5033730115) (lf 5033730115)) (node (lf 860261) (lf 1130511268676403222) (lf 860261) (lf 860261)) (node (lf 3391845) (lf 7453277316283856453644) (lf 3391845) (lf 3391845))) (node (node (lf 6644097059) (lf 1116978477548339228) (lf 6644097059) (lf 6644097059)) (node (lf 119310502109321) (lf 1144016568390074426) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 1130511270018580522) (lf 974931) (lf 974931)) (node (lf 125353386082328) (lf 828759098391920660) (lf 125353386082328) (lf 125353386082328)))))) (node (node (node (node (node (lf 548869) (lf 85770967089180) (lf 891813891221798932) (lf 548869)) (node (lf 12013838499) (lf 10469670940) (lf 12013838499) (lf 12013838499)) (node (lf 1044945627757707400) (lf 8412616123096857378880) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811091) (lf 1130531061228175402) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 15033171979) (lf 6051252716781923729434) (lf 614411)) (node (lf 26941055082509) (lf 9150422824656682041388) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375923735) (lf 1008918473831350348) (lf 6375923735) (lf 6375923735)) (node (lf 69826975096895) (lf 6493920521460625080328) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013707411) (lf 1117015861950873696) (lf 108862657576996) (lf 12013707411)) (node (lf 1387172460461588500) (lf 918844280247222324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709958095008) (lf 1130485978969063432) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195179) (lf 107761266884616) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397525) (lf 102260621656088) (lf 1071975470918910040) (lf 88521223397525)) (node (lf 13624713411) (lf 13690896460) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 1130525562327777302) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408231) (lf 7453340366678639755276) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335435) (lf 900814492534374444) (lf 7969903248337021779988) (lf 1335435)) (node (lf 55528894341157) (lf 9150449837458353291292) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263389532298) (lf 1116998268757950528) (lf 113263389532298) (lf 113263389532298)) (node (lf 1859763) (lf 2007224) (lf 1859763) (lf 1859763))) (node (node (lf 112710479093893) (lf 102263910203450) (lf 7969732118148251156512) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 8412634126500250615852) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769429) (lf 123152416637012) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 6493947543058389352456) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 10469212184) (lf 108862791794726) (lf 85771907383428)) (node (lf 105015911211163) (lf 123151745450036) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678058756990325784612) (lf 666609718919331852) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 6272559594774731063308) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 112156226453528) (lf 8560289158177139441734) (lf 2214846491)) (node (lf 125907571876035) (lf 15301640282) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288167125515646877738) (lf 1130522264061280282) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424627) (lf 5903633724897170210836) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9463472261) (lf 112155286732811) (lf 828752501456273430) (lf 9463472261)) (node (lf 2617548809) (lf 1116978477548650524) (lf 2617548809) (lf 2617548809)) (node (lf 1062970472097415308) (lf 9371864833728054919240) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114800375) (lf 1130522266879852612) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302667) (lf 1026926274868150283) (lf 108862389141536) (lf 1302667)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 12765696389844703002650) (lf 126450951569498) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244301) (lf 7453223270889304653832) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 918828887084204056) (lf 882806693846089776) (lf 18143619768329)) (node (lf 140200686117051) (lf 1117018059967332404) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731273252903) (lf 1130534357749841932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 84671790792716) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 7114276888) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 139653412798566) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 1130534359092019232) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 84672327663636) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1368199) (lf 139646432870411) (lf 972878684648833046) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 94565113954348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 9371954905720602493000) (lf 6107603027) (lf 6107603027)) (node (lf 2056315) (lf 1130534363252768862) (lf 2056315) (lf 2056315))) (node (node (lf 3288604689) (lf 125353386082388) (lf 8560054952304818077732) (lf 3288604689)) (node (lf 864788446912544912) (lf 15435874356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123160269275294) (lf 1117018059967381604) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277083) (lf 7305676339897124077576) (lf 3277083) (lf 3277083))) (node (node (lf 87421711769747) (lf 126450682724376) (lf 999903583229689918) (lf 87421711769747)) (node (lf 175926222913568) (lf 112163071557696) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 16845537300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 8191102043237306908684) (lf 3440987) (lf 3440987))) (node (node (lf 123708011454621) (lf 774704903854850076) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 1116994970223018042) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712428351662) (lf 1130507971215212582) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 102258473893899) (lf 90169885884436) (lf 102258473893899) (lf 102258473893899))))) (node (node (node (node (lf 548899) (lf 10469212171) (lf 999900282278887444) (lf 548899)) (node (lf 15235080355) (lf 10469851164) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 8412634137495366893632) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 1130507971886301232) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 15435874315) (lf 87971265249306) (lf 1663115)) (node (lf 11068532857727317475340) (lf 8265006130714777223212) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1777753) (lf 9150611993433217990732) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 8191020976244990836744) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 1035953267949748324) (lf 8191327236412815376420) (lf 14161207443)) (node (lf 2031801) (lf 1026930672914726964) (lf 2031801) (lf 2031801)) (node (lf 6913040483) (lf 1130494775062216712) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 7969885227341442498568) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230805) (lf 918839882200645656) (lf 108864805060676) (lf 121506572230805)) (node (lf 14161600707) (lf 126457528238156) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 1130493676758532122) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 108861046964236) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 1026915282369413164) (lf 8191327227616722354196) (lf 1597603)) (node (lf 125355869642914) (lf 918820091930968092) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 1026926275271098432) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 138003608961118) (lf 958565) (lf 958565))) (node (node (lf 7526974222789667537028) (lf 102261695397895) (lf 7969741125347505913888) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1008900880974118956) (lf 3288719403) (lf 3288719403)) (node (lf 53332287234073) (lf 1144039658134208596) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 6493974564656153624584) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 85767544340504) (lf 118758396592166) (lf 85771907383428)) (node (lf 1126004372998013082) (lf 136347495596084) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 128108474425509) (lf 1130491476795719692) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277119) (lf 7969660049559096819724) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 112157300195352) (lf 127557845188696) (lf 4228112411)) (node (lf 125907571875973) (lf 17046683738) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742797) (lf 1130493677161185312) (lf 7315742797) (lf 7315742797)) (node (lf 3424633) (lf 6493929535256949604372) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 6040223755) (lf 8781388851895389683734) (lf 10000375941)) (node (lf 7046750217) (lf 9371981903129110954012) (lf 7046750217) (lf 7046750217)) (node (lf 7449731147) (lf 1035937872303784008) (lf 7449731147) (lf 7449731147)) (node (lf 13872496543863466164312) (lf 1130525565549002822) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433735) (lf 1008916276754251848) (lf 127554087092256) (lf 1433735)) (node (lf 12819226791) (lf 1035922479409578028) (lf 12819226791) (lf 12819226791)) (node (lf 15101304989) (lf 139646433312858) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 8781388844198808289288) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233365) (lf 1026915279751708696) (lf 7305793455477668479024) (lf 48930482233365)) (node (lf 140200551866527) (lf 139646433312820) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 720657312494387220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 6051252709085342334988) (lf 3490125) (lf 3490125))) (node (node (lf 35736342732825) (lf 1035951066443415576) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035937878814244998) (lf 864793389076840506) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735143) (lf 138001058660388) (lf 8523735143) (lf 8523735143)) (node (lf 3408255) (lf 6272613642368306118676) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4899086345) (lf 12886007872) (lf 8560172038198548529174) (lf 4899086345)) (node (lf 102815948431523) (lf 112161729380396) (lf 102815948431523) (lf 102815948431523)) (node (lf 14161559698) (lf 1035937872572366920) (lf 14161559698) (lf 14161559698)) (node (lf 1007675) (lf 5903588682303826657288) (lf 1007675) (lf 1007675))) (node (node (lf 10805715081) (lf 136348502523988) (lf 7969786163542802956324) (lf 10805715081)) (node (lf 105564995960976) (lf 900822184887795764) (lf 105564995960976) (lf 105564995960976)) (node (lf 139652943691934) (lf 9372063008604333998182) (lf 139652943691934) (lf 139652943691934)) (node (lf 3490077) (lf 96766150443016) (lf 3490077) (lf 3490077))) (node (node (lf 711654513434574986) (lf 12482723864) (lf 13289062470) (lf 711654513434574986)) (node (lf 106115288670369) (lf 12885770304) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274597) (lf 1130491477466808342) (lf 7047274597) (lf 7047274597)) (node (lf 3277151) (lf 7453250294686092181516) (lf 3277151) (lf 3277151))) (node (node (lf 1008911880453079196) (lf 864776894657495068) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119310502125765) (lf 1144016568389943354) (lf 119310502125765) (lf 119310502125765)) (node (lf 202317522370608) (lf 16845684774) (lf 202317522370608) (lf 202317522370608)) (node (lf 112155286503435) (lf 6494001592850987663380) (lf 112155286503435) (lf 112155286503435))))) (node (node (node (node (lf 1204357) (lf 85767946993675) (lf 107762072190996) (lf 1204357)) (node (lf 1351717) (lf 7527109337371195686940) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 105559156752448) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 11812167728) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 868363) (lf 7453250302382673575962) (lf 42334217805837)) (node (lf 95119232770189) (lf 9150449846254446313516) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973385241) (lf 1117004865827848268) (lf 5973385241) (lf 5973385241)) (node (lf 140204310257855) (lf 6124994647185017716744) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220629) (lf 126453166194790) (lf 96768163708966) (lf 1220629)) (node (lf 34638576050203) (lf 112155823800372) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 1130507969201946632) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 111059801817096) (lf 3375413) (lf 3375413))) (node (node (lf 121506840682637) (lf 1144019866924613656) (lf 8191327254005001420868) (lf 121506840682637)) (node (lf 1613893) (lf 737364) (lf 1613893) (lf 1613893)) (node (lf 61030211084363) (lf 138001058578458) (lf 61030211084363) (lf 61030211084363)) (node (lf 3285391) (lf 7969903243938975268876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 1144008871808172043) (lf 6125039690877872898070) (lf 1409359877)) (node (lf 125355869642884) (lf 1026906483659014172) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 1116998268758081600) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 1130512370872401982) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 1144016568389681163) (lf 8560081971703559094304) (lf 647185)) (node (lf 4228243499) (lf 1144008871808499756) (lf 4228243499) (lf 4228243499)) (node (lf 15034163400) (lf 139646433312852) (lf 15034163400) (lf 15034163400)) (node (lf 3514795) (lf 7969714090555602108424) (lf 3514795) (lf 3514795))) (node (node (lf 86871553228934) (lf 1035913683047514136) (lf 8781650069469870669862) (lf 86871553228934)) (node (lf 69823350956091) (lf 126450683035700) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074085041039229124) (lf 1130500272888872972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440961) (lf 7453160222693544607756) (lf 3440961) (lf 3440961))) (node (node (lf 10805829787) (lf 123151745450008) (lf 130857453863016) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 136354475212896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892973) (lf 138001058627616) (lf 892973) (lf 892973)) (node (lf 3539321) (lf 8191029990041315360788) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 125351036878859) (lf 7969741119849947774998) (lf 13221666949)) (node (lf 7046832137) (lf 837764092583641132) (lf 7046832137) (lf 7046832137)) (node (lf 13893198023) (lf 1008916274136957000) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 16845979722) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695919) (lf 1026932871938015243) (lf 828753601907441700) (lf 1695919)) (node (lf 1450033) (lf 9372062976718496792620) (lf 1450033) (lf 1450033)) (node (lf 6510338139) (lf 9371972933313251541088) (lf 6510338139) (lf 6510338139)) (node (lf 3162391) (lf 7305658325498614562824) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 1144008871808172056) (lf 7969885249331675054128) (lf 1269787)) (node (lf 9371810785588751483038) (lf 112162668904506) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608413863) (lf 1130496974890811412) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473749) (lf 7453205258689818394636) (lf 3473749) (lf 3473749))) (node (node (lf 87045020344130017658339344) (lf 125351439925272) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166964805) (lf 7527172404258653405242) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291535) (lf 1130514568150859812) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539327) (lf 87970862596116) (lf 3539327) (lf 3539327)))) (node (node (node (lf 900799099506311300) (lf 13691347020) (lf 111060741341206) (lf 900799099506311300)) (node (lf 837765199746654346) (lf 125355869110316) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 102762974708232082422267924) (lf 1008918473160163404) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056429) (lf 7453115184498247565320) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 123154631229530) (lf 882806693040783396) (lf 1204243)) (node (lf 3557187619) (lf 918839882200645684) (lf 3557187619) (lf 3557187619)) (node (lf 193520556818464) (lf 137999716098084) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244321) (lf 882806691161735176) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 688152) (lf 1071965575314260038) (lf 1286173)) (node (lf 106115221553312) (lf 13422461000) (lf 106115221553312) (lf 106115221553312)) (node (lf 8121032807) (lf 1130500273559961622) (lf 8121032807) (lf 8121032807)) (node (lf 3490145) (lf 8560054939110678544396) (lf 3490145) (lf 3490145))) (node (node (lf 2885984291) (lf 85767947190300) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125705) (lf 9371972912422530613306) (lf 119310502125705) (lf 119310502125705)) (node (lf 958547) (lf 1130500274902138922) (lf 958547) (lf 958547)) (node (lf 9328869400) (lf 8560036929110215540756) (lf 9328869400) (lf 9328869400))))) (node (node (node (node (lf 1204359) (lf 94561490010123) (lf 7969885233938512265236) (lf 1204359)) (node (lf 6778363941) (lf 7379562406379015110684) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 1008911876090445888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 1130534360165761072) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136398098442) (lf 16644137080) (lf 8560172040397571784730) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 9371846803936382615596) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120901705) (lf 125351037190228) (lf 8120901705) (lf 8120901705)) (node (lf 1148555360443547838) (lf 7969669054559328321544) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 46731190542357) (lf 139647037456490) (lf 1044936279760633894) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 112157300195380) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 1130522262853320712) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 8560262102494514708488) (lf 3506485) (lf 3506485))) (node (node (lf 990879889489084556) (lf 1026930672914726936) (lf 118760544075846) (lf 990879889489084556)) (node (lf 55531042054213) (lf 868436) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830516477995) (lf 909811794976522266) (lf 58830516477995) (lf 58830516477995)) (node (lf 3482023) (lf 118756651761676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 102263909990452) (lf 8560009908611962896406) (lf 2483134469)) (node (lf 126455045701766) (lf 1144000075715477532) (lf 126455045701766) (lf 126455045701766)) (node (lf 990904631520952460) (lf 8412634141893413404744) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 991351) (lf 1130525565012131902) (lf 991351) (lf 991351))) (node (node (lf 1187975) (lf 105562445086784) (lf 104464342564896) (lf 1187975)) (node (lf 7449600047) (lf 1116987273641672748) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007624) (lf 123152416637018) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227913) (lf 6493992579054663139336) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 94561490010136) (lf 7969786166841337839658) (lf 86871553228934)) (node (lf 96114251527134608856825886) (lf 123152416636980) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9003074085041038983332) (lf 1130512367516958732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 6272586616372495335436) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 136347495596056) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 1130514567882424352) (lf 15906676941) (lf 15906676941)) (node (lf 3391869) (lf 6051225691885624573972) (lf 3391869) (lf 3391869)))) (node (node (node (lf 319495) (lf 9329000500) (lf 96767089967126) (lf 319495)) (node (lf 58827831877675) (lf 94564040212524) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 1144024264971337800) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521933528) (lf 16846143582) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214731789) (lf 1117004867103031372) (lf 8560036937906308562980) (lf 2214731789)) (node (lf 4362477613) (lf 688180) (lf 4362477613) (lf 4362477613)) (node (lf 105785658228184424664121374) (lf 9372063005305799114848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408153) (lf 8560036922513145774088) (lf 3408153) (lf 3408153))) (node (node (lf 85231410240267290920763402) (lf 5637570584) (lf 8191327243009885143088) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 12483117114) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394278) (lf 1130511268542185492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 7453223273088327909388) (lf 3424599) (lf 3424599))) (node (node (lf 123705863954589) (lf 94568469331996) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964745) (lf 8412634134196832010298) (lf 48933166964745) (lf 48933166964745)) (node (lf 139654017630382) (lf 1130534359360454692) (lf 139654017630382) (lf 139654017630382)) (node (lf 9060122648) (lf 6493992585651732906004) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 109960827576452) (lf 1106010) (lf 127553416003606) (lf 109960827576452)) (node (lf 26941055131685) (lf 139649520484396) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376071191) (lf 1035940071327088716) (lf 6376071191) (lf 6376071191)) (node (lf 137455329968348) (lf 5682263782215928414216) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 3422773267) (lf 136348770959450) (lf 7969849213937586257956) (lf 3422773267)) (node (lf 102266595197074) (lf 1035933474257109044) (lf 102266595197074) (lf 102266595197074)) (node (lf 123710025179297) (lf 2056309) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 972878683709308936) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 15435874328) (lf 14899675230) (lf 18143888187405)) (node (lf 5033746499) (lf 126457259802696) (lf 5033746499) (lf 5033746499)) (node (lf 8121032805) (lf 1130512368188047382) (lf 8121032805) (lf 8121032805)) (node (lf 3424613) (lf 7969786150348663422988) (lf 3424613) (lf 3424613))) (node (node (lf 3422904355) (lf 1144000075715215388) (lf 3422904355) (lf 3422904355)) (node (lf 128106595131529) (lf 9372062984415078187066) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 1130512369530224682) (lf 974899) (lf 974899)) (node (lf 126452897726488) (lf 7969786154746709934100) (lf 126452897726488) (lf 126452897726488)))))) (node (node (node (node (node (lf 548871) (lf 85765396856843) (lf 909828289731313684) (lf 548871)) (node (lf 15235063971) (lf 10469720092) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874296258696) (lf 900825485704495168) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 811059) (lf 1130534359763107882) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 15033524320) (lf 6125039693076896153626) (lf 1155211)) (node (lf 11068532859376786292772) (lf 7379562415175108132908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7986733079) (lf 9150593979034708475980) (lf 7986733079) (lf 7986733079)) (node (lf 69826438225983) (lf 828743704423596040) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 1117015860944044043) (lf 7969885242734605287460) (lf 14161191059)) (node (lf 1573049) (lf 109956800512052) (lf 1573049) (lf 1573049)) (node (lf 123709958062240) (lf 1130488177992351752) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244331) (lf 8560172030501967134728) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397517) (lf 1008908577555300376) (lf 1044957171689521246) (lf 88521223397517)) (node (lf 14161584323) (lf 13690945612) (lf 14161584323) (lf 14161584323)) (node (lf 128108608659657) (lf 1130531059885998102) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424615) (lf 7453367388276404027404) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597579) (lf 918828887084204043) (lf 118757188632596) (lf 1597579)) (node (lf 125905692565667) (lf 9371810766343270563868) (lf 125905692565667) (lf 125905692565667)) (node (lf 112163810721930) (lf 1144019866924826688) (lf 112163810721930) (lf 112163810721930)) (node (lf 1728691) (lf 1507451) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 102263910252602) (lf 8560027928508030550048) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 918828889097732140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287332377) (lf 1117015860944044116) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 828747002958528520) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 864776894657298456) (lf 7969885243834116915238) (lf 85771907383428)) (node (lf 102816351084699) (lf 125351037141044) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076771388835266596) (lf 1130484879725854732) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 828743704692031500) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 1008918473160097816) (lf 8781650087062056714310) (lf 2214846487)) (node (lf 125907840311491) (lf 15435874394) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941613) (lf 1130525562596212762) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 6051207677487115059220) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 9060384820) (lf 90170020102166) (lf 10000343173)) (node (lf 7046750245) (lf 1144000075715526684) (lf 7046750245) (lf 7046750245)) (node (lf 1695823) (lf 109957203263560) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 1130525565414785092) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 1116998269764829248) (lf 7969885240535582031904) (lf 1433739)) (node (lf 11745452199) (lf 1026915280154820652) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844702937114) (lf 1117019159478976602) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260685) (lf 90169080578056) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233367) (lf 94563637493784) (lf 891813893100847152) (lf 48930482233367)) (node (lf 140200686117039) (lf 1144039658134208564) (lf 140200686117039) (lf 140200686117039)) (node (lf 56631493189671) (lf 1130485979774369812) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260747) (lf 7969687071156861091852) (lf 3260747) (lf 3260747))) (node (node (lf 14966841503) (lf 136347495645208) (lf 14966841503) (lf 14966841503)) (node (lf 127007486173379) (lf 16643981418) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449960551) (lf 1130494776941264932) (lf 7449960551) (lf 7449960551)) (node (lf 3539325) (lf 7969687075554907602964) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1630343) (lf 12483354682) (lf 999900282413105174) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 1116987273641361452) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 745555) (lf 1026930673317609544) (lf 745555) (lf 745555)) (node (lf 1040507) (lf 1130534363923857512) (lf 1040507) (lf 1040507))) (node (node (lf 9731940489) (lf 126452897726548) (lf 828759099465662500) (lf 9731940489)) (node (lf 105564995961004) (lf 868404) (lf 105564995961004) (lf 105564995961004)) (node (lf 139653010940062) (lf 1144039658134257764) (lf 139653010940062) (lf 139653010940062)) (node (lf 3293467) (lf 7969759126551875895304) (lf 3293467) (lf 3293467))) (node (node (lf 102815008792731) (lf 7113965592) (lf 13154844740) (lf 102815008792731)) (node (lf 106115691389105) (lf 12885590080) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 1130525562193559572) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 828755799320117260) (lf 3473755) (lf 3473755))) (node (node (lf 123708011454609) (lf 8412490002516081475612) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745161) (lf 1008908577555562554) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944113) (lf 1130511269750145062) (lf 7449944113) (lf 7449944113)) (node (lf 102263909990424) (lf 7969732111551181389844) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301926486044) (lf 1044936278552674324) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 136349911810076) (lf 12013887651) (lf 12013887651)) (node (lf 58829040083011) (lf 918839884214009920) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056437) (lf 1130511270421233712) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 15436177510) (lf 7969714100451206758426) (lf 1155085)) (node (lf 11068532859376786243596) (lf 8412580083304722071596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510288981) (lf 9371972922318135263308) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544365527102) (lf 8559955857719852957704) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013756563) (lf 125351439925259) (lf 8781695104366632828964) (lf 12013756563)) (node (lf 16644571321) (lf 1035937872303685684) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 1130496974085505032) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 8191246156226359771144) (lf 3440941) (lf 3440941))) (node (node (lf 121506572230797) (lf 105558753935384) (lf 118760409858116) (lf 121506572230797)) (node (lf 15235342531) (lf 13691076684) (lf 15235342531) (lf 15235342531)) (node (lf 128108541542600) (lf 1130494776270176282) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441003) (lf 8191246158425383026700) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 94565113888779) (lf 8560262109091584475156) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 918820093004709916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254455082893380) (lf 1035933474525855808) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 958549) (lf 134705745166440) (lf 958549) (lf 958549))) (node (node (lf 7527046280383705464964) (lf 102263910383674) (lf 8560036935707285307424) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 1026915279752036396) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769369) (lf 126450951569492) (lf 66526963769369) (lf 66526963769369)) (node (lf 3285391) (lf 828750301493461000) (lf 3285391) (lf 3285391))) (node (node (lf 10470203524) (lf 85767946993688) (lf 127554489745446) (lf 10470203524)) (node (lf 1126002723126591642) (lf 139646433132596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307497681093) (lf 1130493675819008012) (lf 130307497681093) (lf 130307497681093)) (node (lf 3309887) (lf 6051207673089068548108) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 1117004865827602456) (lf 130856380121176) (lf 6375596059)) (node (lf 125907840311429) (lf 125359358771296) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742765) (lf 1130494776672829472) (lf 7315742765) (lf 7315742765)) (node (lf 3449251) (lf 828744804740546580) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 9328869428) (lf 6494001593950499291158) (lf 11074117765)) (node (lf 3288637449) (lf 1144000075715657756) (lf 3288637449) (lf 3288637449)) (node (lf 6375989319) (lf 109958277005384) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 1130531063107223622) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695879) (lf 1026930675263766600) (lf 8191327234213792120864) (lf 1695879)) (node (lf 16040452263) (lf 9371981911925203976236) (lf 16040452263) (lf 16040452263)) (node (lf 14832738461) (lf 1144050653250650202) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 6272640657369000624136) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 1035922479140667416) (lf 107763951239216) (lf 48929945329673)) (node (lf 864796144299262110) (lf 1144050653250650164) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108608643239) (lf 1130491477332590612) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375445) (lf 6125039685380314759180) (lf 3375445) (lf 3375445))) (node (node (lf 53328528777241) (lf 1117015860944044056) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035941177416278150) (lf 864793390150582330) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438324327) (lf 1130507971080994852) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441023) (lf 828750302298767380) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4899151881) (lf 12885426187) (lf 108861718052886) (lf 4899151881)) (node (lf 102816082649251) (lf 11543412780) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933972254741) (lf 9371981927318366765128) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 6051162634893771505672) (lf 2089211) (lf 2089211))) (node (node (lf 11879456905) (lf 136347495596043) (lf 8560081973902582349860) (lf 11879456905)) (node (lf 105564995944592) (lf 1008908577555300404) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843297) (lf 1144050653250650218) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7969786148149640167432) (lf 3522845) (lf 3522845))) (node (node (lf 837756402579759242) (lf 12885426200) (lf 972886383511928902) (lf 837756402579759242)) (node (lf 106115624272048) (lf 136352327729216) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121032807) (lf 1130493676490096662) (lf 8121032807) (lf 8121032807)) (node (lf 3318163) (lf 93467883945996) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453079184) (lf 900805692213329948) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147973) (lf 9150593969139103825978) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317388120112) (lf 1130525563401519142) (lf 202317388120112) (lf 202317388120112)) (node (lf 9060384792) (lf 91269397528596) (lf 9060384792) (lf 9060384792))))) (node (node (node (node (lf 1335429) (lf 1026906486276390940) (lf 7969876226739257507860) (lf 1335429)) (node (lf 3557072931) (lf 837755298638151708) (lf 3557072931) (lf 3557072931)) (node (lf 99739700883462732043010058) (lf 1035933474257272896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 16845766704) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 1138794) (lf 93468823470106) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 7527172396562072010796) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510288969) (lf 1144026463994724428) (lf 6510288969) (lf 6510288969)) (node (lf 140203773386943) (lf 6493929528659879837704) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29139004465171) (lf 1117019160754192486) (lf 7969786164642314584102) (lf 29139004465171)) (node (lf 32439015923739) (lf 112156226453556) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 1130512367248523272) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 118756383326216) (lf 3391797) (lf 3391797))) (node (node (lf 121506572181645) (lf 918844280247222296) (lf 8560262135479863541828) (lf 121506572181645)) (node (lf 46734412128323) (lf 15033172052) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930564976683) (lf 1130507970409906202) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408241) (lf 8191264172823892541452) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 1105972) (lf 6493974572352735019030) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1035913683047972892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 1144019866924957760) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 1130514569895690302) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 900825487650652224) (lf 882806692772347936) (lf 647215)) (node (lf 7449468971) (lf 1026915279752085548) (lf 7449468971) (lf 7449468971)) (node (lf 16644833497) (lf 1144050653250650196) (lf 16644833497) (lf 16644833497)) (node (lf 3383707) (lf 8560009900915381501960) (lf 3383707) (lf 3383707))) (node (node (lf 86871553228934) (lf 85769020735512) (lf 8781695105466144456742) (lf 86871553228934)) (node (lf 69823350956079) (lf 7114276916) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003074085041039229092) (lf 138001058463756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522881) (lf 82472767504396) (lf 3522881) (lf 3522881))) (node (node (lf 10805829783) (lf 125351037141016) (lf 8781695132953935151192) (lf 10805829783)) (node (lf 1026930679425286276) (lf 139653010145376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693645) (lf 1130507970812559392) (lf 7315693645) (lf 7315693645)) (node (lf 3187075) (lf 8559964871516177481748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 125353654517812) (lf 6494019608349008805910) (lf 13221798021)) (node (lf 1333122667527831560) (lf 900814488306352172) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14966972619) (lf 1026930672914874440) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 1130525565817438282) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7600842271574581133446) (lf 112157300195339) (lf 7305658340891777351716) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 12482723892) (lf 4362477615) (lf 4362477615)) (node (lf 69825498701915) (lf 9150621011627589025888) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7453232278088559411208) (lf 3211543) (lf 3211543))) (node (node (lf 32437539397651) (lf 426008) (lf 8560181059691454447664) (lf 32437539397651)) (node (lf 1144019871287591070) (lf 12482986042) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407143526599) (lf 1130500273425743892) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 87970325725196) (lf 3490133) (lf 3490133))) (node (node (lf 87046200935750735069642768) (lf 1144039658134208536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259987013) (lf 8412616119798322495546) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452495) (lf 16845668388) (lf 140203773452495) (lf 140203773452495)) (node (lf 85770966892568) (lf 7969714097152671875092) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 900799099506311300) (lf 1106004) (lf 7969903249436533407766) (lf 900799099506311300)) (node (lf 837764100167843978) (lf 126455380754476) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12544308434414017740820) (lf 1035940071327039564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056413) (lf 76974940848136) (lf 2056413) (lf 2056413))) (node (node (lf 1543675923) (lf 125351037190155) (lf 12349374500) (lf 1543675923)) (node (lf 3557187603) (lf 105558753935412) (lf 3557187603) (lf 3557187603)) (node (lf 193520556769312) (lf 138000118751274) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277089) (lf 891813890416492552) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 737304) (lf 13557497930) (lf 18143888236565)) (node (lf 1597507) (lf 13422510152) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 138001058545686) (lf 8121032805) (lf 8121032805)) (node (lf 3514795) (lf 8781415867995595816972) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 1026906483658752028) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147913) (lf 1035930175990972474) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007735) (lf 138001058709546) (lf 1007735) (lf 1007735)) (node (lf 123154362794008) (lf 93468420816916) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1335431) (lf 11543830572) (lf 8191246162823429537812) (lf 1335431)) (node (lf 3557072901) (lf 864776895999770652) (lf 3557072901) (lf 3557072901)) (node (lf 113813212455107) (lf 1026926274868363328) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056403) (lf 138001461477438) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 17046757502) (lf 6125057710773940551712) (lf 95118293082253)) (node (lf 130303739076749) (lf 918828887621337132) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973286937) (lf 7114276948) (lf 5973286937) (lf 5973286937)) (node (lf 1148555359906676926) (lf 8191029983444245594120) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 46732801155093) (lf 139646433312779) (lf 1071957877524906022) (lf 46732801155093)) (node (lf 11585104749883086422042) (lf 1117004865827602484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139018789) (lf 1130525561388253192) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 8781695088973470040072) (lf 3522869) (lf 3522869))) (node (node (lf 990878240020267148) (lf 109958276907032) (lf 122059079008326) (lf 990878240020267148)) (node (lf 55531042086981) (lf 16643981396) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133265261609034) (lf 909811795379175450) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506545) (lf 127552744914956) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630618117) (lf 105557411659787) (lf 6125057705276382412822) (lf 4630618117)) (node (lf 126455515504774) (lf 1008892084881145884) (lf 126455515504774) (lf 126455515504774)) (node (lf 1062962225558880396) (lf 8486421118188385828936) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800679) (lf 1130534361105285182) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 105562445135936) (lf 7453367399271520305184) (lf 1302673)) (node (lf 11879702699) (lf 1144008871808548908) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 1117015860944044122) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 828752500516749320) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768341) (lf 11543085080) (lf 8560081977201117233194) (lf 18143619768341)) (node (lf 11732696719620923834398) (lf 1117015860944044084) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1892455) (lf 1130514566540247052) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 828747003226963980) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 139646433132568) (lf 12819095707) (lf 12819095707)) (node (lf 6912811079) (lf 139653278580836) (lf 6912811079) (lf 6912811079)) (node (lf 15906676909) (lf 16845635616) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 6125012668180596998164) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 136348502523956) (lf 7969786155846221561878) (lf 581639)) (node (lf 58827831894059) (lf 1008900880973856812) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 8412724213885960978504) (lf 16040845519) (lf 16040845519)) (node (lf 1121531563521933496) (lf 16846225512) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3288473613) (lf 1144026463994478603) (lf 8781397866791225835556) (lf 3288473613)) (node (lf 532529) (lf 737332) (lf 532529) (lf 532529)) (node (lf 140202833862863) (lf 1035953265735155812) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522841) (lf 8781397851398063046664) (lf 3522841) (lf 3522841))) (node (node (lf 85232590831888008332066826) (lf 6040223768) (lf 8781623053369664536624) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 136351925076026) (lf 175926223028272) (lf 175926223028272)) (node (lf 8781695141208057757862) (lf 1130512368053829652) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490135) (lf 7969732107153134878732) (lf 3490135) (lf 3490135))) (node (node (lf 123708011454623) (lf 7084324429206577840156) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259986953) (lf 9150503897146556252218) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407076245678) (lf 1130496976098770982) (lf 131407076245678) (lf 131407076245678)) (node (lf 9328558104) (lf 828752501322055700) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 106507) (lf 737291) (lf 8191327228716233981974) (lf 106507)) (node (lf 26941055131661) (lf 7084387488397454164012) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973270551) (lf 1117004865827717196) (lf 5973270551) (lf 5973270551)) (node (lf 2089087) (lf 5903624711100845686792) (lf 2089087) (lf 2089087))) (node (node (lf 5570256915) (lf 139646433181707) (lf 107763145932836) (lf 5570256915)) (node (lf 1387172460461703204) (lf 105560230330420) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709890961569) (lf 138003608412254) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408169) (lf 999900281473581064) (lf 3408169) (lf 3408169))) (node (node (lf 1279039888305635348) (lf 868376) (lf 15570763880) (lf 1279039888305635348)) (node (lf 5570650179) (lf 13422641224) (lf 5570650179) (lf 5570650179)) (node (lf 7047258185) (lf 1130514567211335702) (lf 7047258185) (lf 7047258185)) (node (lf 3457381) (lf 8560081960708442816524) (lf 3457381) (lf 3457381))) (node (node (lf 6644129827) (lf 102265050841116) (lf 6644129827) (lf 6644129827)) (node (lf 128107668906121) (lf 7527172407557188288576) (lf 128107668906121) (lf 128107668906121)) (node (lf 1007715) (lf 1130514568553513002) (lf 1007715) (lf 1007715)) (node (lf 136348502523928) (lf 8191147083631627206676) (lf 136348502523928) (lf 136348502523928)))))))
set_option maxRecDepth 524288 in
private def p35853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15249118d9aa3bf182c33991df0f454c1635b868ca607472c3bc53019c964be472e52ff8b8e333297ec04f01554bee0f28374a5f3116c97452f7834a05e405c80990d961edc36052f5810e011405552f38ce219bc5fc85c917ed4bc633b92ef808a011c0cf52ed889a114472446ab8d561b3c05c52eb80ba017c6f452e98cde13b2973c02904f14b9695d8db2a5c7079427452e1889a114496fce1324463842969c59b06fa12fc20e528b81124a2a966d2231c991a9e36c8132800f398400386a725bd4aa6338866f03720d624f2c04700e51a9e95b9299059a019433b86710cde4aa493f83590472031406981a3038e06fc00b802d03e608040ce8429259a1a9c6d98d931a6a372c6fa8e191c2605e425f828313c91a9e02d92e125a61a9c13e827f1a5d4b4e02d92d31ba94b8633b819d1a6637246c88db11bfe380c1428179097e2792966c1c3018a4a649668d72800f0b340329279000d4b7e338866f25a206e41ba8350a5bb4b6405c52db8f4e1b6296cc6d90f4e1b3a96bc59b1afd4b5604080831b214b3e0438191250d4b263db86d4a54f016c9534007800e4b1e16692b180ca08e2003c675059a021c96382a31cc2005c014802d253e4b4405f80d30346071c0dc80af015610a42158175000e070c964400780524a7c0f980170cea0b3496382a300ca020c15b92cf00b6001c9698d931c32384c07d8453097e166c20d92b102bd1b963ca86e4a5a7093c13e86a700e63462353c2b7010611342cd8abb04ca1c1435386cd017203946c584bf1b85001e6e58d8d1b5a376c6ea80fb01ca001a968c2cd25494b3e33a82cd258e0a8c338866f06b24b36014929f005a034c0e381c3085235d46b78d6b1afe361413e859b097e2aea964d2c91ae54b2e6e88d0b07b2374a964cdb11bea36447018dff01ca0ac404080fb000f114c25f8006a58f19c41048278a58b0d6c0ea52c38ce219bc1b38350a5830b0c95252bf86b60d4295ec2cd06b14aee0c392aea57349fc03952b78cea19c415282a901160b243a352b585521d1e10182788d5f115c27644178f721b32003c15f0dc21b9435386af0d9a1d1c05c8007082d4ace0dc86710cde0b0c1b58354a5631b943ca8746a55f19c4956c08902dd4a269448179010e3512955c6710cde0d441ac82c306e94aa6338866f03720da41aa52a781f602e436586cd0d461a9c37886e103ae13540af52a58ce24a8e3378358a543039c039529f837e499a94ec10102694a6e36d87950df94a663388235811608d2905c08d24154a5e0228072a52b1f343c6c7bf0f194a4e16180eb05d14a2e338928a846b0b2413a422d845a005c11a52918ce219bc1b48350a51f0224945528d89da3992945c10902e54a260ba817702f235a46a29287809a02aa942c44f08964a0e72892231cb14a0693c8ddca4ff19c4337927d817e03041ac527b80ca0b3493cc201047149de1248e1c80f3018403c479b8bd61ace359879aa4eb19d430e860f0092012c29d51cda39a1932939c06707060f32938c01924df00b4115526d8c7e1f2634586b78f921adc3ddc7bb0ce549ae07782e8a4d303b403952678ce24996044817286a7116c276435186a603441a85251a4a21c8291dc20b041a18a23d9c4cf2475194623987570ca21ad635a87b2a4c7073c27952618142111292fc15b02fd1c5e3df8716a4ab18bc23184728c87190c1df848889eb19cc27a92550f794976279862f08c61dcc3a98472a4b7074c1b0525989e2495e3a892558f7e1dc2929c6670d1949463e58714a4230c0438cc67324221c62927c62b0ca11e963d2860a8dd71bac3a9c7af0ea5493633786450d35492e3a787618f961d82924c1e50a11491e338832b065a0be413952458dd6490e3d78718a48300a4015851aa47f133c05081e3033948f610882cb04e548ee0f080a1033948e630e861123cd48de1648270a46b0b1c139523389e248c63d687af0ee548be317849108c611c2916c01500560eca102c20504060cba915c32b065e022c10182c904e548a61a2832aa44f01840778072a44b01841ff807888430e2c2105223811a11541c5842887b73c5c78c83db1e154886092802904610cbe338832ea43f02fc06184e4a43b19bc33e521b8186034c0f5521980ce0f2209ec1c50279485e2d892158c5a14a4909c6730efa48463d787c0a41f08141038628a41b019c22a83c8a417115c21452098c8a138a903c0670cba191c1e8520588be035a80fc4cb08813ed68168fb508fe407a901c1bb09c94806015812ca3ff03b48fec06100e501d6076806107f601d28fdc101024d07c6265844483db07c405f81ec8cc712cc33151f98c66198a8fbc6330c8a19828fac5930b1e191c33051f380c203bc03b51f180c247be1fe8076a3db0b142f14421811a115421051eb9a3212fc68f44e7837607ac27d867c89c7139c06984e2a3d319cc1af87bd0f7e1cca8f3c4cf0cf9479633584110b5a478e26191e18ce61d848efc7cb0f7547761658274a3b719ac2d684110b454766315864f0a461eac3bdc7bf0ef5475e33585bb23ab0a1c8e9c6730e221e743e151d1899619f28e7c66b082213228e6c7a923971f2c3e451c98c5618f42508650a38f04440b651c5859e08e28e1c5b505ba17ba8e0c209058e09028dfc66b09aa119c26151bd8b6610ba8ddc2dd0b6a0a1a326c62b0c99) (ReplayFast.packedGroup 6 0x4de604486770ce20054029804f02e205cc0da81a0a6ef0cd41af53738cea19c415482a726630afc13c421f8ce2087a98ccdc30d0e17846e252fd8f9a1c8e3df87228deb016407081a703aa04cc96d86f4a4eb052c6b64e3b817e0bb26d2c65b061d356607882ec9a97014c09546c98e121dbc3644d279b1a28e6075829905c9224616082ec8d47021c075829925f9087e10482c704f1085e10b811b023e28e210bc9bb024224da0b7cd59039619dc6d2816f0336352c0ecd377141905be351936126c60cc46ac81cb06e6369471d86770ce2022410b821f038205bc0d0808f01d607644bf92751a4e340a0ecc21f0382499c07a80890ce205bc0ba86a31c7636946ac821711224d840d4866f027e04cc36a87b70de2076419cc4ef09c5087e3518e3b1b4a356410b93731ace04fc4bf42178cde2f2419c8ba92516072c10b821f03824cc46c2421fa6c24d8c19881cb26f20dca10bcba9112a19bc5e48891251602249b0936306620dcc33b86711ade2b9c10b821f043629e4170931902de499c0d080a9005603d41498b8f084e35cc6bf8265081a1c24007876f0d614c66945866f26314e066c286871b114dfe14c82e8a6fb0b0411c537b8c9e4db633987ab0f7e1ef26e0c71b0e031e743804d599b824dec44b8ba90cde2f246d286a311264d849b1867126da352c0da926702de00a40f28d5917660db426b8d571ace09242748d5301aa08e29b6c6a312fe4dec449936126c605049b6836d26fa35ac0db813aa6fb225c5d4866f179219c494581b524ce35d40b78029049207946b88bb30472135c06a84e91b094dee9bd86a30cde2f2444b8ba926c24d8c3388d07036a05bc0f28bb309ae138c68f537b9b4a03b493a537795ce04845ce5275912625fc039804924ea2eec5738b9d0442047c6a84dc1912e3694351889326c24d8c19886770ce20dcc6c58d4f251635b46e08d0901de01cc9b7c015008a06840b84dc1828225fa6d2c66f0ce23694044928b020605c49338185038225fc4f28dc126ee05149b78dc2a6ef347c337936f97922ea4998c4d726622eca6e0d3731b0936a66d48d6d02a234126d4c149028e34226c1cd831b82051468e4da58d464d849b1833126d635ac4bf8da51a0e0184023807301de03b41b94da5828a05246ca8d8b1b4a0db46c982551b52196c18649e5817e032c4f2536b80c6040409c53318cee141298cc0d30382361434392e38bc23622328c62b08ca12ac32846b58d6a1d5a95cc2c124f148c691884f29c7719c45ae4731849e3632351c6710d462d72390c67701a202fc0da937705c91a8e33286a3042a4cc457346a38e4219bc33887311c761a8c0df835905922db41b386650cea0a8c5738a790c620bcc10d93188d472db41b392b905a21a8c99052b9975219bc5e4867106b2071c26d8da69c771c843988b6d0cde19c44bf936d1b2a4dac0df93731b6a0d6406a92e28e43387c5738cfb26de19bc5e4860f0c3a199433a82f306361c843e587150f520bfc180821504422eec29b856725722f1c32d897f028638ea95cc6390c9d1a8e6c982491a0e4ae43515379811219c40b9816f0cee00a400a810304564dde14c81a0a6eb1f343b1c7bf0ec54dce5d4866f09b62f22398c66515ce0bcc18d87210f961cc49b8c2df06bd1eb63d787aca6df365c9458d78a6db35dc9458d948ebf1d7c3bb87d28ea31efc3a8536b827e36549a38d58a6d318c41798300a6cf10a471b536584f237e29b0c35b0ce24d845ae53638ce22f3c9b0c66f17920cd45b6535f83ca0dca346c64109b21a329aec2f305fd4d6e71b844d1c7d4d66044867104ee09d401480d124cd4d5e0da92baa51706f4945418b811219c40c55355811219c401980351a72356c0c5c103031605c2967c0e9259d349e0a281411a9e4aec69353539b22166c6d051eba3d6341a9a8c66f08be1782988d31106b14c76227844b26394d3e0df8358a69b093c6e3534b81ce4bd29a4c66f0bc14d1e081929ea50f02fc0629286a68b4d149a38d2702ee34aa9a3c17d02f2352a9a2cd4f1b1605ec69653418ce20d62998c631266104d603181c302694c4606985e0a57301840d192b9002a4bc4999813526214cce1b480ed03d14cc61799318a6234c446b581a51ad94a4616a86a28bab017436886fd0172175411b46a39cc24c8402e82b1252203949989341268a021405c86cb0d461b049a38031008a012402592b725324c3c1218d2f1ba210b404d530fa6664c3c6995347a6624ae603092b8a68b4cc403086770cea4d1472a808d0852109400c838525421112912c04924494d16338866f2687034c06a8358a68319bc223844d08a6114499e8e4d267f071c276533da4463952998d3210492346a992cdff244637f2948d32126624a44992533b83ee152411b53399ae635546879337828204ca99ac2430492342a999c28504fe3722998c0611b7e06e41b480ed03d201cc978801524cd4cbe1218daca65b070c993532b8dea4ca63d386bca64f018c09d532584923422991cd192446345a990c0071bd94c7e2268451263b37ac9118de8a63719bc24284ed1bdd4c6617f925106354c5e3e58720a62b488c725531381ca038c6845311834e06ac6c552e38cde36549718e2ca61f09f4697530d8cde2f242e68bc0a5c74b8c957530b9bd6152472453098f721b0a983cd8f1b42)) (q (ReplayFast.packedGroup 6 0x1bdc9ce87951aa61b1c0c580971a61096e06980d10cde4e649ea840f2786096a207c0831c01096e9cc8241036a06fc0d1805904b637e46d880e1028a1b0c05c86cf081e1e9c00086a68d874e6406980d10cde0af42f08e06881f09040da93991b62051407081bf1bf24f540d180bf01a2031402c86710d961b3c3db87a70d821bc436c8133081e03d41ad835d02e237d40ba82e527b609ec04b425b848206d40df928b0346031402c867127ae096c6d481451b6e4f646a782b50066040c05c81710d9605d43db86c1012e09ec14193791b59096e9eb8241037e068c02c825b00024d5409982b525b9096e9eb93d5048206fc0d180d10196031402c867104b605c401480f502661b6c3ca86d101720ad415b823b1c7e1564940425b836a01a412d9313037e096c9ee817527aa05540b781b50346016405c86cb0da24f6c3db87950d861bc4396827f04ba36cc70681d709b20d029eec2b5055a383212dc17527aa06fc0d180d301a20164337825b27ae4f6c05c82b5056e178471f53db848206d40d180590cde1b2c36786d10f6e1e9c3ca86f10db204cc07b93d90da6075c26c8baca7b334b40c58d4ea7af06d496dc0e11b7d096e0ba939902aa05bc0da81a300b2023c06d86c304f6096c14180b90d961edc37892db26f308049bc822a8d87036c9ea8241037e068c06980cb00b2025c99486c307a61ee436680b9090a0ad415b8e351c7e15641e753d5a73209040da81c1037e068c05f80d1018a01643388e3d1b86380c070814501060ad49ea80b90d961b3c3db87a70d821bc436c840f02660d6c1ae80f5000203dc70c81711ace0b940ba818b04f6025c6a153d58382034c068866f27a6395c9118e4d08a2178473253d381a603443378449089a393473293d18ab217929e7c59b1cad4f361278de0a78f02640aa816f01a6034433793c71bd6166c9e5c5e11be54f2601980351a62062c6a953c7813209049e2d223090a37a29e1c4530bc24a129e0c2bd1c0d4efe6ea9223090a374a9ded3991c9e37229ddce3724464a062428e349c9f034406592789b0f03440659280867f15642e88dd304a6393a120c09902aa05bc0da81c1037e4a2c0d180591ae235b46bc8d85273203849d98d7301060ad405c86cf0f4e1cfc1208d7f0b3636242e88d87067e09546ba424181a6034406580c500b2488c2148d7d005a0ddc1c282411af614fc9dac3d907851c8629f823a8ba3034c068866f0aa6179219fd28b013235c49cc8d7302aa05bc06980d10196031495c937d047e35bc01682530852361c6bf85530b36362204cc15502de06d40e081bf2516068c06980d1018a01643378671067e35b46bc8d8501c20ae49d985d1276a1c8405c8d290d961b3436780330f6e1ee43d386c10d4a1bec1228d6f24ea35cc0fb8099046e05c429f81750bca025c6c4825d0d0e2d822e8d28b067e09246ba433f836a01a419f85d1262703849898db28ba30cfc0df815502de06d40e081a301a6034402c8249048a383470c8db30e8e17443ca86db0dee1b4c9d8840ea773114c94253b18cde19c45d6833516ad4c666de92231b751b4e37b86db0346031402c8671028a04cc07a84d502e205d40eb433f81a202fc17681b5048a4dfc0e081a301a6034406280590cde19c41ad93b105724c649dc8dc91bb60a4c13c8d2f03e6178403f86d31bba1a1c19f53b9838249d470192750346034c05f80d10cde0ba42f082991c0e34cc229868700fe02e419f86d10f2a1cb29dbcdb124ea36b29bfc0bf01a2038406d8dad26fe34b298cc2b902aa05bc0da81c10346034c06880590cde17443ca86db0dee1cb419f9319081f068c06280590ce2051420753b182aa05bc0da81c1037e068c06980d1018a01643388db71b9e03840a292751bf217443ca86db0dee103e09981d501ea4ec204cd28b036a35b406980c5005603d40818429001e351c6bf840f02fa0262390d28b038236149d981bf1af20ae40da8d6d01c2068c02c80d1276a02e436587b70de2062c6a3814b048a35bc39086a2a76b020c03f8d73052634a29d9c44b089e35fc9118d7ca76305d40b852c5889602e2390c175036a4a2c0d18d6f1ada4b1439052db834602fc0688675054e36b496282e48ba30acc0fb80830cde1b4437e80b9046e14fc2e885e525b534ae06c80e101b6362c695836d05320bba96dd2851cc9372e161934e835703ec0d58083062a05749ca92db0dc51dbe9b08bce882f003c05c84170d491c263b787088e8f19c46e58df501161d1a397c66f03ee1b4c19d833f062a1a1c9d18daa8da719bc395872f0f4e1dbc37d86d3046e02e429f845323da4a129d6d3ad1b5549d61019274a75f10a46ea413d80c604f29d6c3151c0d4eae2148e12a753018c08093a8826b040409a413980c604e29d4c1b7026d4e9e15580eb0526377c15a8de5274b0d9c1764293810e19c41498274a63f19bc223931f1be64e8e16285e0a743013c14a820304554e7e07080db1b5e4d5c698539d81f203dc6c7928b1ae14e6e6fa83151c194e66045821ea4eb19c4045829104ed36a60a092749b0736a46c15397862a0572994c05901b6025c03886c5a6521b129cac0fb02654e4e18a8262a723119c26a84c4a71f135466a538d80ca4ae29c5c5e11c3938ee0688e3aa713020c131538785860a8a9c2d267020606829c1c2d906c9) (q (ReplayFast.packedGroup 6 0x19c42058429005a0ddc1c282791bf6377c39593248bab114c15981a300b2020405c86d10f2a1cb436687b90e8a1c140c581c30c3a18542ea92230aca1bea395c54927691bee0c581c308a6068c02c808101721b343dc87050e8a1b443ca872d0baa19bc3388e390d0e0c545fc93150da715246f645d58102114c0d186650cde19c43698de50d8633ec71b84bf0b362fac1328ccd0836107418b86810ba91b4e34383150681090633882411b6d0cee2cd8bea8567062c0db92da848336f418a859b097e2faa0c5c18b01a203143388d71048235cc13c8203048a35ba120c18b01a6034433792e3031635c4159825b1b0a4ecc12080991ad6020467981a301a20164332866f0ce20cec6bf84bf0b3633345f586810d0e0c5c6bc92a91ada038405c86cd0f721c143a28265083610742eac5bb06fe0e048ef433b848202646b580810346034c0628059244610a46be802b00320ddc1c285491af600e41ec83c30e7a1cfc3dc87a70d4a1b3c00780b901f2038406d8d471ada34a40c8812684b7062c04c866f0ce2071c0e28d791ad635c412482451aea35bc93a8d73062a36a46c4825b16c2173c5ae425b831607146b882491aea36a404c8d6b038e35e41228d6f24ea35cc18a824101020ae40dd8d6d01c2068c02c866f0ce2175412d833b17f117566c4861d0c2a19c41348bf70e0a15943dc92230d9a35fc22680b8867707140c58da90b92362212dc61d0c2a36242b2859b244635fa120c0d1018a19c40f981f704f235ca0c5c18b04b6090419d8d528b971134228931886770ae404c81a301a6016412482450676362c51c8d951b2636341b692751a5621bc3978d908677091412482b90346034c06880590cde19c404085cb1b664dfc9db81f7062a2d8419d872b0e5a1e9c3ca86fb0baa08dc3698dc48b97091412481bb0b9649bc716836d1c31172e068866f0b960c543a38dcd06da2da45b8815b09ae28040ee8b6a9b9b37dc93a8dcc8b9719c42e58b569aa7096c0c592811b6e092470f8e0d06da354a965c0d10bc14a06068818b04b64aa405f80d1049236d49d28db29a6f06ec0e38db6848309041ad825b031602fc06882491aa64aa469b4d53817e03441768e0c84830d6c12d818b0482354c937c0bf01a209241768e189b8f09ec1314d53837602fc06882491a6f0bb46d94a399b4e06ec6c54241a6c24ec41ad8a3909b602643378675090a13546cd8bb7244636842088b930482407a51cc3310262026426981c9276219bc2e5833502b628440ee84d5176d172e337867109b62d8212dc18b013203446c78daf255206ec6f28def04b64ec425f93c51bd5096e06880d30cde4f2c0c58daf037637bc06892a91bca02646c7866f0ce21a1c12d8ddf062a2d8212dc18b1b5e06ec6f780d12552379434380991b1e034c062866f0ce209e401682030852371c6f584bf184e378c1b693cc8317062c2e5825b14724b0c6f14a398b96062c12d80d301a219bc2f093208def0e0c1d9425b8132092412d8d931b2a0d9c51c425b834609240a280e100b2020407d93950dea1b6c0ba81790f2a28e436886fd048a096c1b38d370d4637322e5ce390dee091412486150316026406980d10c3a19bc2e5816f1b26363493a8d910bc236ac9a9859b24464c1c2b28d278b922f122e5c1a3028a038415c82450396034c06880590cde020407d93950dea1b6c36c87950f4e28e4368872b06e602e419d85e1062a056c35f85cb17511bde0e58131013207240c581450346034402c8d8f1bca03ec9ca86f70dea1b64698817502ee1e9c6a9872b250e349c6ef82b51c870c5419d4da981a603449a44d2785260a549a68de08def02646c780810316051407081a301a20314338817903aa1b5437b83150f2a377c363827504f600cc04b46d581f6020419c815c8d870344062867103e607dc9b243398cde1b843dc86f305af0ce40eb418b86b605140708099034602fc0688059031628e46c78081272a1b5436d87b70f2a1b043688d2701720b5c6e38037049e37846f182e5274e09ec3618d3085af02646c7808106b6038405f80d105ae378435182e51a6209ec6a7c0330d85349e98e8def038e37941ae931f1bc128e604c80bf01a2092451c82ed1b2528e60d18249028a038402c8081272a1b6c3ca86d10dfa38ec122825a8da714fc2f246c382f2025a35fce0724ea377212dc1a301a60344337874703ee0acc05c823725c214fc0d5c5e51c39062e1ad81cb013219dc0ce8ded0482020433b81cb0132067402c8145034609049ca824504921b643d386e301f605d4068818b02be057425f81ab0e8e386412c81c7273506ae06882931472376c6e481c70356373a120c09901a20924122825a831705d40a280e10132068c02c866f03161e5436d86f7272a075c6d084ef2446138c6cd84851b4d062e0e5814501c21afc120818a84b7349c6c942418cee072c04c819d01a6031401c8241084a10d47214241806e03446ea82490481062e33b8099033a066c068805900d201c4124824503163754120ca391c25062e02680d3018a488c2128429086a4b2c054926e8133068c06980d1018a19c40df81c1036a0264120825b273e37946f78daf27924f1c6ef935904f209ec014802d02e210a40ba8deb010a062c1ae93b11bc21b4c14987951a621b1c04b418b828a4f249cf81d50dea) (ReplayFast.packedGroup 6 0x9ec02880aa9c9f36c40bb8d549b5b36e40ba809903164e6496a8d4f034601646d48d6b01721b343dc87050dc202fc0629319062a393c0b18dad00124bb4131827b0156350298cc18b26274e647004db98cee36e428281c5263236fc0bb93131a8d4c6633b8db90a0a07140c5939901324b546d48d6b1a9e068c02c80b90d9a1ee4382815b1c9e36b40ba91fb1b7e4c4e04c818b27324b546a781a300b236a46b580b90d9e1e9c36c8d8a9b7319bc2718db8a3f735cc6948d6f250e371e0fa8dc69b5b05e46d88dad03ea0a0c1314db9813205d419881c91b7205dc0bc8d6525da47ea983c0d3017e031421280ad1a7e12fc6a152ed83164e646d48d6b1a9e026496a81a301a2032c02a804d259a34ea6dcc18b273236a46b583311a9e026496a81a301a6034406580c51b8a36c46e192cd048236e4971c3850851393e727818aa5bb02fc06882e8a59b016405c86cf0f4e1cfc1ec8379078614fc11f52a986b60b92942cd851ace350c07d817b02b94a060c59399013249be0b793531b5510762cd841c9c8f0c4c8ef4d938132062c9cc8d91034601646c94e1b83164e646d880991b22068c02c86771a6606740bc8d871c06364e0e28d731b1705149ca4d878cde1a1c25f8a469ad70ad49e047218d9e1e9c39f8377005a01641ec87210785353e6d484511cc11b560a286d48e5f016433783c306fa138c3974a399a6e38f40dc8dc284b74b0c6bb41ab8316034c068825b035638340e181c7000e35d470c8487090a38420d5c25b01a6034433781ab25c24e2a0d5c18b2732096c6fa82b50132364c18a8cf925aa068c06980d100b21994337867101721b343dc86e10e0a1d140d58e112446384c20a84871c3a166c5fd8beb04d2099c20c868309821d1e0ff81fd0ba316ec8ef44878cde4f4220ac2b5062a002c0068163082a09a20d5c09903164e6496a825b1bea0ad40d1805901721b3c3d3873f01a603142438e1b07be06ac1e1837706fa4eaa0d5c0d301a219bc29f85410355121e04c825b1b26062c9cc8df5062a068c06980d10196031433a85d11c3a121c6d987471c3207146ba81450daa05d40bb81791aae34d472782a3250d1d1e9cc8df5062a19bc338868717da12fc7098731885200b411c4487836e06ec140cd75090a386212dc0d301a219bc2f087470132062c9cc92d503460164332866f000e1bec12d828103164e6400386fb0e8e026496a81a300b219bc33884870b9602e439886cf1b1636c41b987a7062a2f4c5e7873f0b36353a2e5c44d0b951cc60dd818b090e1cc43438e4f049e376a398c09903164e6496a80070df6068c02c80b90da21e543968281067a1cc412793bc8e6302640c583151c9e1cc2243c18b049e361a140c18b2732001c37d874701324b540d180590502121c6d58dc5275a06dc0dd8d891cca03ec94280b90d9a1ee43708163097e396491184851ca1121e02c809903161d1c00393990df60a0496a81a326c238042cd85cb01721b3c3d3873f1a9e121c6c58a391b4206dc9118d6b090a366a6a7c5cb01a6031402c86870b9e1cbc0dd8dbd244610a46dd8377070a0f0c1ec8db88e5f034c06280591cae488c2148e4d06ee0e1439745cb8b96114c6a74487862a02640c5939925aa068c02c80b90da21e543968340890303ec25f85990b2a058c18984870902477a6a7c4510376353a6e6d2231cad0a069cc92d503461994337825b9a6e36dc6cb8cfb1c7e37e471e81b704b635e405c80fb0d9a1ee437087050e8a4eec2cd84bf083a0dfc666800d02c60e043408265062e0a048ef4d9583164e646fc809925aa034c0628059006e07d4007826506ee166c9b3474785be062c069866f01a2178400381cb06e60b6c9cc80990cea19c43a38d951b56381c53f82a30402062c06880cb047136560c580d301a2032c062824f04724ef49b1802d0402166c9d747478e8e062a37ac1450de91d1e12787469adb4bb472884491cb1354e71e81c51af129fe1ae831514fd1d1e7278dce8df74f741578df88317034c068866f0bc2062a2eace1b0aa2384212dc44b089e38dc9118e348317062c0e1825b05670acc15d82bd1bc90ace6f982b91c7d096e73082b30316070c12d80990baa37bc71e8da70df6380c18a8747089a11446a7d2cd1cad1d1e37d8e0303ee02646d380810346034c062805901721b3436787b90f4e1c1439f82690b36395c91184291c9a0ddc1c285490e5f4ed472346fb81a203143388279040609146ed45d58566062c0db81c30346016433784530e5e0dcc2ea8d4f010202e436787a70e7e1bec3a38daf1bca37ac6f086871aa51d1e0688249048a1d1a6a9c35d097e309a6a7c0991a55175639780990baa34ae6c782491b251cbe22982b30132068c06980c500b21cbc0b78d8f1a564b546c893530172166c91184290d9e4c1c6cd8377070a1e9c6cc873f276934ae04c8cf3a4ea09146c6472f831606dc2ea872f1b5e09149db472f88a60acc0d18059010202e436787a70e7e175437d86cb0f6e1b040c581b70386026406880c50ce21cbc695868719e612fc6ff8275052609ec6a78d3e9a57020406880c50ce237e413a829304f6353c69c4cf3831606dc700809901a219dc337829324ea0674523817910df0914697472f8cee19bc6f28deb1bbe1a1c25f8293033a34c40bc8a468df7034c06880c500b2)))) (q (q (ReplayFast.packedGroup 6 0x62c9cc92d50346034c068805901721b343dc86e10e0a0cfc91184870d7a0b5c0ae800901f609a496b8d8885af090405b86bd0d961edc37881c709a6068c337831505ae36da35ec6cf0f4e1b640c593991b2636c219fcd7d1bfa38d407d9396816f09040e2833f1b5202dc2e5c5cb1b8902de0c5939902ae34a405b815902b605d40d5809925aa034c065805902ee05e4730844d262a35fc6b08d3f1c92051435192871baa09ec01b81f504c61c1c3d386a90d7a003c038837707a60f22694d325089a381a19fc241038e062c9cc833f1a5234de6b58e5a9a5309040e3833f02b605d40ab81ab0132062c9cc92d5034602fc062805901721b3436787b90f4e1b8438287450db22fc46a792231a52371469b8dbd082a166c20c82670856025413d80b11a5934a60ad8175038a06ac04c818b27324b540d1805902ee05e46c58d471a521a8c8fd4d4f82ea36ec0bb81791abe34f435192871b8e374a5f8c09903164e6496a81a300b202e436787a70db2055c0d580d1019637e46fe93251c0e386c3518dc904a608fc2aa8e04867f05d40ab81ab0316034c068866f0bca121c6dd81791a7a1a8c19f424182ae02640c5939925aa068c02c866f0ce21c846b38241039235bc73082b701721b2c3db86f117e2353c6c28d7b1b85353e5f8818b2732055c3908099048235bc73082b71ace4b540d184bf1b2a488c6de8d4f1afd36560ab809903164e6496a81a31b7635f46a7c145254d2fc604c818b27324b540ab8d670346016439082411ade398415b80b90d9a1ee4382817502b62fc46a78e4c97e3056c33b866f0ce2135426d850517e135be0d5818b01320724961815701a603442438e208483062c0ab8d6727321c8404c92d5034601640e18d3b062a0ad405c82410d9a1ee437087051b520574004826304d209ec6b78e4d1cca488c9e74d6f8132062c9cc92d50346016405c86d10f2a1cb40ab81ab017e034425f92830d0e4aa419e4d6781a603449a493b91c9a4f4c6e6424182ea062c9cc81570e42070c69d82b5062a026496a81a300b202e436686d10f721e54382872d1b5209047268e651a9f370c911817702f2395c6b38d430b364a1c13d8266848334ec15a8315097e4a0c343833d1a9e36ec91182409a9f19bc33881cd131134ee71a8e3d244612fc71b4721a64a12fc70141578132062c9cc92d5034601646d48d4f02ae36ac6c88d99056e02e212dc59b1c6d055e12d81570ce21c845f5866f17da36a4397c5c91cc11c8612d81571b721cbc0d18d3b0e42071c69b86d51af11c866dc8d4f1b5202640c5939925aa068c02c87211c9e02e2390cd3b04b61c8269dc25b02b234ea12dcdb90e5e072c6ca415782ae36e43978d4f1b5202640c5939925aa068c02c8ddb04b602e49428d6e84b736e439781ab0132062c9cc92d503461b343dc86e102be03ec12d8d789bb7055c6dc872f1a9e36a404c818b27324b540d180591bb602e47279285838e396e6fc82b71c7d393e0c593991adf35bc7304ddb8e5e068c33786cb0f6e1bc439084d3038e34dc16bcd53028a0b5a390c6cb0f6e1bc46dc81ab0132068c337867103924b0c6da87211af7051495f81d48e4336e46a7818b01a6034406580c51b0a12fc6bf84290e420e146bd4db98e5e353c6d4809903164e6496a81a300b204c40e18d531bf238fc15b80b90d9a1ee43a28db925a638da6dcc09903164e6496a8d4f034601643978da91c7e37e415b80b901a6034406580c508521c841c28e3282af1cbc0ab8d3b039606dc6cac1b9147235762428d789a7734ec0e38d5c9adf0adc6dc4d5d9a76070c0d592c31aee12147164d3b82ea1cbc6a78da9035602640c5939925aa068c02c8df91c7e36dc15b817702f202e46ad8d390d9a1a8c94387b91b9e09ec35287051b291cbe6a78da9035602640c5939925aa068c06580591ad602e436687b90dc21c146cc8d5d036e06ec69d872f1bb605746dc800901f203ec1318d4704f64ae49678d6f050634a26edc18b27320c547004d3ba5aa19bc3388d3b17da058c07d93809a770c546dc472f82ea02640c5939925aa353c0d180591b5235ac05c8d991aba06ec0db86cd0f721c1437081ab0196056c6dc872f1a764ae47278e5b04f6098c6ed81f51add396e06980bf018a19dc33a80ab0162006402884290875393e94284851a5134ee047817b250a12146a3472f819603440d1818b01324e6496a81ab1a9e36a46b58059017236646ae81b7037636e496686cd0f721c1406980c50cee19d495c872f25da47ec9838ddb04f64a1c69d92e30881376e04c818b27324b54131826703ea37746ed859b277d1cbe06580d1031606ac6d4809927324b546a781a300b235ac05c8d991aba4ae405f8675011e0a9c39781df05c91cbe39783d307ba12d472d472f8132062c9cc92d51a9e068c02c8da91ad602e46cc8d5d0da21e5439686cf0f4e1cfc06880cb03da08fc1ad853f067a136c3974db99ae636b62428e029b33353c6d4818b0132034c06880cb018a4a042148721070a36626aec18b273238046ae809903164e6496a8d4f034601646d48d6b01721b343dc87050dc206ac05f80d1062a0574004826304f60ba26aec09903164e6496a8d4f034601646d48d6b01721b343dc87050dc202fc06880cb018a05d46dc8dad268a393c18a92cd02c6002407c82631aba) (ReplayFast.packedGroup 6 0xcf622f84ec813b027472e43399bde399430e86150ce23934155c5650a922fda149c2bf0525096e2cc91de8483026c04b840d02b30564007409d813a096c12082ab0672001c71c433984b6027412082ab1c724b0c71442ab835e020418a82ab05821bc415582c1056a4ee402c80b91cc21b4434387950e5a0ce2155c2ab1cc21a1c337867100d62622155c2b504b24ee402c80b90da21e5439682ab1cc21a1c19cc33d05be385a155d3b900b202e436887950e5a3984343833d06b6019433a82ed01d64ae415382e684830274120825b09ba174c15580e31c720b0c70b42ab84b6090404e84dd0ba6398404680d508520e141bb82ab24464ee40d7808100b202e436787a70e7e1a04161833908361524990468184b6398402c8d3b1bca1cac71945d38c2a488c30e85650cde19c418a93151cc21a1c3698bf889bb1374002866f0ce20d6471c44dd84b6185412092230c3a159404e866f0ce20c5473086870d550ac61c280eb08890276002866f0ce202741589399257a37e2158c09d09ba0ac416482bf1bca0aee1248e0c8563137412d8e610482001433786710daa174c15982b105760d546f083671bc5174e046867104f200b4213842b040609d413d8615244618742b293b9035e020402c80b90d961edc360809b0ba610d405486810b921734979815b1495137604e8df909ba02746fc82c3070102769898241011a027406a8429005a19c470082bf0d7a09da378c0e31c2d1af612d86150482488c30e8565011a10a41c284250de21a1c340c6770cde19d4338844501521af433786808de349dc6f9409d8daa4c4c04e423f80ca08fa36ac0e301b6380470b82931a81027612d83310566185412092230c3a159404693b9035e020433786711cc21a1c700827504f200b41018427013a1af60ad86ab97f6171c5fc409b8066026a04ec42b04f6016405c86cb0f6e1b0430a861d0aca19bc04e85d301521a0652785c71499174e4378d308ba3030c17640998ce2026212dc25b1cb9137600292a48837016422786ab0835120607180db1a69106e02c873f07860f646f382491c1d0e066fa82491bbd096e12d82cf058a0dfe6f6833f8492385a19ccde90492384216bce13056f09246f5426584fe29fa12dc66f0356090625f8e548133022c10f8098835711642f0418b8ce2057e04582cb04f200b422c8428816f0b2c2f0409984f237ac10182451ba9001604c8da301a603443388005037206ec05b931502be4d2498c818b1c7a395c73283150675062e98c815f016e4c5400281b90cde19c40c58beb17da06ac343825a8357034406993491cc1062e00281b909ba4c620afc0b7262a395400284bf037639720abce65090a362205bc005037606dc006cd81090a3972005c4350809001696d818b0132034c0688157000a366c9118487250100160ab809903164e6496a81a301a6034402c80b7000a06dc0dc81bb0de2359c05c86cd0f721b84382874502be121c0af92230cca19bc0d5800b056e03ec0b18315062e33ec71e8e370b36107420d8ccd001a0dfc1c086810ba20992005cd89001638fa0d5c6650cde33dc6fc93251ae6380c7038687090233320afcd7d1bfa38d4005c0fb062a058a002c0b702ae02640c5939925aa068c06980d100b219bc3388005038e07143788da900160ce491181ab02be1b843dc86cd01720cfc9ad831517da2fac36a85d31b89057e0af816101f60c546bc41ab81a2034c0c58157038e1bc404c939925aa068c02c8d290d7a02e2005cda9000a071c05b81570cde19c40ba800b03560904911935b062a2fb45f585d31cc1090698a8d6c835705d40058da901a2034c0c58157000a071c37881c5016e06ac04c939925aa068c05f805901721b343dc86e10e0a1d1416b824124460adc07d816309bb0c5471c42b79af235fc20a841c848338d418a8d4e801736a406880d30316055c00281c70de24e646948bf0800b062c9cc80051b52034406981570de2398415b81ab258637da002cda9031606ac0ab8d67016e02649cc92d50346016405c800b2586070c73084dd048236d4911809903164e6496a81a300b202e436687b90e8a1b2c3db86b9016e35dc0a28005083a388a002c0d3019601641bb800507920f4c03844dd82ae3882120c18b273237da005c6d10f2a1db436687b90e8a1c1437092d5034609040b0815f0016380418a8e351c7e488c20e8e368483068c05f80c502ea090416b84dd1c6a36dc911817702f238dc6ad8d390b36013420d842b015913763378671062a353c5f68beb24460d0634393ce85af371471f9289062a09ec0b1800904c509063378df91b62380c703868709ba073c4e440b782ae02640c5939925aa068c06980d10196031402c80b7037206ec69d86f10e42359c05c86cd0da21ee43ca86e10e0a1d143968da90482488c16b83150e0e395c34383408e0f0c54332866f0ce2166c25f84c1082a2fec1338269083233fc34187468b97361425f8d7e85af399425f92828483393425f87311c9102de0ab818b0346034c0688241038e071405b86f105ae1c1c19c9223090e4d6c18a833f0daa172a19fcd89089a35fa19cc1c5038e055c04c818b27324b540d18dbb1afa0cfc0a283388e0f4e646fe84871a511bc637882b5056e38d42438e3e8de34e646fc8dfd090e35aa16bc0b7048207140e381570132)) (q (ReplayFast.packedGroup 6 0x1aae2cd8d728d4f362499b8d6889bb371495d8d44889f381c2a48dde856b38e433782c50bc2001c26e800708be01ac22e844701921a04162800500b219c42278d9b01060ad49458173017235f407a81030d9e357c3d381410d4d167604492af02e60074081859d01ad1a06003800501c2036c6df8d412576368a2e9c17300524df22cec0eb01e2068207fc08901fd13766d1868508a34a2c2428d80889f001c00286711b3603fc6fe41b3800e00143388da11bfe03fe973817280d706c40d98d852516369a003c00701c6385c035800701c203fa07ccde51cc2187430a85651c6a152466240b58f421ce439b836480db19c45ab406b800e036c0718e171c7202d418a800700da19c40358984800f001c07c441d86ba2f32003c007000a107472592231caa112c980441d800e111c19f8449089e39543408e5c843f4ec45b440d99c0e022c10f80d881f3001c7308451089a4cf47254099a5c23872003c099083a03e4003866f01f20b44002934081f338e426e80f900da0c54337867117da1cbc5f544dda626137207cc59d0102016420e809909ba4e6437d80b90d9a1ee438286e1262638e403680810ce20c54453816302c2002407c817504c609ec13f827d1aca35046eb833f00a6030c055413b8cde04ea2cec1ad1c711376355841d8132385a1a0c31516ad04ee13485da81b309246f94099800a026416080d9088e4d249dc8e61089a19bc72e8e550ba613a206cc0990582001406c81ad0d7a1afa06cc09905820014337867106b204ec04c82c1273201b406c93491c721374700833b8b3a398206cc0d90682380420e8e39067616763378671062a1a1c5f6441d9cc20d0622e8e4a8277026416080050cde19c41ac813b1c72107404c82c102764d242ce413b81324e64040805902761a1469b80b90d9a1ee43a2809900da02049898e5d08ae0af41a08e548d0b117c72e413b81324e640368059027638e42cec06d0cde19c42ce831517da1a1c730459da62602622a3c5990b2a477a09dc0810cca19bc33884591caa38e467e813b1c0113769cc806d000a19bc276833b8ce239347018e6524460c5419d8e56883b001433784ed1cb90d061be841c82770c5415a8beb17da02e42cb859d0d0a1b343dc86e10e7a058a07fc0050cde0b0c338835506ce4acc6da4099813203f600292c0813338e403680050cde026422384ed01fa4ee47328451089a373439540fd888e103204cc09903e601b430e86150cde116c22f82bd01b21b546f640999bda06b404080590276103415980b900da19bc33880fd2446398404c831517d60d045f64099a4460ef472e80ff264a0afc04c40ff80ce01b4002866f0d0e240407f80d7057e380207fc1550cee03ac07880b51b7e06740bc8d8681fb0acc036861d0c2a19bc2b2872b0da61b343dc87050dc206b403680810cca19bc3388e651a02137418a81f717d62fb40b1826317d21a1407f80fd0b5e151c8ef413b80da19bc338813b1cba37b4730868717da0c547009275048a375a39ec0ff01fa477a09dc0cf000a117472e8e4b090a04ec6c04731811a1092395c61d0c2a19bc7268e510aca1a1c97f8cc88e0f03c40f546f18b9232f236ac5650da7152466485c91989027669c82931bf101b604e866f000a01b427646bf8cde19c40d283591b6d1af69598e388bab023421441598cde19c40ac406d80da027422f8e390baa385c003c0070d5709246f645d5800a19bc06a867100da38e41aa83671c51056697985cd17f501b604e800500da056221ac59b16b90566269930081b3116c725406d813a056407080db1a82021c0718e17016a0c5406c800500d2187430a866f0ce20ef403684e90d5e10343558e610aca10946df8ded086a13f42a485d508062f62357c0650582035a036c09d08ae01b2355c40d05573954730859b055502d66a082931c0101b60ac80db01c602d404e80590cde19c415e8e551c2e35041be82931c020c542cd8bfb03fa1ee439e806d0b9a0f0a0fec6e10e0a1d140fe42ab877a187430a8671055637b2340c457081a0dfa2eac3dd07b239120acc09d0cde001435781588ba7023421483850042109433a82c101ae03ac0f84159813a00143378159088e13b2243c2cf090d10661ae8bce881b19bc9d1426784ce13b219fc66f081909a6124824d0ba9099e22d845f1ca105660ac82b5010206b402c80b90d9a1ee437087050e8a0cfc0fe8e5483ff030c06a82e883fb0c5415a81ad010219943378671098210542cd841904d222bc1338bfb085616ec00481f503fe07f413d868302ba05d404a91df19e233d402780b2881b0b3c2f0433f813a001433784ed057b117c7304159813a056433780050d5d056604e8005081a1a04989815883e7001497441598ba60af40d6809d1c020564002866f067e37840f9824181aa13b20f9c08b0ce209e4101934c82b3022c0408059017202740028671057e49d4149827504f209ec0f9815925f2392436687b90d4a1b2c3db86c1010201646e98d3d006e09020acc08100b202e436687b90d4a1b2c3db86c10d5600dc1228deb1a620df40ac46ab8d9a1ee435286cb0f6e1b0404080591baa34bc1be803302b3056404b45d3813a10342e94681a5f235b22e9ce070116087c6f9927709bb381c045821f1be6091435f441b855e0ae46f0440d8cde001419e43778cde) (q (ReplayFast.packedGroup 6 0x11041a0ce610502171c986433981de007c00b82bd87ee01da15dc0ef078a01da15bc157000e395433a86770526110430a861d0aca398414082b11bd90a061408ba6856315247254281978210445c6426786261a0c8ef42398cde19c450889ff066a28020abc00701c61034061867101160afc13c801f0277005c0394007800e49bc11c813b1c7219bc338831502ae39645b0868706a6395a0abc3bd062a19bc3388b5716ba12fc2cd82671cc904ee11c800724de1854002861d0ce2159409d8d151c6e379471a8e6100c203bc2a4859b02ae03e209dc615000e18742b2823924de19c418a813b1cb24c2c5ad413b8472001c937813b25d20c543388b57062a09a406180cf0c2a18742b286770cea19c45ae8b5b0b3610446f98e5116aa1514220843b1cce01148f74269800a19c421a8d228473001c937866f1bf237fc703806d077a0d4c3378e030e4206ce3438bac80db381c67b861d0c2a199433786711bfa15942278b5b174e2f145e0831309821a0c2a340079b464c9c0d9800700ce117497c82c503e603bc06b8e390ce20c544354007800e01b471a8d5d1c7901b6206831500da395425f868483e700143388d1523d60d020d9c2c5000a19dc33a8d0f1bfe018407781b308ba035c0438897110211042088874836735cc0038dad1bf9055e5fb815b14964bc4039413b862a19bc3388e610b362fec343833881fb166c0ac40f5826e005493440e3800a346a03ec04b00f901ae02292a0801b388c25f8e2c800f117c2064005801a001c00292d0800f001c04680050ce2038c0b9802b0852035407a4007801a00143378671257a001c0b7806b001a03d416482d1056a39841c0859b056d03d6338800525460032071c37f00d703f4006403585860d62006c007000a19c401a8d9701124a2c0b9802b00d638dc9118429001a38d2035c007006a365c3388089000a05cc00e802902de01ac6f293991bf2166c8e28e6081b3117c19f406b85620aec01ac0352446392c04680050ce2036403586d281b34a2c369406b82e600ac214800d88ae003201ac00702de04ec03593990d024a2c35e813b00d64e643408671011200140b98103005600a415880e3251635ac0ab80590cde03647248d7f1ac237fc01a8141010603d405c8447277213b472b40f580ca016436587b70d7203d206cc13b00d64e643408671011200140b98103005600a415880e32516001c0b782b51ad6055c02c866f010a036405c84470896113494640d9800e05bc9cc82d700ca016436587b70d7203642cd8dfd1aaa00d40a080f580e20f4c11c80d50791036636587b70d72019402c8d691ca200d40a0807104aa0f4c7338555079901ae0ab82b1000e0014337837f251603640d8806b06a635f206cc2b102ae036415b92de81b304ec15982b106fe022494580e30ce200140b9802901ea040c0d981f304b209a404c844d01b109a69ac827b010a19c4044800502e6040c07a92af02ea038c945805901721b2c36787b70f4e1b0436c826904924f2404b8d31052a4d32134c0591aea4cdc6ab41f38d4e07cc26e415782760a049cc8157000a19bc15e84ec82af1a04945800702de09a416b8dad0b36055a16bc6ab1b110ad67098df50b363872140c007050201ac15e848085030ac409d82b306fe19c4044800502e6040c07a80292516038c33781b309da04ec15982b106fe022494580e30ce200140b9802901ea040c0d985d305620dfc9458249050109a66bf84851cad06ce33880d504f206ca09dc2b5067e0ac415a82d702760224002867102e6007401582691bc237a41e8855104aa37c2134c2b1056a0b5c09d8089000a19c40b9801d005609241588e1104d20f4209dc0070276363a16bc2b5067e0ad422884810562038c9a482cb0b3a0b5a240c007000a19bc276806a81c7001407080e325ca12022cec37d0892021420d80052516016405c86cd0f721a941c0859d0ba74c6c6b8459d8ce202240028173020603d402c81f7001e00d41248d5688a30ad419f82b106ff001c69542b5856219c406a80c9000a1b4c0b98029019e0ad411d855306fd10969ee86fb1be90dfe72f82551c2d0ad61bf82b19c720ad400286770cea174c228939905821674340808d084a10a415886ae88a3174c00380050ce2114435f808d244610a46cd802b02e51afe22882b50566174c002866f0d7e167427682bf0ce202240028173020603d4945800702de016403584dd0d4e4c946f58d7f1ac207dc0a081330db61e5437e85c7046d1a9e3388089000a05cc08180f52516001c0b78059010a11342cd8d551ae6050409986db0f2a1b4405c80e101b636c495d8d3289bb001c0358671011200140b9810301ea4a2c02c8e071cca1a9c04193b90db61e5436884dd017111462e980050cde13b422844dd81c2036c26e459d8cee19c42ce4681800e49ba2e9c681019e174c369c0071b451a0600382bd00d6035406482b5000a19c415984511b464a2c0b9802901ea040c13c93150d0206ca15ec0d50192001c0b780050ce20af422b8da31caa05cc2cd802904f23802228c0071b46114472e46bf800e05bc6d58d8f19e64d4a0d9c447000e05bc02c81b3010602e436787a70db21a9c2cd8d7f266e3582353c0590d4d06ce22380d50192016403481b3010a02e496c93388ba719c406480050ba51af60d88d891afe) (ReplayFast.packedGroup 6 0x1940028d0f01da37fc6fa86770cea03e403982a3008e0114978804b1aaa34cc9878dfb01f7110c0bd842d13c1036602f80072732019433a80f101b202e69c680b901f503960728e2281f703c416082e881b303c416082ed000a0db4689405f9c7203ec1b98007273219bc338805f1c2636f46ff835d062a2f4c5e782b701b2172472c405f800e03ec1b981592732017c700831501fa04ec0ab866f036702fc06184ec82af0194039413b9c020ac418a8e191b860d7412040fd8cee19d43388047008a4bc402593450886285c50c84111429017e00380fd059e03ec1b98159035a4e6421292d50cde0cfc061845f04ca380402f804502ae1b3436787b90f4e1b84382873f082a177407e805f00ca14fc09d83d300ed04ee09d83c31c9505669cc80051a2209a406c81fc8277112472540fb800e03ec071405f80be392a07ec45d090d03ee9c680ef05824e64032867505d202e694b82a6813b022c8ee40079b46001c71c409985961792036c061009201da035c66f013a0cd45c94007800e01b404c806b01710396338831501f901ae07280e300c201ac07c80ed00c2022c33a86710275039607280fb1bda038c07c82b281f70b4c0dd80050c3a18543388d11056a4e6c03080ed115e035c0ac845b0ac903960028d2301f6387205cc099000e001405c8d191bd6384c07c81f28173001c04c806d000a02e40728d0d00c201ac0d940e581ca06cc13193a1266906ce04586750ce2096c06680c1036603e409dc2a9027609da07dc0f90471039604580050ce2344407680f901ca005c022937304ed039600291fd1a2102e603680990172098c0d940b981f6026603680070cde0dcc04c8e131cb236f41ae826726c5026604c80d1018a001c1b9806d0ce20a4c26981c5017209d412d829501ca36bc9978db281cb03941ae823926c619bc133c5c916e108e61558df281cb087c260866f0ce233e470e80e526c2479411c85c916c108e610f866f02b60cd411c80a91725039610f84c10cca19bc338826726c502e61b9841b0ce20aec05c8db10502371205cc21f098206b404086650cde19c41ae80e526c6104c16b805b01721b443ca872d057a166c2cc859519ee2d445b886411c8d0af60d68e431c0d0aee33882b527361dba120c671179a2f3c25f859b1cc9026672a80070132385c14982bb0481099e2cc859516a2099c5b842bb9bda19bc276808b0ce2035413a82950567090c6eb42ab84863772149c00706e60a4c72e42418cde090412dc08b0cea19c495a82748133001c1b9806d05a6026415981fd00c2096c04380e701ae116c70083150555096e003806d06e6026433b819d04b60acc33784ed062a116c155c2ab1c95096e33a82a50cca19bc3388e0719ee36c4699835d02f228844ef8a13144e288c26085af06261a0c12d41fd800a19c46918d0f1a12166c18a84188133106c3378671056a37846fa939b013238744568bfb17d61a1c0fe8e190f721be497c933b1c2101b633a800700da022c165867104ea09e410182a9003e005c15d92a10ce20b2c04582790406058215dc005254234420f9c2431ba9058600293351a1901b6337806d01a64b2a07dc00701f605840f940fb8cea0a940028d0f1bea380c25f80fb14e101b60368e54856f19c45e6866f17a6136c72b42b3800e0dcc134806100d60992149c4bf043d099633b86750ce20a940ce8293062a0acc15b84bf1b8609946a142b78ce22f34540835d04fe34b2159c6711b6634d470c8179097e285a149cdf51a6636c4701817906ba12fc5104269800a19c46878d111a1247ac18a841c80db37b400380e300da0ddc0b08263808a47fa0d1c04500c24a820b0c6750ce20a94700831502c2385c72e827f097e2a020b0c675054a19c469a8d43097e2a0407dd30f01f301248ff406d800e038c20d866f00da0cf4073805d035a0204700831503ee055c36687b90dc21c14131827b25ea03e40ba816102ba03ec2e541579c2e36fc72e80e5258903e607380610cee4bd494e819a80db001c1b986770cde19d4220819d067a19d415286770ce2141470083151cba12fc50b8bdb17ce2f34540809503a234b2003cda31c723954338800701a2031407c82790cee0a4c30a81a300da187433a80e308820ce42ae834081f3001c0d180f900d903f62cd876e81f309a405f80cb0c3a185407c8045057a15740ab831501fa187430a855d0cea19dc3388e6716b6027421d857107e22d4a0d9c0050cde348c8f581b31a3d0ac625f833a834736a40034157817e032c00292971a1d03e633b86750882380418a809d8ce22d745ab841116a901b604080070346034c975840d1ada0acc0368e371bca398471a86c306fa055c6bc80fb01f2166c6fc809d24ea373c01e800f0d4a1ee436680b9090a037451c40f98c2a3794069840d1cc238d42a480051a2a18742b286770ce203e45fb84bf02b638f452581bb13ca066a0abcde501a610347308e350a92185430e85650cee04c40db8d531b6e12fc07c859b1bf202741498179033a290a036c615000e034c206861d0aca19bc0368e592616349c5e0406d800e034c206815705263984338806d05030c5421a4269800a343c18a826882af185430e85651cc237b433a867708820ac4140400782ae19c4003808b057e09e400f801705260adc07180ef01ae0aec72a86750cee))))) (q (q (q (ReplayFast.packedGroup 6 0x124c3ce47bd8a8e11422fbc4c10bee493a3dcc7bb05e64c5c18f47b7a6da19323d7c53b0ecd1e9e179831e8f4b021403f84308f47021404187948f431eb43c7479da6da493a3cac50f0b491e4623284c88f170b24192934e8f13021c07480d68f0f005411543ed87060fb490c46f383aa1bcc04b477f80a202b23bec7310baa0e140f846c180a608c201dc03b00b603743be81f325921b023bec17d012d1dde26681a08eeb1dd48aa83e322991dd61ec83dd22a11dbe7cd85491f151db602280ac8ed30b0c17441d7812e1bcc0eb475d81de012c8f84757809a04aa3a6c0bf05d11d2e28d86288e8f1d1c0a0814f20ed1d1e7d8814920491d160d18198871f0e3c1c686288e870e1c1d9473f858603c41b582e48e7b0814118473b87de0e0239cc0ef0d951cde1b582c31ab11ca60e387288e5f015c1d9472d826e00ac90c46f3a6121bca395c45b01711ca616892048e43116c19c471f88b64862389c02902551c4617983188e1b0fec03c4705876e16f480f4237a53608da381c29f0cf91bf61c19218876b00b41da46fb8b7a10ea37cc2d10bc51bbe102822a8db31b641a746ed870602e2370c01f04551b7e2d983888db701248fe46d985a20f2236ac3a90b7a48e41bf46d38a660eda368c761098504b6014812c871313043398360870f0e241c386288d9f1adc34446cd81da1b2e02391fc8d87121c35fc5d309e11af64f281368d7310bc2cc84868d63006490046af8cce4c12356c0dd25ed1aae04193928d5301fc99446a78c66481a352c56707b51a8602992208d3f19c491541f3834e07ca04dc07f01351a7600291ea8d37014c11546638ce248a2038c6330cc5016602c80708b4719a42d145a58cd216922d0c6690b41167e334859e898f19ac26344c38cd6130a292c62d0a49149e316852682bb02040ae41638102058a04bc07f012d08de02e82368267016c09943038c620c0a180c63106010c16318830488eb18bc23a44798c5e11e223bc62f08ed11ce317847285ff18c417f464f8c56193a344c6670d110c663368318899319ac26444c58cd6131218fc66d063d0c76336831c863719b418d46538c56194a238c62f08e11a2e333868a8d1f199c34745298c5a14a2290c62d0a41148e31685228d331ebc3d2468d8f5e1e1a342c7af0eb91a0e3d7877c89031efc24046818f7e1c32224c7a7089119ce39c87368ccb1ce439446618e721c7a32fc7390e25197639c87028c1f1ce4377460b8e721b7a2e9c7770ee9172e3bb87688b3b1ddc3ab45998eee1d322cac7770dd9151e3ce87908a7b1e743c4453b8f3a1d2a29cc79d0e8514de3ce877e889b1f2c22645358f961e2a223c7b9088d13763dc873a89831f1c33944878f8a19ca240c7bd0ce511463e18672889f1f04339444d8f46182a007c6b1001d112e356800e88931aa400744478d4a003a221c053024910d6032937c885318c49ae44278cd64e42212c6670d19108e0dc9332883b022c91e441b811648d220cc08b246d02ce04380b2815f021c05744158c6a14da206c08d08450f460468426847b019411e423b80ca08ea13cc08b04f109c6045827084e7022c1394277811609da1e7c66f0d410f36337869e879719bc34d432b8ce20caa1e4c66f0d310f16337869c878718cc32e438180ce0f2a03dc06100f502b604380ac8157021c05540b1810e02c209bc063026d0dfe31a853486fb18d429e43778c6a14e21a9c6350a7501de0308076868318cc32f433f8c661982196c67106590ca63388328867b02248e3416d811205b20b5c08902d505c604481708677019c1e6433980ce0f3a072c08b01c90c4e002932285af0e2c90642d3809247ca03ac04b00e90af603291c08577001469142b7800a347a15ac0051a390ace0028d188563001468b42ab800a3442149c0051a1d0a060028d0a84eb00146844269800a3412133c0051a0509960028d0684c7001468a4241800a348211cc71b03fb1e743884173836e4c9a0b7c5c1054503d603181b701e903662e0843a8173019c1e84073837613aa035d21b09d5017e0249226800f02e471180070172387a003c00702aa02e40b7805f06de01cc0da92bb0cee19d4220806a80e7001c05c807301f502e600380890ce202e40da8173003a005493480e28173017c1b9830680e707f406c80610cee01cc95080bf017107f608189e524cd07ce07b813f026507b6153815981d60bb207ec02b07710396338933080bf19c4003808901ca06d40b98015003a03c4002805f00e6345202fc671011206d40b98015003a03c495d815502de017c03980fa80d701ac10f40fb800a344a02fc0f106da01cc10f80050cee19d468c84110882017a072c00701c6489c06cc047011219dc338936e81730684957406b8822017e0358b64801b019493c40079b460034003805f017238340028d1501da4e646fc8e3700ca19dc33a80f900e6373c1518047008a4bc4025827d1ab634e407d8e328173001468a80ed2732019433a80b8801b03f402f800700ca038c06c8159001a0394718400d859e087c9a8800c82b303b433b807b00e64bc40f681e9061e12cc0abc1bb0a01036602f80e301da001c06c806506de01ec039801702ae0194307861d0c2a0c3411e85890cba0fd42ad415781c6001c032805f01da01cc00b91c48277080416792b081fb017c003939901b2) (ReplayFast.packedGroup 6 0x150c8d34e338a8a15248dc4e318cb645f2716c0cf019a019c03286471c4717842b14e218b9a1a2270fc6bf0fa51f561af86730fa938761218ef09c37074c4364e199bea0eda702c06700ca0f7c12691249c03380432d8e049c2f3aac1258eac9c27033405e82ec9c23093412a90a8900b0d141b947d7900a1f5a706d0011d0a09347f64e059c0a033405e806500c6018400e80111c1a384478c912f20fa09248ad82ed05d20a641b6827b1f3e04ac866803b205138463228df500ce01940308e111e163b642a2888a9c2319146fa80cf019a02f40328255049a445417685df1bd538366f88e0580ca01847028e0d1c1f43641268ec69c1b01940308e07848e094c76c4e0580ca0184701cf19225e09148854e01819e032c272917c9bef37dc3f04dfd8ffa0efc3f54dfb849209148734df980c23bec032911b019a02f41768249229137de031806120c63bec0a290b89beb019c0328df38a2615826f8c011003e08c26f7cdb713bd37b608f8bd29bd7493432283670681378e1ff807a8e1b005c95846e7808a378a364c04b0e191b1e22e83808d57155468d42ada16a0924857400981a6030c0f74003a4764ac2000c31504fe000c0ae800100120ab2001c6e70dca1c2436386ab0006025a0b1c4bf02c50ab615686c89bd30e4c3144de780aa0ee26f2c10d026d378e07380769bc3079c2824ddf8f8a36fa51ac4510a8e167a408c5470ecd1fbe3f788111266047c51a4811823604844db47ef92c627dc08e8b268faf1f5c3f781210fb920166ef8805023e20426efc11d0236211a6eecfe11fce11fc7d34ddb8f561dec2904dd78ce219f26e9c6490791373e31d864c9b9b011c03c4a81873a2a0423a86050c12149c6b8830095031d543ac85370cc22a026e3c607060537161ce8dc38a1e14826adc5fb0bfa356a6dfc4cd0a0936f60dc8cfa9b7316a426b8db90c0a17ec2cf92950d1136ee3378e6105a217726dcc4d70b522fec6d84db78b62128c2bc839d144d36ce3168db3242a120414287970bdd36d633d819d033601340574d958a2636526d9c4510a7610ca6d8c4d7098536be2e385110b3d36b62e080a905490eb61d283ad005d03f600a80fc9b5301440594da786de0b542f54d6d8c6235b23ccc6830f31368e32383409b33113c92182fe8e0b0234043802700261c1421e4d97823a35726cac58706fd364e1428f669b173cdc216906a94270e545094d89818e361e01292b09b0b33f42794d818b3a11c26bfc0870046004c044812b033d35f6267844091b316ec46c4d7b89ca0f326bccfcf1f8605e47934d77860235d633087b5249d35ce2918d718a6e1c6a6afc0870112357a6b7cfc902f23c826b6c719085135ae3d58717085135a628785229a8b022c6a28d6902f205ec7e64d699a8a021c0458f2502ee3d426b3c62b26da35962c0864e9abf13340f2819c91b316bc46c47e39abe354c0f287e29ac310442cf48878af6148a440c411098521ee253886b88ca11ca3f1c86b0fc620ec44382f31ac20c0438e859d10f6129c23984651101358608f887a9abf1f7c43587e3107621ec17987f186021c742ce8d5c8fbf357c6b087df02421fc26b0c11d0236212a6afc7db1012047c4094d5d88c612542394d5b88e6355e1808d558cc21d626a9c0870046004c044812b0331353e22886b30bd11e6e3cd84509a8f114429b85209a8b021c04580891e7a42240be8fc09a87031c05d82ec9a83004c01282309a7b1ef42d04d3b88a234e635985ec9a6f19b42404d1d8cda347269ac5b3090d34c617992109a5b135c262409b80660164362809a9a5705f40bb8f449a5317248c448ad915a113a693ca4b08e1348e0bd8f589a4301440574d1f8cce16bc2e7926c9a3b16bc12e87bb262e0c62107c20f042218a268dc20104751cee1c1873a9a3318fc3454d178372035a68ac0f11a2706ec06b4d1188ba0ce2138c2bf0522080c1384d0f83720b0c1b5834e9a1b16c45ed4d0b88ca1312684c50f0a4d341e67d80d701120cba682c2dd23d11e863d085a08f6317ac35987b08e8f1d1c6828141029e420c2cd90589a0b34140a48fab0b363ee2682cff90b3640c2681d37509893406183833e8d9309fc04b86c9271133fe2ac823a99fb174c2434cfb81160b2406b4cf9821e499267bc0570a6608c20fac1f505064e2267ac3530b7a16fc0594109837a042409b4cf38b4233c6198825906512fee2e587d30ece151c2e4859f0bf21a225fcc29d05df03ac05742e785de03041734bf7a4861cd25f8c371032619f25f6c4cf015206825f4c5810af62d125f3c5730bd52f6e286852297a7118c2478472825f174c3e94129825e00540944bcf8b921a2a5b8c5b10f752d86164835696b718bc2284b518d061e3a540c3030c0e149a1ddc63108a10ec61d88019077529fe22886b30bdd293e3c9865f237529361e186170829292e2ce84869473135c2794a278ea21dec290860508e1288e231875108e128062d48a0094330cd418e47a58b661e9250bc5af0f7614d42d14a138ea611c2508c4510a8e1692392c72524864da2500c5c90b4527fe0f2837093cb14d43a449df8ee213c24c4c517005d261626b84c692030204042879108ca1d94456c75308e5229e31c924e90df0b241aa47cb8b6610c23e3c5170a2a00ba3e2c1e303ba035a3e1c2dd05151f0609081808f7f)) (q (ReplayFast.packedGroup 6 0x20c3d185a510aa17e42df8d65204a2072385c5a7010a01fc0418deb10c20a2c387870b0f5a14d46b285f90b4940963d58681051540061a283ca9bd709ec2d3807f01060c1c6f587930cbe0a2a6f5c5a70102021404185a31b5e28043d185a50b8a223443288550a1616143238dd31bd60f2c2ae81c7068a0d1c20d92b1212600a49324fc18b4e16fc42a885b0f4615ec3c687970bd53d9e160823e9eb300a400a82309e8f080411e4f0f8c4a1582751c4590596177a74dc39f1a1139ae2d485b30b62322a6fec5b51561348e7358d23211d31b66368c6f0b8e31c2636c5cd0b9231b2352cdfd0d49390619782910d3d386678c8dfd9f823a8a6fac5830b0231a23b6c11124c9039e073876c9bc718e48e6868893ef0cbc1ac441b8412106a45dc8bb04923d624f3c0ed1bc517762ee89db0442279a2eec21b043a27da2edc5db01aa17726edc0510155239e24a849b0942329a470c0ef1bc5230603d80790186006490c48598b6e1482369c63b0a1a376c32744bb89261264470444784863a4a0fdc4cf03410016031800500c207ec74d43db84863a520fdc3d3088e00140fd806300ca0f7c83e90530da6091482341fb80c641dc1ec906a800b12ec1ed88c1088e21641ec83df03f6464c32d83d31c82019489080050492239c8a791911e1e13e433e44bb87b6111c1e984ba91cf1214223485983f60f6c46084472002018442c44bb9c3212ea42cc65b20f507ee1ed88c1204a07ea25cc46508e107ee1e983db1182111c0fd8dfd0282008400883b710b237d432c84b890b301940308f4710b2151476c485991ce047c42c4f4780c23c6270cc4850fb937f61ed88c1088e0f4c01080111e8e196470c8dfc9e8f0f4c25c83da9e4f16c42944cfd99fa13da778c22b06a51bce06e86f29c833c9c7204e7d88da18a2735c17d02ee3d1a1edc4471cd60f741ec918f00ca44b41ed83d30da63bc2735ce6b08fe111a735c0611e2d38160a08efa9183018477d844707be019c0328e7d223645fc1228e6b21ed111e033844722d91bd6124912a888f3d9c84184470dea381473588c09c0b1bd403380651c0a44ac12491569ecf420c0338fcd2106019c8128f669f9b46341f291a09ecf46741f1918c8deb0db47094447888e019c8624447888e420c03380651ecd111e223908303f6019c031906f01ee384c1ad86f49ecf3f3489248c19ece019c7ac88c08dc30044370444783f605d43eb41f7810607dc223508380c2019c785507b9e4a3c6283bc06300c23a6a833c06300c2121413450618a260dfa81fc249049e3f6a818c2451fb9409632d900187a612e22a5c5cd0a953f8633083049f9f18f49274fcd8492454a1edc06700c20f6c7e0c3dd07be46b27dcd05f049241527d8c3051f5735c42944f6785aa09244604f59848a43aa7a8c2431dd53d1632283c29e6f14e41f54f278042004431a83b69e2b3c542168e7683f738c40fd4d759aea4da2751d19d07ce46820fdc1fb00ce406a0fdc1fb07be40a41e981fb07b201947f78ea3202907ee0308e8883f307ec0fc844c8d6b1ad43264f2587ae3c12790c50f0b56148a76ec5130829387670e8edc9e1f033405e85930b7e0ba2356c0810d593bc612291088ac71c5c182455f8ac6185c2af4ea38da609147f24e9fa0c2051485b4e7da2da39b61ec91668da7008400886d29cd714cc6f84e698b8202a42224e678e2e0bfa732ce651cfe39a40bc8e7c9ccb3994736817b1d4539960be81771cd5398632283409cbf118c3214e5d877e401272dc5b11b0939662df921c9cab16fc33e4e51823e11e2724c2df1ddd38fe23184709c6f16242034e0185be0d92472c47f207d2306033806500c23b5445dd0d7049e444a3eece011c7e38dc3ee83c31c9239444608e3707863954008801f0462033405e806505da22ec42388e505be08848694e5780ca018476c90d9049e4452460ce370786394406680bd05da395c16f848f1181395e033806500c6444c23f904e9cab033405e806700ca01842c58ed9224a0bb41ee9115116f0b7c45b4e519ca2125c4414e519caa004400f8231019a02f4033806305da3944122824921d611fc8214e558b1621c2728c0bd019a0bb40308011003e08c47288ebd05be21b2728c83704422222724ce010fba3922727c243048a3bba726cd0d0f3f35c417f46bf8d7e1e7a725c0bd019a0bb403280610ff73b6c3fd90da9c93033405e806500c20bb4723cf17225a09248ac4e45a0923b240a290a49c7309240a78fdc919b3a5c0a18e848fef41540a290ac8fbb38fc71b8e0100ca0f0c3fb87dd22591fee12791168fd70194031806111991f76033806500c6004400f87eb0b1608c472287dd0ff6088481f847f21ad233675c8149207d1fde7238e388fd71fac24d849f11991fae3fb84970fd538de06780cb1c6d38e670080611e2e38e4700806320f209248ac836d219205143f04e3f9c0238fa723c7e11c8b126c4414e4380ce018c0308f1b1d3e11fc7874e399c0238e471e4e3f80c6019c8d5907b08fe467a71ec06300ce460c8b8847f20cd38e606780cb067e38de32284ea9c6b04fc74c4e339c6605140a58fae9c673f3c0a090389c630074008812a9c5b3bfc8338141201938060658e01019e13ac7188e331c5a222a719c0cf019a019c032853f0bc638cc89991290a8244d2719ce33234a) (q (ReplayFast.packedGroup 6 0x498a970c1cf1b094b7e2d985b5154d4b6e26b8e20a5b316d42d88ac6a40318f490052d7a3b21eac3038e66a5ab17f43cf52d388ce130a968d2431b8d4b360378152a5970cbc19582c904e54b2688d82491df51ede31587b6a58b0554960c33106594a56918924ea46f08748f84d198b9e48dc94a8d18a57f18c4656928715694af691b9295253936066e18d810f0149862679260a577063c15352b9a426370a95ac11f08e54abe1cf8d26a5534ac42b052a78ce2479a952c057076d4a8e2d78486a543055412c832ea53b173c31f8688a53711946935297823e436a946c01923f94a260aa832c9b8b37142cf5287844a47c2942c0e901554a0e08e896a8f2b09643ca52819aae11e290ad2150f0149e626c868894c316ac2d78a6093130df420a83af131149de6b8830499fb074c67e527589b213c2937c6250d3d49b63399382a4d318bc5d984630b5e22b292ec4b50785349e3178d26a49718bc9258486a4a3047c494524b8b3a211291ec7590c16054a91cc645079102ce02780b29bd30e446f44fe19fc21302552c5ab154948de28885cf0b3d48d62d785ad14b1322e64585b90b6e2a9a645cac70b76322a552c5af0b5a2a92915c12121b548a60028870a443013c05643039ae20c0a86dcd5b21b548562ce8478a41b085417f520784422f6a902c61b0cc5180638e86610b3a13043008476a40318c43ce51fb89b249728f9c4010096101a413c827078947c6334850f0b5647be9098522946b19a428785ab146947ae0908900a3bf0db48fe80faa3bb191c2b251cd89aa36128e3c64109b61aba8e2c1cf19f9470601585d4a34f18ac3168b4491a70014469491d89b224728d2c2bf04f1467e014802b04f203542ea512981a2034c89451918ec6277a8c1c1550f4d43662d890d8a2a300ac00c812aa29b160c2f45135804244d2328c11f0ca11e562d58794a26b033c2ea513387261752897d2510e2134c633686311a6144ae23b8a118b3a1e02443c8870be617d42d288110991221e3dd8a110ec2221a108c21104061052894c279005a1752849cb2321262caa6e7c56f1b9d44561d48d94a1b7493c67fc7ab0e2e1d4467f5093a1262cba86cc5770ca5435e2c285132111351e28685690b62351a830c58520c142de52584768d3305541988699216b0bc419550af8f2e17a2710c63f1c41424e5f38b24a11f143c40e454d905e17ac121854ca113191c2ad50838b9a32ba83dd24306093866090811f12751a963528e18a0ef11943c8924b08e1249e090811f124d41be5fb8364a0d7006411850678c1a19f2829c57723b1411e17182a8a04b18cc33e501181a207ba801c7a724a210a27e0c5c719613c962b2855d0b12486274dc4b30a0139a62c4855c9c9b0ea41a94e11884a2d326f5c3af04520d4a6f1d00320221a1c8064dc58c0e0c026dcc62b0c5e2cb26d7c3af088936ae110857b242d24c608f8121126136862a28de2942319a45084d678c72359a6cdc2df14fd364615f82ec9b1f11e46aa83049197001446548438c5a210a489c579122535960e8817e9a1b082416382789a1319141e248438cd216ac4214cff88e6182418047b98cda1ee2421c50f14211b4e2d88ce48ca74db432942af873a210a0ebc5691c990006157800081bb03740eb456b8ad61b4a2a5c63f0a950ab670882ac903b16c440e41f78b563a6a02ec05d03ed2fee1ef8f2497cf17246dc470589961c120b1c1af02c5244e2d58dc491ab16a45fd46a980661aa2105c20b047923162678e68917316ac68448ab8b5236ba417c5691a1907ce1678cfe80b7016c0f9418b810202146d092231b36020c6c893991b1e062c6d5861d0c2a20ba0b8c67102e200ac95680d30baa06fc00348a38196018403382b1019e19bc83384ed056d1db60e0876c867b070419e48878c0a132242dc08101061e9a42ac45f0596035a417c5490aca223218fc45b07d90a26144831f0c62169c040808511f219ac24385cb0f2223a2415c6310cda1142413c61b06511ef60f28dbe863f169c385831e8f4716141e1855d0ab60b3422d83ed001a0dda387c6310f791c2e3348631010a01fc228853b08610c7e31885a7010a01fc041831f0b7e16f446b88270cd21ef42d18a011b5e16942e288df111a181c32483cb0e16474c145470b86620b7445c8d1d0e150c7e38786310b4e01fc04188d50b8220ac48786690f460a2c16e88c50f7a19a404080850106168c5008daf0b4a1714489888d0c0e1eec324931707960c7c1a288aa8f4719a48e9470f8b4e1c3c41785c10f46235a387c5a7010601fc112828d0e1e490c32f863105fe180c260482f8b4e20bc3d1c7a30a1e1e3c341881c908b047c6ae481d8442221a385c8a3068a237a144c2890e1621142e0881c8e17216c42a85a7010a01fc21887490a6a1c2a50bc669142d216e14485bf103b0b6c40e48498c821a22385c7a310b50a2642d8deb0f26197c6f5878d0f2e359443085a710922234323828910ca17247e085eb103a159c3858340909337ac3c687970b4e171c5f342899bd61e3c34185a7051220742df85c110aa2114287857b10921482144cd6510c2169c03f80830e160a24730821d0b0a21526f5cd6510c2169c04280831b5e28043d1888d10ca21542c285bf1cc21c2c40e4849873e21226b2c85b1bd61e3c3d6863d1ac937ae2d3808500fe) (ReplayFast.packedGroup 6 0x1f72569cd2d0902121c3cb87cd0b9632bc6628c8518e233ac2b88ad2998b33146118c5915764b8e2b891c2a5b72e746428ba8954704649749169154619a42c2858b0ace18c4240879726ca4b6c8e192e2a6cb19a4318916909021e5c2e485e8a5cb10444554b61865e2d8419552e3953a45345674a99990a4ec454c52db981230cc8a6c5c722992a8e08c92e922d216142b38a8d0c6234b42408aa2a4d3005c0149374954729e43e68797154638565d492db178130a6014802d08d92b3697192e5190a135c2e587d30b6a38845664ad395462b4a561c5cd22992a8e8e18c36951b04649b7933302324dbc5468f45091a2ecc3348b9714e649a408f89788fe3047c3f84a8da5d22a8c318856715862a343348a7e95870b9c5618c2905ba38545518ac305b64d929b7cbb725d22a8c31886671766120424387bb0f9a172c29a8aa317124c4c5d153658ace29fa998d26f26620e9c06580cd06ae4de2998c4cf0b7a49bc1d793a3276d2a3616d82df15194a2606184ea997f17243674cbd868a4cc2483c357248d240e333866919dd086622b840c835f0e649174119a5d204646dc923504322ce40d78b228433046410c8b2d25d22c7c59f8db908ca4cec5a54219a5d204646dc821927022b9c34f8adb094a4e4a371c4d309e11a7e91a8b15072f10449df4219964a48d40d7d3810f7d057659e8b19246a4e0424387bb0b96472c29a93128247047c43d4119a5d232f45d59341251218c4243859926de04640918bb517221044217846f26c9048e2478cda82334dbc232863126824a24243859d253611cc08a811902462f1c0ae863108ca4cf20aec39508ca18c49449341089e490c24385cb02ea0c44643890712062b1465f839723ca05540d7869f02ba0bc417f82190dc54dbe9a086312512121c2e58ca7196631ec8dfc411237d32f6974936f22d232f45ca84a5175219a4900533584064cd265eccbd193618c43df529789564a5a9b7d2e926de4f14335863122d2113c3d684a51f9d4f1e2898376a78b2a8c318866b0f7f18f43df4d1f89a60f12679cd1f0b9e1444679536fa6de2e5c5c28b9d082218c433593bf890e172c8df4b4d83a60d924efc46507324efc25c84110ea22d344ef53c389a6130a9e0c4650822128c9dfc39908e210bc224c53b0ea9086610c8448a6df4dbc2dd85ad15614dbe63c85af153d342e8f08d0a8d3f4eb434f92cb06a6005c33d93bca46b48d49b78a64a74b2c545919093965610448494cbf990e4e9465f91cf19b54ef60cd819f01d202ba9ddc017005a0eca65ec66b0cd232f2983d3ad0d3e1052696c669260d17de2fb866105fe180c2fe879c990b11946964aa3990a16b42d78aa2990b32142dd8ac2a773145c28a9360a76f4eb42de837f082a0e9c10293608f431e843274dfd8b5237f29dac66b276719a464f4daf899e16f40528daea76317248a653af85b629fa657ccaf19694eb631285172595305e60b85cf18354de6195832d273a0be49bc53ab819a0d5a9bac12b26e94e9e16c835ea74b32fc2328ca69b6303146d853a3810e023422053a188c6349a9cfd15d048644c29cec08900364db2631c21126f109be9ad83288427007c109826f01ad127624e848f0932239c4de449d893a124c6315379a6f24d8224ecca7093a31229cdc089004a4b2a631c49118c54e5e21389b2a26b44d421d4ef1805a006428a8ef090a3214c4289360969b2d3426b8b36a66719141a29325249a117c27280c526654e5698f841115cd464621384d523214e4e573933915bd4e46398938b88ae116491c53898a22171c2d053818cd619a459b537f81a20d34923537d89b2135459d51b38b9213648d948d5882223529bcc0cd04e54dd69a4832b0372066a9b9c62b0ca54dbe2dd8b1ca6db0cac196808b26b54d969a0863126ca48429b3c08901160cb29b2c60926794d8e05d80c503de354a9b0d35b005e4d760b492caa6b70be417d802ea6ab0224043819ea6a7443478d824f22b94cc6196832b0116186c99852118c624842902d20526494d461a28370a69f19ac9a6c7bb0ec2109a9a4c19b033e03a40f753418cd619a4665533d97562e445e3933b89aa479299cc411263d4cde3358669175117de3da85f6a66b0afc1395333838236c2998c345248e0cb4997c2cb07954ca6194841d0c514c961a283c4a6471eec3b091cea64310442d24be788222f9a971c5a925c54c7e26a9191237d4c7626c931b8c82172434444ad895a33f2972c5a90b6a2aea96fc5a925c94a2694485ad0b5e2aa2944cad10b7632528bcc5fb066216842628259251145a62d492de9f0745e48b4842d1f054c660f08372a62b055419547d58faa1a2a424c4db10914c4e2e4841123b64c342cf8259066218141968155239d49be1bf926f06f94c3e10d82fea58315842ae911588ba48626d8c0d1038e491a4c2c5bd2229169633487bb0ec211442a384d7130a36c40aa86050bf6169435782592581235623384db11aa130a986c5c90b3e17e434543638662072c1b1530b8e3614dc40e53078cce19ac6665305822a4c060e5819aa53719ac94d52ff8ae229fa97cc4810e660d9297bc5c50bd54bd62479274a3f7123c8fd52f3a6961012976c2dd0bd94bae3358abb18460b7470a52e98c6a19c4973c5bd23cd4b962da8ad0a5c716d45694caf993e4b6c657526389b2)))) (q (q (ReplayFast.packedGroup 6 0x271455d92eb169921463178669156e21441cf916692b704644ad8b9d170a19ac4c68411135a18c49df49ad964e18b44b3c4672675256e335898d0c5e256c7a2848d12ce2a244d6929b090e0e7c2ce8ded13a926b64d68b42951326347a2896708ca18bc99d49ad873e4a6a4c6caa51915259e246862f0cd6259c69d897292cf19ac4c6924b15e9256e32285671cd60c1c19f848d12b62a2463e8d57135a275411089669aaf30b41108afe95131914183833f091a4ce24d6c66b154d256e317866b135a2a246ab89a912b64a1c4a24d578c5e19ac69dc1d323992a266068a89250e2bd267ec94703a633f255bc62f156d33f626a84f299e719c4965832f005200b4236820e99d718b48f84c7d8cd631f4335862f094e333467e8c2c999b0e7c25c8cc5942214a255bcab7138532be334862f192f484c0fb4ab7956e2d3460f4c93873e3602648d24d059609ca642cc9d155630544d9862d169931f64ea8951073e36ca59ec11f1aad2cd60cd875703392cae08f8d8e96330b3c0014ab9823e4a0252fc6712651266e24b849b13311a7e2488495133516962c58f4482bb19a49514119a5d205742d2916902324e0434f8b3d16622c6459284650c5e4ccc52f4a7f89522c2a52fca5f18fa2bea34fd333270245a434f8a6516562bfc16e862f090229fc55c877114b3159c2e28f4524721234371469fa7224e0452c8b23162a1044729869e94b319149c091690c5e296452e8af9157217142e3924d24722cd43d1c5130f452966317938122d2321457a8a59169a256a642c4650c5e10449e08c9118fa321452b4c9195e632162c58f45091a4c7a63ecab923ca318e2e284d32471310606a82cb1af5303e22f84e4963b043409c4aa78c5e129c67e49ad954e303c5a689ac962301bc78b4aa18c920f2a543c5c5066249324d2c2df150d247609f84f282bb16940ae8b3d123a1694620815d0b4a2cdc2d28b1d1656259c253939482bb05742d28ade90a32a844d28b4d1815057648e85a5162205746d781190b7a0ea42c5837f0a2e1454428415d962216945928b410c5e0572588c91d0b4a2c44620c3a91b5e16f408c858b24de0dfc04493b916cb4df43ee4b119622169459785a50c5e1194590937d23c92d360e98b3ba4da1302588c5a5274a18bc23284d723ca2b6a567c4570e612b3616d85ea95870b743cd4ab985ba34ea546c1551a15277e3b084c4923b16949749235123a2d045858b19164a2cc41cc8491167a12e43aa874f0a8e472c3b09312923b2b6c91a891d151a424c25189de951b2c4c5f38b10923b2cec5918b090732128c26c9259245d1c4e25a91f88b9f005c38945a582321694999811925d2173c5468ab922d22e74696863109021dc43dd91cb158624741e1864715992b0e97a8ccc957334b455c8a8d0c6216b43dd91cb0ec246fc98e8bac957304642d285cf151a4ccc9748b8f25d22b0c55c8155170a45a43188d2d0f76472c5c985c9159e31f4569c4d91c412b3e9d686310f76472c26b8ad30c6e1a22561cd2d0c624ba48b4844f0ea61eec3b085130c8e0f0c5c3848d170a11942398ac3023e055456989b0958711942398c85023e26c255ccd2d22d22e1c31884870b9612043e68c631725173e08c85a5151a4ba42c585850ace4ccc8b486311a5a12043cb85cf157217bc2f485c90b8e0b6c5674ab98c6234b4227875309021f343cb8caf0bd231b42518399253611e408f89c48b9f173c2f485c90b8e324a2e7cc9718822b0c64845a58232169497485cf15252a8e4d98b4d05ba2aaa549c3071cc12a469de8051033d247624684d509e1173e2b3858b0b0a45a431885cf0cd212043cb891d152230848a68c00952317a48e185c71571247631886690f7614d448e8b65082222ac53f82db152124763348d9a8b9f0b9c97591690c62173c9d78a928b9f45a46cd45a595462a3408c891d0b9e144c32392e90b4a2eb428986470b4a18c46969169090e172c8df8b9295330e6469345a59a5a18c48b484810f2e16942e48a9915160b6c2f64a99a5da29c22d2c63122d2121c2e58ceb0b4a05542088ad31709173e48e8d2d151a18c454c916909021e5c2e78cc522d22f1431887bb0a6a4b945c945cf8c6234b48b487bb0a6a12043e68cf3174e18fc2e785110d1616841988259065a05546fe4e15875a0dfa679c5a509ae104494e8b8c998b332455f8c270b8e4bb2631c5a509ae3214208929d18ed2a6648e8aa3151a16f46d78cc50112059c54c83a91de20dfc631862527724eac1944a999b5e33140aa85a9011234b43188e15072a44d454c8c5d19922afc61382dd25fd2a666968daf198a05542d480891c2a0e5489a83a7172a2a6443e935a953334b431887bb0a6a121c2e584810f2e2a646798ba6a26b18c424084870f2e1f342e59135241a4a6c2518b82a41b32c460d8ab525c6314a89ac4d7190a4a745cd4e159b5e133c2de913527720dfa6fec631090e172c24087cd19d62e9c26c929c99d716946428411170924766968aa3151a046448e92e922d22f2431884870b96191c2898b9d25b605545d48ad38c62113c3a984c10cc2119426b8ad30cf60f0c2468473260a3612569d307082a0bc4906491d9a5a18c448e916909021f34566ce15179124762de8daf198a05545668089123a2b4a566cacd1bf933162de9330923b0ea41bf93b9123a) (q (ReplayFast.packedGroup 6 0x323c3168c37094a194c2fb822517d333f486c4653991e30dc252862d06ca04649c08be90ca530de647848f186d11be45c846f060930de1b2862d2682121c2ce8bab08ca11cc08a9341186e4cf426a8155099e4c046c24cbf8b7216ac5584c8f86ca323c5cf4c97844a143c2bb863d23b1323e9da8499191718b486c479d8c5a1e72623d2a1239d30ee31691e0986f2f1c53d8c47175530be4ef871498274c6406b4aa7873e0e7461d46d1954e3d121cbc6d10ef10d961cb836502322eba5f3c62d1b310e5e1b2839717652e262d586690c5a36cc51a4a878f061dec339879706be2a1c2f5439786ca0e5c5394849a6160bfa1cbc365072e4ccc5db8ba3043a16ac32084db12d50e5e1b2839710922edc2e48ba30c5a28d42088b8890930d941cb84cf10912dae014935c90932dac53982dd17462edc2e48ae1044a2124340c50f0b561f343bd86810f1a22e41478d290b3d2c0e3b184c495f7342464284e4872f0d945398365072e2a962b38a92872f16ac334862d250e325c57d4365872e0d94319811916062efc5718631154a330461b8c12954b04645818365177e2b8c3208d2d0c662a9431884d9197d2a962d392a715492c0e1cb8119160618cc5f38c2f186f169c9538c8a985f2f9c3168ba91827199c24087cd09ae109419887bb0ec2109c60981550116491c15f837303962e742478d8497cf18b433385ab09021f346db8d5696072c0c1b281191a5a35cc316844f175a1d4c5d0812313052c0e1b2811916064df432086670c5a35cc24087cd0d122d0e2e48ae696070d945754a6982aa066a251c4a31bdd1ece3d982e892d717242bd8689260635a24b3c22114d10e5e08c896b072e26341b28ba512ce2e2c581863117ce2d0a581d3211775259e6478ce7168e119c26a863123c90e5e08c896b131a0d94696896716060e5c6178db714f130be1cb862d05ba36dc24087bb0f9a1d845c78ae7044a475c12c8c13884e4b14212439797262f243168396960704641b2896b131a34b45d6862d1af5259e4c6862d1a5a259c26c8b030c5a36dc3208481269e1abc3b887cd02aa0cc42788e210d120cac1968497185e171430d8625083639a460349679826309c4b38c3692d704646b9896a9b6f18b424087bb0f9a1d8429a84d70a1e172434791790d1136ce20582dd0c5a130432f828f011e114429b88b91b5f0e5421e4c2d8282417a4b5cc2d02320d94696896b02aa36bc6d9811909b20d946968641084e172c3e984870d1218c42e48b429b67046426c83651a5a330459985c90c8218c43674daf9986109c2e584870c622d1a616c96b02aa30b431683651a5a4d341b2862d1a5a35ee24087cd1aaf136432086890b922ea2694c08f072a102c21e4b038d6e2c0a616c96b02aa0d943168d2d0f761d842138bac96074c6c611496b823235cc08c896b06ca30b42678ae326c636bc08a82f1160525ae08c8d5712d630b426793631b5e04541788365160734b4908496b985a4d8c17d84cf16060d943168d7b12d64d8c6948d7b09c6034406985e1236534a69be84e3120e34a418391649a530b441838d2892d7133c61693631b5e045417883651a5a48444b54b038662491c06080d103de2cd24b5c96b09362c0a6d7c19b1b5e4d22581c62d26fa2c0c4b581d31cb536be06881b9248d30b62678c2c8b43143c2d04d9b8b9216826bdcd2d0d6e38426b9c5a925b1355e2d592d89a7719a495c4365a6660d9267ec66b0cd22aea657c2250f3f1e7c6b440b5816a17ba64bc2dd1a0a1204198879725ee4932648c0ed0341315e6db90ae92b70be41908c90895b0b2c926436586ca191425a8d0086cb256c2568633254e2adc99b848d0c62169c62b815506ca121c2ce85cb084e2a8e422897686cb2d9c31884870982172c2e98673272e074c1b28aa305ba33f263ed25b17ee0c024adc95b15cd311e2138af78b9605724adcc7d0c66046425692a70b4e19a455b848d15ee18bc0aa83071cc2159c623895a990b493422f8d08988f109c2e5815d14a52bde4ae8af703a6311a63ec4ad18af133c9b18c2d05f64dfc2678b35269207bc0958191018600641d585d50879311e5938b230c5a4732616d2692595303622b84e4969b1e4457ac8110b3d12b699984ac90a308946cc44ad90a212b408c8b98954f0bfc2b38d7290a312b45ce862d095a214408c898d0cd22a9c57a8b8507362c8c2278683117208945554af5823221442568c47154f19a4316898d154e2e141cd84110d712a9e334862d131a1eec3b091bf16e510be208842e895b2144256487b873a4a6a256c119131a21ec5538b6918ae33044e1866909592a9e4c6866b15ea2e2c5bd93c1154e275257acc0d180a4f04616487b931a21ec5b48af5166e123c4e2cc59138a2aec08f822515012bd63178669170e2ddc256895f1292089464b44ad8c5e12b243dc98d0cd6119443d839f091e349a43dc4650cd618bc243859d12e6129c43d8d27023e0e745824a8981da01ea3cac411073e12e483b875502aa151c3ca832e90a34ccc428495b966648dc52e485192b621449d98a88956f19146804a8990a2256c08c898d190921464ad81190c8a21447a2848d175218bc4c686691512121c5c3859d156e492c4e14ab7873e32bc23c8225023e2522544cb33162e26b61cf93a090a318bc4c6830705ce0cfc1fc88511846) (ReplayFast.packedGroup 6 0x240c34082af08ce240c316878d0f2a142a3c6c75f19311a06481862d196e1d7c650441d843a296a0aec213083a05721b1c1671b61057648183650c5a0d8c0ae811903ca240c1b28b6b0c5a13345e5868108ce1ef42698b3502aa277c3dd46818ca62af2245c64109161a220aec90306ca18b40ae836399de1d7c665415d82ba0d941b185c90c821e321b1c365023213346128abd05ba19042e48b39044a1a0434583310652096452785a082bb32dc2318ad51872240c1b2862d0232133416e8ccf02ba12042ce85cb0e6611cc08a836302aa13246d98225169d207e2e484cd1d36206c0dd84ed08be12cc8d742eb957e309c16e84cd09663a6c40d81bb03c613b406a845f05d6457c2e38cc90d2b191c531441d823213346b98695083a079440d881f173a298643d8b7e903f046434a841d03ca133440d881e942704640f284cd1669207e6b9881f142618dc5304a138c6633cc0aa8918903f19ac6b9881f08ca2bdc4d0924b1625207e6298579257e2cba20ec6951ae6107431681191426207c532887b18e12996316866b0ebd284e335875f196910766b9841d0d29207e23284cd1d36206c26981bb16c213b40aa818708ae131421e8a130ec9107640f84650cd6046457b841d0c6e191c53084cd14fa18b45568c6f1866206c16e81cb25f1107640f84650c6604642668cf302aa059c532891908ca2bdc20e8a9c94cb13342598e9b10360f0c27681870ace115c6d78d80883b119457b862d14ca3a6c269841c95ef0e742bc8d8094cb1194335862d181205742e584c91b6608945894a63896626b62c483c2903f19ac40f86370c8e26b4530c5c90f1b136c423868902aa1f343c6832e935b2ad45568cb0903f046431984cd19e6055440f89198b92211e32084db08ce340c344481f8cd618b455a8c1b02ba119c2e584c9043a36ca40dc4b30a111a565d48d2d14e2194c5d640a58c661914653834b068a19c405286288a4f0d340b3832a87270e7462140a582ce18cc9cd81190ce20e4c052841b0a36005c1db8ca2883712cc55b42138836084c14684670cd626342858b9f0f2a2e42285ccb3255e325220ecaf70989106e109898d051a4d0465082af935a31fa146c119099a19c42e190248427046415782130c8a3294233828d03ca0d141868370851b191453d862d0c8a4d041b287bb0ec2329408c939b044a0a340aa8167098a1324269840b08360e5420e8899186d10761a5832905960f3220dc62d08a214dc69388b919650a36322934106ca192408c832b06621a54618421382322dac9cd8213055e106c335841d06ca0a34559924b12a50a3633583650c5a1eec3b0845103fa14dc233811916d64e6c112828d02aa131426484d308160f141e4834b0b8a142c33c84cd1b7e061c220450b82ce13343388c970c52142c2938395186e24645c488c6851b046419592cb065e48fc679834d003e096467d8679051a137c04783c908b2407a20ec11916d64e6c338863319e6325c6b986290a16107440f8671023218cc6b9939b16d633cc64b862902ce329c1a584670726029428d801702aa19ac31684cd0f761d8426284c909a6102c74d83b7186d1076335862d044a114429b8aa50a45106e1578bab02322ea4538862d250e159c7a284b30af22dda157c11916d64e6c530866b10360abc109c1e5197a0d14992837302ce0ca41e584df08360afc20e8273005a080c109846d0baa02846538679203d206e32286491696299c5568b48855f29843358119273618b426682af06ca2cb45a58a6710be119c580815d0b3a172c240929b08e61ccc1ca811505ba0d8c0aa81670f22131420584d3186e0d2c1e2436386560d8c0cd42af82322dac9cd86710c6633cc6b9815502ce325c65386290696142c1578a6514b6206c2328393014a298c2b485c71b02211c5a642af823218cc9cd8b6b19e6325c653834b066219c43148d730cd60abc57e4847872a102c61b42af803e00840308067108e146c59b82af25352bf60b38671023235cc319939b0c5a0e4c0528d0515fe2ab457e40a58232059c28c9361014a32fc26f87c5226607ec02a8c36997f0f246df85d70f8930c661881cb1b7d30c6316838918610e4e1c38393186d30c661a8aad18612cde2598e3694c304645b5939b099a2ce459b8a6127022c8c319864508c633cc64b8cbf14ba18b457c82dd1a4e4be41ce81cb0a1212cc5844cbf868a329e52f83ca994b1914324934119962af46638aad8ad2171c5564ca3986e4e2c2ea4c9782ce19c430c846d00420e1c1c88c37191f0d2c9978328986f133421e8187014236fc26f80d68ebf136c3af48119022473a181c225060622e25d9c6690c5a214259fc66926452b1e96a85228ebf119c24391c70b960cc498a84c488df089422792430d0611ba245c75f09151e3612c878d0b411efe16d825683ef0e7c90a81f68ca717242bd8aac86cb16e42d58ad08233194c08c8ac715820d946518cd30b5e19a431587be958f0d94329811917322cfc56386690c562eca59fc3650232194c5cc84a5167d2ece6b987be967f2eec33485af24022b8a1b2c65302320d945de45f7844a17da556c5b90c5a12043dd91f10f2e14d42f5827d0b41194e3298365155a2cfc5d986690b5618b43df4b3f8c5a0d9466d8ac5167e15ec9434aad994a329c5568b25197e325a329c1191ae6))) (q (ReplayFast.packedGroup 6 0xf2c1e2837119470dbc64dc2c51a29325e1a4834701ad322e1a383cb058a4d7a63fc5a90b66325263ad00b1dfa05048324c7185520a9c170827898df027c8234619809601e2089c6190c36044a06fc0c5018e0d5c9ce400181be000262cc37d082a14541d94c43829604fc74b4c3ba566001a61cc1e50eed30de19a896c98670f4400345178a2e089c20a4211842209e2618c0c12021309e0da9264983706840ce81031a95305e017816926d9302626c86c2895f12bc63a428784ba0a1a5f4ce331d5e38d47434b4985e62d225f3c68721e52ece12c871097130224045832e96d744e46c990e095fb023457e4b4b969644f47be828321d92d2e5a5827d050a3dc25a5cf5f04fe438a5a4c33506352cde33e938503392c4e02b837e961306fc932478780521e1a57fc8a3033a06840448aad02064d1c02a800715fb0e140174af787a214541c28352957f2af47eb8e8b028a3eca55ecabb1d3a052c81d4abb827e050475a4ab1859209e24cdc99b14cd2ab6016802924ca4a7c0698a9d8baa001a53ec6311b712996166823a82cb05940cd81b702251e563ca8b6e94c716ec1474a618436400a413c8271d7e37ec86a4a4f85e63472509c21b0851277e60c833517c9043608686289393030405f835493372bc412e8b4a9233030406185e4904f2464413495b859e08ea45bc4d9116d0c7619a925325fa0c7248cc24f04863b4a483cf011197452c124911c917302a46be47b98c621ee218cc335063122de26d8c9a90f7136426d89c090a3123c4cd484989aa2722413d1111bf63ba2412c2fd070d1e6e02a812a8f2b0cd45af475f899a4092082c105020e18a238cc30706811a0e08f91fa8d0316143238560883f107c888824d1dd116861798b588ac7196c8b3450b800a22da237c5630f2d11362d987b6883f092c12a8ed282bb0b7c3cd40a582ba029408c84cd091a49221b1c45b080d0a36249828c844b089480f4303888208963be841f24150296052815d1ae6089424984a1128d089624982250a1e0a3625089ba844b18f4250895d044a414a052cd7302ba02941818903091a0464266850109a60d8c276882501920354233890702aa0a32181c44d02ba35cc0528303156218b42d0849115350c0e2858119099a0c0c74d861b09a61a040aa8a6f0cd218b46858a70889b02946b9815d0c5a1a0c237844d0b4304642668d7306063a6c30d84d30d0205546968d0b175111be341848d0b4211bc178861b0786159c657849115b111be34185a10cd218b4237871909221d7c589471989222c222d0c119099a0c0c40d8e9b0c36191c0ee84d30d0205540c384ed01aa115c1ab843d06520e5412c8719044a22e43bc87830a6a197c2d0828705ba17242e38c328e3319a43168d0b15bd1a0e3418b75093e25d2341cb9d02321334181881b1d36186c32381dd0d02061c27680d508ae0d5c21e8329072a096456e822511721de43c185350cbe16848dd8c16814b0574052887b014a04640ae841b0a17246453740a59ae605740528bc70cd20464246862d099a140428484d306c6137c0f1882508ce30ec26281550a160bc44288ae88a170cac9658719065d029608c815d083602945ce844d892a12444cf40a582ba123408c8f450ace106c2668d73109248a405282f105f6256c6578adf0a1211942878f450ace1334226850b0696493419688270b8a05540c384d3169a13142058765087a1a0c3ca484982ba123408c8f450ace106c6b988cb014a0bc46578adc814b19143198849014a33ca4e2c5c912a9250e0b384ec92331254248894290f72acc24a895290932dac9cd81190c32325c6794825994212544e3481f9f560bfa3e2c40723e647f23cac3951b851e3600288248e33007c67d46d1818202fc1ab468182322d846d885f783ba36fa285c4cd0727140428484df0f890d96287859e851b30ec262415d9ae605743168be9051a18b42fb8ae6851b19a46454213873e0e4a0aec15d04260bc45748b9f26820a3417f8301044a047c4a9428d86ca18b438c421384260a32226c01302564d52157c06f1d91084e08c84cd0ce240942d382fb055e084c0f28a13103605545ce8ae7138a11945bf839d09721d3c3b084c505d7134c3de4213855e0bac08c84cd0ce240942d3861b06062e74696821285d704642668671204a169c17d82f90c4a186c22681e5068a0dc41b9843505d511361818b9d089a29846118abb18b2089416e839d0af22a1c294444da702084e2318212855f04642668671204a169c17d82f90c4a186c17882af03ca284c40d815506460dc41b9843505d6113428582210a1e2122285cadf08ca2bdc48c8b12889b2b745d98a6e85d7133440d924d190a0b142ef82e901421ddc284812b0cb6006496042af8232133433890250b4e186c17882af089a0bac181850b0da2089433482f117cd0c0e2598d0085d72b7c175830314e10bae40f82ea889b04642668671204a169c178841b089a1a04368d29b073a29aa340cbb30a1721ec56c444d94e22b7c181cb7712ee0e7408f8302855f04642668671204a169c30d82f1055e29bc5ca8add089a159c1e184b30af22dd2226c2250a1e19a43168ba11ad21de4320846708990abe537850f0a160abc56e450b89662b745b38b75044a0b742bc8a871ad10abe11286d08427349c1ce8b7e82bb084c0ae898d051a) (q (ReplayFast.packedGroup 6 0x20dc3f0889923921eac3a88ded10ed04ce099887d0fc207e4992883710ce060c43b41f98fc2220c70d81f9017a032c0f787e100ce018400e8011090607e405e80cb03de109409987e10572018c03090391d220934187865b2079120e2428eb1028204ac7e8442580ce01940319035090a42aa15cc425057220da212c87d084a4c9443344259106126c06580bd00c6018400e801103de04ac55f42b99106126c44f887d019602f4033806300c20ae421281ef157a120c46381d32076121486344838c7a35d2212c06300c20f1444c83690c7a2af46ba42b985e600147a288710b4a1624444888b046f08840eb41f98fc204cc43e8883019602f4031849b03f238f4721907f028a433c0f78369078907e63ee84b6826704cc0fc864b096d07e644181f916ca217a0fcc8970f4504ce71880cf019613ac441806700ca018c40186670ffe18ac31c84bb114e1ea48e584d9084a390c8d1913120fe3ed415c8483120a03dc0d88141026607e411b44bb89761ffe44188030ffe136424787dd11d91ffe4018e31019e032c275888300ce018c26c87dd1c8641fc7da81410ffd200e43188831006126c44b88f31241225e44188970fb91ae62d986b8913f019c031916f090a41923dad24f0f6a19cc70047238e460c6a43ec87d113e220c25d86372466493a43ec88309aa21f218dc2f3063523ce7e787ab0ea237b44794a8d88c61222482c5491b41227e482889883ab03840ea932b00b11e8e441889f019e032c27587a311da007400887ff025612dc08f902c920b220c48287dc941b0f648c949058c8a225a44fc4d91241225e26c889e9127129494a481b828204fc75b47b79da6152477b468d8c921782340c51300ce0194340454d8a1a16c43e687cf0fa21dec34686b30a991e8e25d88ed091e24123adc4cb1d351d3e265881a86cb16ac1b246eb8b8237aa2b5c5ab1b85145e2df8516898b18c48d344b98ce22ab2226c62d1cb510fe1228e38887b191c3d14303887e19ec21e428da0de4da20bfc2e305c2035a093cba9024e2f1c31e897f173a1944573412792fe0a3433786330c8a12e4262848d09662dfc5ce8463024e2db40bf85051b7e4c9468484cb089a28345ae833106922ea45c7874f023a056c9568399262e0c6c1788fc5213601543a1417f824e2db45ce897f09a62ea40bf8b5d15ce060e42282f3167905fe231834515ce211408f856a824f25fc0938a0d039a05fa093c4b9098a2e7414681270a0a2ea42598b7f091a225c270889309be035c3378183171e0e6481285a72535060e99b8ba909a618bc05083030b4e2a3491f417f897213145ce828d024e14145d4933708c618bc259848d0c6625fc08e86eb08e62d743ac87530c1e060c047817f0606169c227417f973a2dfc5c78399012a430453c83b10b7e375a093c4b9098a2e7423184b316fe12344bf828d099a132c27c844d175228345c793910eb204740e683990c1e05fc86584bf1fa642fc02a922d024d13164bf828d112e224c2848507099a134c27084df17522e7450680d708ce125408e84730e9e1d84262815502b62d743218b6d039a4322321c34506e60b8c65e44b98c8a25fc14680d10f3a2ea45818697058a12e428484cd191e2d741b987b716d912e658185d917821e745d4846709a612342598b7f173a12e43ad864296072ea423380d5018225fc1468897112649341988c9706962db45ae87b70a1212342598b7f173a12e439993708f6f13345ce8a0d092a0734375479d8c8a0f241688d088ec748b43cd4735808e01da37dc6490bb20f2a36fc12126d11ad602a83b28ad71d3c3ac87610cc213149b4830102aa42d45ae44b9851a1d443b1844d0a0a134c5d484b909860e541cc839d08162e3c37d8bba889b132c2388399171d0c2e2708504851b1b7c5e3856b051a0f141858b6d066211340e5866f173a18bc99b86b520491b7e2b5828d078a0c2c198897f16da072c1b087350f5a4722185c56b051a1b7c1e2428d8ad6225c44984df06160a345b681e719490a363db8bc70c7a0a3418587b7178e18f499b84fd089a072c33787b50ce64e0c53c897f094238ac33e85a70b7e1e745dd430b8f6e2c0c185428d851a493a581c7b7178e2ea423384df09c2134c2b588971126079c0f2836901ae25fc5068c8f23922d743d5815b16051ede5d484fd09be13842b581cb112e224c19f87b716da079c0f2836901ae25fc5068ae70236323c5ae8ca7a4be49149b44c8f87960b2c647832d021e05b23dbc35b09fa15ac68046b58b4e0e222b5c645178e1ad45b68649178218dc306844d039619bc2b7864f0f6a19cc9c18a790cfa169c2df85c117762e3c2b5839f17391ad63228bc712fe12840f28a0d0c922f0431b860d089a15bc35a85a7266e1eda35ac97f1bae2d7457382f3023635da226c4cd09f62e74506897f023a11341e28d090c6e19245e384931aba2f042b786b4889b113436fc369194d11365ce862f09962e3c99b81cb16da113419886de889b13ec99b8b9d09962e3c1e28d090c6e19245e38493178215bc2264ca783ca28344bf81cb068a2d746538645178e12846574ca783ca28341a28b5d0cda224c44b81e7192e137c4bf81cb0792175c6538501091a32be5d48b9d0dd7119408e84730dd6497a653cbc1099613fc5ce8b8f067e16cc5e384ab0c7a15bc3db4ca5992e) (ReplayFast.packedGroup 6 0x214c404885d0aaf07446a285971fa5037e2a086470c662274064808d010e009c01185670ce21fd433580df121a155c6c083ed08da0c0c31488d905e207de41d80c5017607bc04380890026008c09581990fbe484206fc7f50cd619c42a086470c66227406480c50176023404380270046004c044856701be155c6c0848d07da11b40f7812b060618a40cc84d105e221d44119367066219f42d385bf018a02ec0f780870112004c011812b03321f7c04588bf109e0b5415082152422217442581f710ad22fe9088840909f48448f4862f1095037e06280c9113a139401380132472037a3fac89d018a02ec0438023002602240f7812b03321f7c045808926ce0cbc19882f1109e22fc47a8c7d0fe928d6141827f1fb9243632380c9018e009c045802501120cbc31292b11e49205e4868816913b15040648027113a486434a80b893ef18b451a49218b82479a48bd2b10ab9245630d86250ab523ce2d4891a90c716d468245e18ace0f7c7e645418a82178444e48339ade3ef240ccf4d210a05ec7e445e18bc2206418345e18036031406480bb018e248440c8567018e02ec2f048198fc6006c06280c90176031c2b389210026022c012808926ce0d144fb861b06820d9c2f2822b0df3093412a825321a5179604380130116009415088190461178617688628abf05ec7a7454191e6159c2af8541122a022c04485670bc21f8c9b38345065e0d9c2f2861b0682245a2f0cd430a83245447985e118ae20642a083450df12066043808b0b7e0a9237cc013004a159c1158d87152620ca2a0cd890bc223cc06480c7018a021c04580890ace0d5c4fb86f90bca186c6bd89170a820d041b48d53049620647398ea502f23ab26c4c5e111e6031c01285672562031c062808b011237cc552864913ed361e043808b111f36644478e6f04fa39ca447c27f05063af22f0c89d11e6031c01285670bc2191444785132551223e92680c9018e177a2f0c8f3122a178444785e5818e03242f280250476361c6c945e18192031c2f090d69b0f15142a0468da6ce1f8a2afc0bb0036031406480c71242144c2af868d0ac123ce48a88f298af031c06287e3069d2a9630d8f0e902f021c0448199011a3f8c809851f102e3ca2486c08d010e0c0c045890c922b02ec00991fc921b3f947fb8f2b18ae4052479c8f3121a361a2a0c0c70192178c06380250476023476b808b154a3b7c2a08914921b36242a2857b12193626063802504763b62552cecf0b363b7a479c8f31222159c32380c9018e362471148f391e624440458089154a0cb43f148f38ace3684730891b011a022c7718ef911e6166c78148f39b42023477c80891d4e159c730869711e623f26d0c307068a1f8a488c57b122136667388ebb050a3b826c3c0c7004a4ac476a80131b0d364e78985431da9361e12382311d85360606480c71e8a17826bdc08b1dca02347848f130b36246c86b8914931316f44c44d77805a00ac17e45f98b7a0dfa2b2c5130ac915f62be85f88f330a9c07580ac85ef15e43cc411785ee045c1804d579aae2cb26bac9571ad325d409089249aaf0e7c58f4d559cce181c2924d3b8442485a5a2cb45043a299a560c22104362b02696c60705fd304e0bf8c129a5316ac69d487b9476047c4fd484990f621244e847a18a22171c2b787a09a3f06d43834d15837606d49024ca3868a3214684924d19464d42685c5c70bd1340e33691e88acb08242b2439187221752680c34506dd158e2b1918e99fb3b1c1ee9104876b005c1da4cf3859a000a2fcc2210bf13386335844e99b716fc20a4cd381da07aa21ed24d087a48e264dc45f1935333e6678e1d1d95333e6678249048a43ba667d0dd049e446217ac2f50601331e33d819c998313340b64a838cf60a9252aca8304422952658ca9d070a001a1cbc4650a1e0e7c42c8411072d2cf6233888092bb18bc318895c960732c45818b3c997f16f41be4cb182fa2cf2657c17d02ee3cea62bc283085a29b2621c5db0bbe117c1e246b7859609e22f9c6690b52310c2a3859f261a17cc35b4c438fa211442f8868a9783325c1e24b5d96ba3c8a5b6c01900ed2d967968fc702f23f5a5aecfbf02f23f2a59ecf5302ee3cfa581c17b211520b62c0882c958f086c10e8b44955b2ab4571821b14e92ab6110821d14a520b62bd857319c1205e40b882d05063512490cd8701ad24164828151028a417a482c9211d2d120e4828151090524860a38eee920b3b240a38e9291e712fc77f41d5834e05140ea48ed841e10620e2c1c51bc9232e0e293268f471e8c6218e84918f020c0408f3c904b00b401588248d7b012c03b83fb0a110b1e28985850829082610482c72561040608086bc914f003402480c123f922460778890913f011c095438b88aa0e2c05c4897858a17448f6488b859e08fa2fcc88b0bf22b1a445d2d70c9d08ce02b8232911348f423c460b8c161d62441c3310f2e369a3ccc39b0bd21e6442c4223844610a243ec05715f9219e25983c28893123c8de84491c7d218e034841f1195217e2a4854322e5200e1358118832b065433e47ff8b820b9a225c37b0086112a3eed23b04791eae05c802d04791ea607685088f47052c0a28fac8e471c8c39946398b62315a25dc7510e81120e0a29048884b4da415ccd5517a507e61988d1e826704cc26987dd1106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cba4fec5b11add26f628b8e1492d3056c617936892bf27f44d9812112bd24e607481e890f724e443d811d02362cb249cc9bd127204844b44e0d9fb2206c81e479f85e608843cf4c798b5231e2257c4ab095d381e2d889a89bf7186c30986210c4e083a6cdd367248d310632092788b5f16a46cd42878b5e0a1a57fc67115fd029628e80a4835b03446204001835a0002308c6111bf5238e26588e29bc3132c6f041b5830a06d2463c07f118d06f60de928e991f0d2c64748878cd6221a3cfc5ab0f3d324e2d58c9292d716ac4b546538cce194a300c62f0c0133363238f2498bb16dc6664c41868e310255dc14315751a7e247869e98ab317426c8c549c0b08b411882031505380e0df8cfa9bfb37f442bc85707ba0f547824dfda33a46341f18f0a9bf7185c312861d18e937be26585bd075210ea6f5c2cd047d35362868d4d0ad2284442c4de58232370e2e092a69b730b7c97c4db7a4623f3a09dc64721ae37cc09d8edc9b67102437684069b6316246d14dafa19a196c85c406b837601aa2f4c5b30bd115362e6854d1c4102d62d980b49b4f115c8a885d49b43133428447b189964872327c7b10c9d29a608a8a68946f18bc51b4d998b82375a6c9c5b5089d362631a8e54840f081c29686c099df048423c4ced80ae08ca674c5c90b9a33a24dacced0b8e33ba147c09523a60a3a428c62d0c5e312a28cc51904f1212e428869f1892127c4da403f807e212c7984d8781e207ba6c0cd77071d20be93b882e9af7088493b881c90231044408859e9af318bc4564d71a476256a315c62b26f5348e1a28d23264935be11085238c62114426085370cc234b42914d65823e2aba6a6c48f08e13526333924a943f046c08f8a1e903f0bcc40f4d458aa6222a6a1c64909be175c1e44d25875232fa691c37106de326c1e54a9988ae2a6213fc05522a20eda01fc08f109641041429056807b023c13f8b6a806700cc01e803f1d81345e1c79218825b005c0964965805200b49dd8989076d1fa63f48d17023a04844b24d179372046c5944d1381d202c2682c64907891b6636c83c4999f10842014cbb80a6013c0cf4c7d84ba246a0dac103036a05b263ac38f0675238e306861511c514961108525060930de61b8c751d5a09148544c75849e090c7554c37a1423aa4124909e9833012403c4beb8c6247a20b5c16b226e443c1228f1e82d705ac76f825321bd2d967018e071c1d2cfe1a28c8490b30e7c42c428d839a046c14645259ae21492581c5b10af92bd62e082a895330e142ea4a5b8b662a6251bc11d115927f64fe8a3302362c8a4fec11d023e27d24fcc08d08ae344a47ac8f51efe3d8413e8f7493c7418c7029008939f136465d496f92de273c24789bc93b7070460649af98ea26bc7d7814f1d3126be0a481431d0d25be24c8493136912964d189a7094a26ba48dc5a9271124462df8352921b05a41978295033111c6231839f08e106260ed8189264e044a484c5c1023122e62e088b8920f0b4468b48fd82522fa247ac8f5227e0a0c87748f5850a09fc87248f3a4460c0a478c32524c9238e2e0867c91b314742c748bfa47608ea45ec04b23f922a615f88a8915f0b142ef420f841e09e2454c29105d10436085810c914b018407780d691430ff430c489d89fa12d21c8c45707211c96392831a90eb027c0d0485da74e2fdc9874857a31e0f6478b48238cd2208a429cb031af11f9e3f389828f2b1e545e5484f8292053c0a88fa49097212c141827d1e65212e797827f2085210660c8a2502422c0241ec7db137d20ee41d883d13c6047c4ed483d8236047452d483b928e248c090893c904719ac3368bea902f133c21d48139d3e3bd2407d023085a3caa0f9c45d03e6156401680b88773015c1dc409b81b6026a02ec05d0d75202622e80b88ff313545d647f58fea43ec88e82451e011fd63fa824d048e3afa3fad0d504a63b4a3f4c935146e047c4fc441f883e241a3f3cc3712dd0ab61568e171d6d1f6e70c928313f905ae123824d1d99031670680c51d1e09247fa410f821e05aa062c0c504963a0a37ccccf0fce1be43ed8ccf0fce1be475e47e7999e094412982471da11f6e1258eb880fb03bc03e45e581de01ea119c3b7005a08ca2cbc3351a05155e2d68b3e8a83048490843159a462d920fbc4cd2439006e2c0801b113a07dc2ab801b0a8203240139219062a24422abc91b11ba242447e808d082213548d44317882216b457a84c2862b023404383a9060507de00d891b11e222742698669121218bc479848f0d85008e013802308d9006e2a080c9004e006c05c40df87ca4052062c24d04aa3fb200dc5410192006c04380270046004c04580250112159c0628da30d4e1f8c197936d07da04ac312836906ce06642f287df04560ddc40b40c581be227406280bb03de021c0448013004604ac0cc87df011a1f6c0fb83150fea0bcc2cb88a90aae22ba0fbc7db018a02ec0f78013004604ac043808903321f7c3f481f70fce0bcc429880903a2351418b8fba8fcf20f4452924b0fcd1fa60438089033219b46a48d251a9a05e440747db90821fa445e818311410c5604380890026008c09581990fbe1fd4180871d0e2e16543998597062a1fe4454818311c5165e3ed88130306203a18ac08d03a235146b28fd306c2165c18a88ae8feb021c0448199011a) (ReplayFast.packedGroup 6 0x1a6c6f28851021a317c61e85b3090e12042e987970fd5032e1cb869b0c6613343f0883710a219bc3af85a716e60434243859d073e032c4b84871873e265a3f0c66f0ebe169c3f0486d89aa36da1c9c005072520de6cc80a48f47121c2ce8a1d15e604845e9469b8d361e8c5ba480b800a034c6ef47fd954e34a463047eb85be29623f0c10d133a492c58647d78b8248721afc35f04b20b546d646b78b8240922f4c39f0b62289c3b8879709e2318c2f442c984f21adc16483ca8043134c01047a395b2060c4b8478d98962c1c360c5b1021a29fa327c64f1e411a6e0868bd70b6229fc5764681821a27f22becc4b18a216c42be8b06872f0e5c5c044938b8202a4153439790a20e5c086849321b10e5e6338df5021a16a4634839726e5193e721878288e317144fb4397892631a2156c57b073e10441cb8c6306c9084e53f8b048267163c7304125897e4272086c66915ce19a462786030fe2267a033cc51042631a2032c859142211c2031cc27034101862de81f0804319ac8f1401f864a4ab200ec0f11b2100460868136800b1f8434d80110042007409580050266007c0318061157e193c0f287d70559001600281251a8e21c200fc133003e0044092822b04621a0400286c1114601940308e5b1c621f5c03388d10ffa351c2c5864f0189019e09288a3003e0044118822b1cb61f5c71886c100ce01949148d470b1640747f88545205d1b063f0869b892a21da327c02100c601844d7836d157d18ee2318d788a170c3497d44478b5a3582221c4f10bd20f6e26985c507910b968868f1b048a44c2092c12502650ab60328061055a0b9474182431d090b96122824f1fd90496092880b004207941868df6824b0c3444c87e102ea018c030801d0022049441b89af091a48ac43b42ad80ca01847ed8e8104923f720a8cfed20623a12065c4951c7d00866fc82ad1b4a008406540cd985a3ff2065c0cb00c20334764864f1c263bba066c0cd0492384c3d140cd9c96032e3f080cd02a200846ac80cb0f46092412787ea819703340a880211ab20194031806101963a5c16cc4471d29032e06681510042356472b80cd02a23564033806105b2090c06542d9819a05440108d5910da018416f8ebc817b053c0a48fac8043007c010801104620ab405e8df882a3008415687e11bf2018c030801f02a20b647078e6e82a3384c3f0806500c6018461b890502a2051c1ed848285b31b0405ec58b061d00860998e1310da019c0318061004202f416f8e97019711fc77540bd80c20084724886c804300843f08df91146007400f80bd0196050428587a31ffa110c3608e5b061d032e03280631f7102f6010886d05be1f840a48151029e37e4031801f0f463eb481b86c11ce60c3a010c7e110da033405e806300c20b943c682d9120a00847569037029242ca010c63b10da1e3416c80bd019a0b940658061003e07a4010869b03221e8c139888e8f471f8403287a3029243b412291168f47019403190430dc30914827463b90da1e3416c80bd019a0b943f0800500c60184008801f045e233c10e8ebd208605248764021819602f401081e8819f223c5a58149007d00863708df90f1a02f406682e50fc2228c067806300c20084008801f061e1a043af85bd015e103413985df11a61d1c44742ad803e0044156806500c202f406682e51ccd0ab60328061019a02f417687e11bf221b403182df0c760c3c73982ad1c621e8a739c8a3019602f40f78df19cb607a231dc06500c2033405e82ed1be21be22b7c56f0c7539c624290549cdf018c030884f1d22050c73f464f80ca018412782431db518ee31d864e9a5b1dec38b8d2d1039193e2d485c70c9d35be3358d6e9cd302a457a4e6784561be272dc5bf0ebd3956323833e9a8f12cc0994d238a1a15a42904b198c5a351a506c34526ce348a48acf19141a46822b0c6250c361884313856116322452729d0e70cb643b25a8c8cb265a34225a0c3a90bf1180630083010c06182485b48338b1615ae1e1861706ed0d962b58b5106c9206640c883282ef05dc0bd81791fa905de79581771ead292651f84db1491206640c817d02ee3ce2598d37d16822cc2721c65f050d37d62bd8df49a07066408c92648daf09f47ad41b1834e06c485e45f380fe02147a144dd8b9217ca1d0c6d709ba0e824b7c5b31a05239e473896e9c7b119c60a4d8b9b1641d271cc3cb09d929662d985ef14b217b20abc1570a1138de28885c7062d1e8631d87a09c6b199c3368bfc991318c40908fe090ab022c42a4c778b1e16341f991f6821f06fc191810e987f30fc63b839d19112d0626d8b4099ab136c66a4d6b9ad61932719c3450651259e10e89669c571fa451a44a1894212542498980894325d42508b9e946b3cac51a8ff68bcf46bc2f3915899370f2c64d83c49c470d448b14e1d96120662674c2e7229126d667489b49c37020c03f8f6a9b83370412b4e198382115c8e092668abb186c312855c87d3124491784bb07d1385e2d88a7e903f08842bd881e964b16cc3dd436182aa0d8253fc57b1add25864b0849b14fe2c924b0c959092e258231cc5790c7138562c38edc8e471dc439981d30e46496a708c51312211c8e0fc84f286c31c8c1b046d983721b62707c84f029a30be0a38e7a947b021c150483d84760af416082a08fb71f6c41e8a3d0236)) (q (ReplayFast.packedGroup 6 0x463c78b83e5235935b622e83c89037206c750443584aa09348ae84352261157e40c82450abd358627188492355351e76c83e3224134f68688f1d028a4202694c435258e0dca3fdc7fb1c9e3b2412490ec9a4f156468840cd9a4e09240664d279fe2050482a4d238a6637f2683c3b1197933ee18184d0846714cc1194cd59db20f748924c65a28e45141ec8ee898ab111439847758eea092489183d9224d07ae06080d103d527f614893348b373b14766859b1d750b461689310922b27f462a84d518c917862f08914997b45b47368efa995f46048bb859b2285179e2f391ac994b1c84688923888f301bc23c474d8b0a368a35fc6bf0bdd18e68ba911f0a8a462a290c4d90a9912ee8bf8efb07ca459a251c62f08a214dc1ce85210c0a349a1edc63907b6128a01ac37506e200d4161874c87d30e641f44479873204741f584bb08f121f61cc83bf07d10e167348dad118a22e4101808b00ae0e1443e88a3233d328e16783ca9937181423b4c978116021c1534c9380321752648c6e70eba0aa25fdcbfb0605323e2318e3c98f316a4240497f875a24422bec57d0c9612822bec57d12fe2b9c94b8b9c98d701bc3df457d8b0216a42be4c698a66231200ece69003a124a50fc2a7234a0aa24c7c07b0dce37346484927924e287c4c749ef847a005c03c457d8cd24dca109c2130afa27ba629c0cb18a5059609c9327021605922b0c3450ac120de26788368a9b18fc2a645b7804a16da3d0c5a90f411ff61d387fc803f06fc00f4c678b62348a57fc67715fd318e0658c6a874f14541d345f3810217ca630c04525e1317e0c9812881cb19d415480e5054d011600a81710cee19c4022804700c531463348d3c8313064c0c448f1837e23c2486c0d1191d04ee2c2813a902316b4408454d8af61532483c2fb121900f616a803c8b6f005c48342f78b6e0bda476d29911d9112e042844a84df19b46b640a7a6ce09ba02ac0a700aa11124d1c39d0736268a627c14121011e8e05081fa869b0d341a587a28db31b641e24c4b868a2562621c1e5099a30e4081819c85df0a6417741b7a64e4cb40db8370986f0d146824499893230da313c5c919c51576313861b000615725aec4d915e5157e5ae8caf0abe421a61ec11f130530de4bc84ab172d273e26d89ce910311944404c2d87164bca5fdc01901552c2e58582a2867b19241a28cbd264a0f2c0e0833c8bc317845fd8f0a984f13546614c178c6a16f43d84c13904a0eca607c8550a0d301e404872b07910e9e1d385f885830af41604c058f0e49c4115846d241d300e0bf81e706e530062d98c7897ff013c02981a08707144c6f9838325812fde266867c931716fc4c542c184760b041514bdb85ce03ca5ebc3df1d112f061c587c4914f030405643f187e2229c6f94b0d87160c0a585d22105492c1660c861906f92bf60908d7895e7335465c4aed817e4a22511ca230f99297e1ca8e3e94b3418c0a28efa946f13b46df428f8b760a3a513c42917ee4dda2ecc5d90bae035a3e4c6670f912876265850893fb136c62a49978152133c0ce498983ca3682436c49910d925861a293670a0213843228c8f01ae079c284495998860f2a469c1cd1b7122b633d82a8851b0b7c14648558186034c0f4429780a22fe20c3c345053a0a5c4028187065921460f081db06d2321437d80d68907120c42890a5029240ca428c4831d511da63b4837090170dac4cb478d8a1a35ea34fc0f3119d1a6e78a8f048c873e048bb842d22cd158662b88ce80c7018c0cf4527861a0dd2226d265033907b60f682a2872f35dc68b439381a2202a065c78d0d36032c1a283971a12134c42883930a4e2dec2b08961089915862d8857d021a15842468f450ace27f22b0c10d0ac21824456457d842649422b0c10d242111360868b0b13de25640e7844c8a4f0e4c34d80cb072e149c34f84b51e8a159c5bd846310a90e4e34d80cb068a0e5c684924d167e1914319936709c20e4c64780d703ce0dcc0bf833d0c850e4e34d80cb068a0e5c68484e126ce26249268b3f0c8a18cc337875f03ca322c9af88d301ae0e4c075865b1872331c8a88103222a11b452f85610bbd0e5e1cb857c942302ac1814a0d868a4c9460783ca9213118c51b4527868a379448486130c1a0ca42939325079600140f080a124c209fc0fd433d867a05b417d8a5e872713341c949f98ada2f6a42acb7319262dfa002c00510a926f60028ca4933f00145064997800a326a4c5c005137926260028ca292cb00147014929800a27e2483c00512c921f6002887c920b001448348d3800a304a3e3c0050f8d23460028bc084df0014137417f800a05fa467c005192d228e0028c169133001457e4877800a4d6a3fec00513110eb600283ac8fd700146de47e1800a33ea3d1c0051a0d1e2600287888e53001439440d7800a035a017c005005d032e3c68851021a032c60285b10fc2300c3d180cb0fc230141cb86330d3604346f28bff073e36ac57947e1819630141cb869b0fd6262c60285b110a2043452587e08fd718cc266883717fe301c1568c008fc3365c50e45e983a23802065c0cb10a22dec08685b1090e16742f48d9714fe25622f4c10d1252492c4f74213824204744ac40cb872e18cc34d80cb1bca1f842d88851021a084c086857b0bd229fc2478b0a8bd317a43fe47e18c66) (q (ReplayFast.packedGroup 6 0x1f3498b868f097e2d221d0c4630922296a02dc21b04dd0106231863f09b2123c6208a2309161f343e787d30ea21a142e98bd3091213cc020805b07820e8248ec48f09b2118c620848b0f9a1f4c3a885d3123a3572761c5830bdd39362de8e4c9d2b09141218ef70eba451a21dc2d724e610ea6e4c5a91b92167a749c21504dd0e5e1cb92189d2318d476c4e4f8c623f82661c30301b2066c0554c2f8aa234425aec32319f12afe614920e92832d7466148e582724c9c00a80bf23f922ee16d82df12811b8637088bb11ca090c727847f1d292396761847f1d2522ee45d824f0492239255dc1b90376342221fc14f087e05247d4484f957e213c6178abb029a3a42617c84f185e39fa762cec520b93b4e9cf910c9d8b051c8584e97871e301a370ced308fe410c3708e969d433b1468b4c639ff23b9c0a09058988b01ec03c80c10e19174606a85d0981f1c846078338942b032c6318a151889361e6c380d11ab1313e0628c4f1d42050c0a78e9704963a52750c0cd1db6092c7774c4f989e050c0a78ea09dbf08247b382a0876f00541db4de99bd2103273dc1a31cf601ea3d4c7a900f53b662de91d09daf0b0c9264ed39c9e43aa768cdeb1116493234dc69b16e52db619c833b01862db24d0c9a1077e2762767c7211a220f22765c7db0b9a1fa2527c631149d3b1622d85049c0704249d48cc69a57380c91c417782ee42340bb8d2b1f89256e532895b24991c1e38383708ffb145c01782290ff93b062d48afc947328e492b886a9d7b176c2f34def8c6637ba75dc4d5062d332666488c49bdf19bc4904c2d89222bf24c2c9851bde16f41d48c2d03e13ae633584d50d853ade2888c509d6b13640974eb18c5e18c458346118c2249cc1bf412f89e204bc7104b3589722cd2673c4cf0b7a2cda45fc23b185222fa44cc5cd19cd110644c844094af2acc09089e88e0f1c1c1b7450f8442087452b441d8442107217bc50f0b920bda675c22119d539ce5e992571ce53a06110821d14b924f610e8221127920667408fc9103207547d34dd58022490409b4dd19bd20f426e4c40b01b136361ce8b149a5f190426d86ce894716c42514c098cce3022511ca23188130fe9818c66945f147461f839f145d314e3168c52810f022c04382a48f0b33ac573447b8f0a1f3423d4a3d811628f2664c0a9099e2fb4325819c98a7113c9688cc8960747049324a69a432116c3de43cd88b611741e6464b82061e6a0d5c1ab117118ae30a9066895f00b483544a58c9612bc252431ba6d229a418d45ab8e06306a1c9c1c1072515de2bb8b030b5619a43154b0396062b9a093c127179111de1cf8476989b199c2274a2f873631324dbc0e70efe100a23dce2108f6152a4cec9a9136e0e644ce4871934621c250ac51d18a501168fe8c610346012400b80e5008e19dc0258d51107619c413b8dc91ba2006433a844507a23754697842d008a36340bd8a2f04ba2852715c1291c551b0e2d986c29d5f117c9014961967e2582685c5b31a15300e05d8c0287e30ff41f8481f8b62207a4afc17512bd3ab60d08103161134061868d009b2303046c883729d5704847d84c53873e0e6c6294ea9861a0dba753cd771bd13a9600b823c97c719b43348be29d3f22ec7278ec29d3b0d4c1fe84149d33001c1b380fa9d0b18d420a861d0cf9356e57b800699ff0794266844d98861132326c1211ab633fc326462b8c7a18aa741c5b30bdd39f62c393c69cf703bc1544e7989c2035a739c49b24c539be614923a9cdb068c1814e6785b643b228dc025004e146a732c1a300be0a9272bc04b23fe1422727c8bb1ea23b52721c2df1c85392e907874a97df2fbc2478be49c931d446404dcf8412415266bc57319ad1eb63d68dce99031dc43cb844285df013c17746fb8b6632021a3c3470df53916643848f18f5390e16d8a949c7b118c2338a32902314440ad88109c63123c6434e13a14e412c0a28eca9c1f1b34284469f8d3e0dca251c57909452b0e2da8ac28da716a43694e0d8b52171c6284e078ec24b4a1b1c3631b65380e3ce85de9bf302ec03b4c8d873226a2033cc8d00cd37de2088886994708ec5328ca2846b13f436c409d813a08d41e54df383720f126efd32d11960f126ded2ad037e07041e24d8b870e39f242cc39f22562162447c49512111a6e407869b0282362a40dc03f0282223a01bc0331ebe00dc73c43e787ce206c7474871933221c44ce4db98b6a16c44a64cb592ea25f44b9897b1a9a25e2658ccb10b92420a658cfc119691b3e33386ce939f273c6584cab8b9232da3ccc799054532366dc8cab07320e746464db987360e7463d4dab89da141a66cc5b31c0d332631691ee99874e3c6614c27936a36ea313c5c70c4d1006210840095e72bcc4e7856909b2309a4e7c9cf09aa3322579ccb10ad22bca658c9cf19b1312610782a0954f2a9c6244c558cee19d40038cb118a9364605f83589a8f351c8964265a2b23bb41f1914e834b079413a81a50cde19c49af82ab05a24a420d2c1a5034e09949458268989f40bc6278f1c98db31b42ed816a94c70254531455f8abe39923fbce45048a1fda1f3ce0d029605147db43e19b5636441f383e11e09203e40790149b6f3a041218e829b5736448c983e31e310ede01583b69b4b430c783814520d917de0e385f69b4341fc0a0902c9b23) (ReplayFast.packedGroup 6 0x16141094b1389963662583c22118b92c160b9932d06e510562898edd082a3012300c1210c012b2e10883bf0fd12b1e3aa87590a8e19846e249c7938e32842548c5a882b2c4c20a4ab1892245ba169c2d31a4529fe03e8d8894732f9c87c496786860dca49ec9671596086c5a347dd927a1f72514c1e703be0d1c6a180d682cb4dac58e8164936b3ad45cd44f789ee495c42249998c5e18c456e4963891e18bc604494d823a046c56e491795d6136c56f48b98dce1a3a249cfe91fe609147464381899e02a41c0849290ef2f142e38bc890bf132c81247b78f6e3c0a3d6c57b0f591ff63338e168fbf306473d42c78b7e4184163813b00ae1bda3d6c5b105be385c54385ff103906e60dc8cd28c0716c41108a7f0c06075a187c7ad0aee0c3a3eec94d0436258a187ca2705ce0c3c8a447ad85ce390c1168ac70612439a3c2c5230f091e862be8e4285771be441385890575000e11f864900051da68228ebf028a428a3aec6f91ae21d743b48f1f049e443a3b4c25504a23b323aed1611de6094c87847078ed20dd231cd11b10be18e236ac32515611b1e22f80d68d270c0c06c934a8d1714cc41346898c5a2dc2327c6331bc9160631a92e68adf0b6c10e857b0c9d14c62c586d48703067c12c91828583196c8aa42bb8cb6212c3fd41ef957607ba12dc2e7045a439a0d6c07d1d2216fc0728211074e2c1428b81ad0a26096c88a84b50d49096e0ec825b0b921f6c3248347122d096e25a91b50b0221ec109c647078506b607281d90b7e08441d38b050fd2171c2b981ad0bc21b1c8da421184262664514811b160d06b607287e903b2171c2df863500fa19f474883a70fbe1ff40b58229160a145c298843704b606b410885db24ba0b02108c7e903b20b2454182d505c225641b383410ade21ea0d6c63501ca01f41d385bf160a05ac11487df0ffa19f47488531086e096c1c08a8304b208440d682ba870307643f485c70702176c34988af0c8a034c30fc30d0e0d0e063f482c10e2619644258573236d0b0624e84bd10f616048db425b83b21fa42e387df10ee096c31b82c1052238cc05387db06620d9c34587130f9e12743d6887a85832a0c12c82bb0c8a340215dc1d90fd2246c2a387d10c6e171c3ed868b0d120cc41b7837324360aec1c086590d4a245212dc8770c52044425a884b0cc6390475e416b8b7e2c1428b807d01ca18d466d8edd197e185c12d867d058210dc1538a1f04d6187c62585db1d9605aa375c16b16921be212dc0e50252336c30b8cbf0b7e3b74582851700fa18d430f867d04b60b0421b82e118e2312c63685831fd63a3c1228ff48c3f18d42df807d19b63b7430b8623160a1f7418387f48ab7124472f43c1866a0f021d4c4cb1b910e262e3808c800b1f840028e38870b144470642bb90f61fa43d081d884b719f421b82a880fb187437585bf05760dfc1d4807d0dce038a03ec0e300ee01f4060825b05490aee33b85bf05760e14299829508890e16310861d0c2a187c2df8b350752324407142bb8c3a1bac07285bf05760a9c67a816f0eba038a1b0c57d13690aee15d83578346038a15dc5330cee16fc22240e58c6a0076054801d17da265c0818dc31242339c58480d318a902362be8bc6803b02a42df8d7d003a039406a81dd0c6a07dc04685d106ae0e12072c5bf0ef9007645c801d074e023400485d4803b0234634801c811b023463480e4835719c4894926681cb133c05485bf0c6a19f430f86150c3a188407284b9166a00a43cd819e811b023426785bf03563a12046c08d117106ae1d387fd03562fb408189968357133c31a87d70b7e076c07c83611b5a0b8433e836d02fe06ac30a861d04820aec61d834108aa156c6fc436181520e9c26785bf05220d8406a85d511710d8631a825b0cf90c6e318866d0b662c941c484c1262e072c18d435d86620f141e584d30b8a13d41ae85ec86bf0d8408a93690e2a1c5c98b873306be1c421b0c4cf01522fb40cf81cb06c1016e2da805a8c0318bc300431b8cc20c6a0e7c1cf147116ee2ce8c9a889f16ec318844e97ff18c43348c510c0e484259ac63506a619d431445ab9eb22ffc2d58b35046116ae2d5822c9dcb1fbc2bb887a9dc714cc1d846e18dc21fea70fcb1f04362aa2620c4d91c3e3102770c3d3067600ac09c90789db341cc32d90709d7712cc1b1875a9d67119c75d481b903628d21efd0cd218a0f7c7594ed58026009c1d94cd599aa44b26fcc58113692d1622f850494af295c5334ac983c2035a563cb45158e2b225a2c221168934de00c80e30cde19c43738077018649f462a4afd8b6a2bf2566c5b5159933f68979368987f0cfc323858e8d07074c3414a39894e28e2167c5130b0a191c960800d01aa0b3c90c90d685970d142df83cb264a19bc4ac88af01820b2c1b982a5032a139a5a4c5d1115d1c8e08f84a70e46284e38b87510602182495a42878c6234da11cc2db04360a1c11c8a12964f10f40654a2785be289a547ccfd2211289e16d8a8e855f127c1574a23802637e248ecae115ba24744ab46f594461bd4788824b1da91bd612a86f49447455c775824d22251f4e893847d20a103a607492208d1f06840ce8103113d0fc61f88d948ba7161466d44f3955e086c59344dd80ae014450f448b987e3882244c2df144d0f06318866d0b52172426e8d370f76)))) (q (q (ReplayFast.packedGroup 6 0x152e24b85cd23f2159c19f86370a9501062e685b10b662e2c4718b9900822eba31dc4970b9a47e42b3833f0c6e152c2d385b522d218ac2658a728a7b0cfc097849718a2233431d83bf0b9a18c48fc85670c6e185c48882150a7a264c2a585a91739152e33387c90902220a29ec7550eb214f43308dc70a9518ee3338baf1732124431d83a10b6a2e2c4718a74919b0f4c46649938922495224bce5514162ec424b91f91caa264c2c58b7c892f125c8bd4993932604bc8fc85671caa47dc5e28bb90442199c2d88c5294c730fc8fc4a47a1f2091477f4a0b9caa282c2d985b5171a395419f88e314ed282e4c4899323f239548fb8a470b162e6c5e2866708c6282c6168b7c948f39548fb8bc50cce264c09791f90ace291c1108c52948f39545dc49b585b6298a23bc39f198a11da4c9ce5515c924766f58f6706dd236608e8956919b395446c91f8825f04bc48e88cd0242047c49248cd825e23345024867972e14844338b98825f264c72a8989025e2e5c4ba849b136904be4c48a47123a264c08f812f12f1291e48e8e551736047c4be491d919a24724c9d1f715d630f45d0412f89b2123c097491d9caa47dc4f58aeb15ca26242e6891c919b25344ab894d024225d2433c58b18a22dd23ffcae3091e1d2e92c8dec8e7704a43f7902c8cf340b48ca8121073a0e6449989211351184e15a827b0c6610ac4248abf1e3600bc04d804f1f41165669b8a9c8a3717248b543878ce2362206cc4d5148d008e27f8d888023132c33780110c1a1914186802306164c9c06c882d0cf2248443340d9802219142c64023802219142c680110c8a183401184df09fa146a011c66f105a19e43de8921061d0046008875b061a20b42c6917e8023137c1c38a1d0a3616342ca801103ce0c1a008c4cb09be0e1c50e851b0b1a16541c8874b0ffe004418180d908061e243958019250a322c18340118046132c26f8391070e287428d874b0b1a1654105873b1326170400880c71afe25641b481e8802308b433786130c4a004446683069327184c3d847ff87162a64201474b8fee324c8fe451b9b66068c07688bd161a1f121c3c4cb072219bc01186130c4a004417884b309fa20b42c6830d201e41a443390bb027e33244ab87e9046e1fba011c4cb072219bc01183870a361ec4416858d0b823754187874b0ffe13f41868867845a41a485d90fb201e04fc3ee47ff89960f141e485051bc24c9462b89048e97137c3de8679861a3b94807451b804620b42c6830d1c5d0e462708df306150e1e2658a1d0a02137c1c38679072216346d94391834603b445e81f0870f132c28084df143a19bc74b858d1b6603b43e24023899619bc319859510ce12cc3a7875b10be3a5c0ab84df0b82375401186290a3644cc3fb8403070e1d2c1068307045a2332011c66f10be17041168633099612cc0ab8dd50eb6219c74b874f004630a41c8895b0fee1ffc466c80b0dc11ffe3fb85c10ffe08b4370443f85be264a05ec0bd119a3bba05ec0bd01990b660a8843f1936050c16c4cbfa0be0504777415182a240fc6db4a9f928a125454f4c9b887e2332648c5510e3e48e263cc2c51dad0d361a68328934b0b6c4d24c6d8b163982032c50d00c91d160e58ff1027e052c82a8edb02121d12634cec52166417c09f8ffc98cf3cdc3aa4c5d873a2caa62dc429130d314624b8eb497d719ec95d474b8c66162c3a549ad9f123e741f18e76874f0e9c25745bb8c8e26b22dbc4b30b160c1c8fc42c785be3a0a12fc5130b0a0d1c163837704be16dc95842d18cd231e2120c93f0c66132c3eb8221099617045f386331b3225c42bc851d0b82409430e82410502163c25782d1000e2a7491180d508b200348ee42d185a24d0c93d8ccc8a4b088418285250b761c725d9c63117d609bc26082d5042a19945d982a2987716a46b34c338ef608846aa4a2b8fde0f4c1cd839d10e228ac08d8b1497933c5c83c8141179116e62dc826e980b13346c44c03896616925aec58b0e9e349407c8b5c9703185c5a044798b0611e25aec6951d750fc61f88e1492d33d1c76f47f7914239b2085c10b0271174e28985d28fab06fc5ae41a5834a4bea3e1c0690fed1e9e1fe8c9088f312a423c45ad83ca3aba217c5ad085d12962528e448df716d43e1423380ae08ca2f8c0bf180507e6090846502b625a40fc87248b2b12cc8fb446b8b0a4f1a167c3511a6e30ca163c585059e0e9c1639270839f073c5bd44698afa2e020e7c97117060434234846b1406046c0e784c714d5073e03e8b771d222dd40e78b78898f18c46c9821b20f511ae07292e914d62d4c11c8b7e88d32e0c4b88b730b6635245ba44478a22111a229c14120f9105e2f887d484c34b74993425f8c8e16141c1837683534c641b981bb0bb1024e2d886fa812310442d6815b194e1c949b481a90e361c5438e85470ec24c5c2ca91cf098e1e9c0c0860508d211ac12f8261012602442cf8453082d18d631a8e5897cf1b9c30c844495df0b6c10d8dc1261d261e57785a1130d17fe6bd85ff1c2d2f26804865b204d1bfe16f8ec284af01bc11082df04ae34b437f4b71823e2e5a4c3cb970fe2261a47ac8f5146a15e43f7495392a6299c08f8ab293db249c4f64b498b9231025a3c45b1ad92cd68fb83691a11165e16f859688f70e7c286856918ce01943bd847a8427) (ReplayFast.packedGroup 6 0x61405381ad0082212c1b685e503aa159c119858525ba4c9c4278db90fba3f9c6ec85230fdd08ce00e80a70082212c0c281ad0bca3d9c13082d912e207fc19c8a8f19aa086c122883b1d15075602085e506da0f0c32381d504c2213a0eac5e50d4a25c20d6c04124e208b43c38c19042604e419d81ad06da213c4b882d30d4906b6938822d04260cec7a38c190f0e04e413282330549029e0c2801d0b820a04249808b014e07541e183a70c8e0cec7a381ad04cb1bd456580c4835b0f0c90486470c2e01041d38f4510961704045836d04ca4a940d686a5122a40b2132c5f907c23d644b88139109d0756053801d0b820a04249808b0cee061402086330cae075410985330a5a3d1c132836d053223cc1698971109e042e58e810b0c5109964258b05019a080c6a3824904c90a964258dfd0199075624982810cee18cc0208657157e029c00e85c1011612bc9528231009e07541528dfd01950a9600e818509261704140808b014e010425792a50cee18cc32b8abf0462013c0ea8f59027235042b3884b09c6080c152836d109e184c424867911061cea152c2a504121dd406642038fa23a2a066c9710422033474540a7803a17041408493011619dc0208633014e195c2c58589157e08c467b804f161a100a053c01d0b820a04249808b00820f0c1d38617168210246a08f59072a10dc1d58139005e3814101836d06ce029c427896d103e25ea045c1a301f2306402f848b0b4a162c04583c2892717040c2801d0082124c0d188e50fbe0a9c154836701de22f441988cd119e0fdc3e884e30c563ed41108940919f22f41e18647178239b2466cf45249a1fdc2c48ea28927170464b82810cee061400e80410c66124c46584e32412487c7a284e7109e1e9c4678367119a49344258971185e2a3c66a82451e2d233e1b986e1168e233a466c01d030a170424984e31e8a1624020920906ce231617089588f4f39bc69444938082124c1098a4d0cae162c42587a7118a08247b382a2918b01043fd836d05ca21244e78915109e0efc03781311dc23c323d3c0411bbe34246528ed106ce1b82249c7a70fa2191c322862b02de08847b3894109251e9e02083c30f4e342491c83671a8a05463e881508f4f1f443158221128240b474684931096093c2c48f671ffd18ae7f48fe7109216e624a849b172d0a062e08185003a18cc3eb86b70c56138c03e83c30b721e9c133828104421fba3d3c5c103461e9c22245b99eb204e42dc81a3114211122dcc2b7056a11f41344185803a010431984cf1bca264c0c28bed01520db40318f591cd106164c984cf02ca18cc6f2801d118a2334488893f12da16e40c249118082264c00e84cf0c6637940b288c5119a08b408f8b97093624441b68e6714dd233610d82211aca1f72462c22d0c6610946a88fe71bba3e9c425847d1fd21a9c9048d808d4f116c39585890d4d00760208129132618cc00e88c5022a37942128d73119a208c505849b1365282e2d09210936709bc4b648c58c6624840548e69118a0db457f48cd8252133c4c986331bca045446689b30d6e10924eac12903461b3434749b38c6600748844425843608845608a55084a2aba4c9c8a70a62212a00ec1291a961e1c00e8f5883ab0b5c181418584722752000d10100824dac824817506b63b2401c81d5214a0da41b68191030a43f43fd90ed1ebe4244104800121c520be24d897b105e25f24a6c4cd02ca079461c81a3109d1d163a290ac922f417c10a82431b9e0a820cac29f0329244608a8abd034607ea471c22d155a3f9a466c6750c2a0ad463083c3114249848fe48a78b0214c424b48838b6235bc4d948778a1a046c6bd408b8b7e185c4728e6500be022c1b9898b0f16044a433c58b17020f0a16cc84f06da0b6240cc957044226a2019cf2b0066206205ec0bd1fde0924744416f82a20af411e823f12d205bc00b88a690b30af41058deb06511f466ba894d140a047c4f547cf901e0c0c4b942d985b21fea3dfc22d109e25c43ee8ec721fe0f8c8844701931e19ec3ef46a58d4a49cc1f0463b84360c1438d87010f7d17ae12c8e328ab70da41b381a103321e2c541454b895e0ee4204453d83461b6c15444978cee263c15a448b8552012470243fd8772100a020c041092e47e48fb8aeb07fa2b8c2c58ad9091638843e786850ab62b72245c04123ee245a1fec04123ee2bac24b89170a990fbe2318858825f3d646a540418a96125c2e6853d23f2159c19f8e5523ee04bc1e9858b07fa0fbc43b848b1c421f443598acd14ea010448e85db0bd6446c12487b68917136c5d2412f8a9614f41ca84970c7604bc28e848b09a6140426583b0825f04bc24b853d1caa49cc31d91f7039e26240948e5c8c77298c28e8e550a7a49cc2a5849723f247dc0e783bf1562219a2a5d1f923ee220c28e858b039e18ec24b91f723f2162c28e81cf077e39542a54883a3ee2efc43bc497025e1e3229ec49723ee14f443b8bbf0a1a20743c0859d174221144c14877a3ee14f424b8e5523f214742c581cf077e152c31dc4911741152e8b78d1110ee461229ec631092e47e48fb854b0a3a162c0e7853d18a218ea237c46f1599152e8fc863323ea125c44183d30b9a18c409791f90ace0cfc46683050e361acc566854b14e9233624b83d30c620cfc556854b8082152a441c6310b62)) (q (ReplayFast.packedGroup 6 0x12541cf9016807f143456d83ef15b90076035867b0066075401788e5034613340948695002200740d988bd23fa00643958219075604a401f822115b61f44407403f82521fbc4078b8a803b01ac33d803303aa010401788e503461334094803f07ee141c1b682a9003900fe01f81df0a0d00fe035867b00660754020802f11ca068c26681290d2a0044283836906da079c8ff82a9117a1f1400b80150032100405c8cc101aa366c139808b017a28d45a58143007d02f6094883b101e2a7c471408b931a255c3ee896d08521c6c29b808b1c56253a045c9f912f500ce017806b099a04a433d80f901161b6c11680bf0186300c6d5402f8d2a004401786450b4a00cc25783b9180e100a019c02f008219146ef86951da2169403584cd025219dc31982d912ae00cc6038e97168e009c0158d8105e24c94486834509f6138406b8373198203ac2af897b046e24d2019c041005e16943228ddf00d6133409486951da21b841b3868d1a123214270817f081100be020806b099a04a433b8695002218cc1ad802f017a031446581b3109e0d8c32b858b0f4e00cc4db840301fa05440abc1c1198105462af897b125624ec49a847b125900ce0d988cb02520f4c1c5872b08b61bb400c84ed015a1f440e0880f103200ca062c507017b00bc03584cd0cee1a54020863303ce02f411e820b00e6083461487c50cae18a205ec04106da04a40a8402f808201ac26681290d2a00447a3815706da00bc04dc7d1018900be7a381290cee0f4c31986570b162afc257822d1eb235041dc802f04f604e4667804f0fa23cac40780bd01363a220abc0110a0e1a541b1858b095e0ee4353840280d701ac28440ab8db620ca053c22112f501ae34a804106da01ac2c583c30c2a362405380ab030a01cc93886f8815701ac2c581e70f89029e72b80f9106501ae0f381e505621a5400881ad00d6029c0559025047a005c05689690b8501ae020869505620db40d681eb02ae01ac0f280f91cae068c4ab82b1002214041d5822110321fbc10c880e81570104158836d035a02ac37041eb805a0064257823d23fe1b820d6c04102ae07941b6869500e6061400c84af23fe05420abc1e500820db415886951c1e1ac409686a1047a0614370406b85621a54035807302ae0616353850082af010400c84af23fe0b62039c23f01aa1eaa035c1e703ca01041b682b10d2a004403581a3244202b475286e080d71a54020806b12d207941b681cb0562004405582a10dc201cc8ff801702ae19144b082c882af2b8c56d8ae515ba11ec57540ab802212bc07c83fc80e725a400886e11cd601a41d582210fde3cac5c58b9917722eec24a88451112171c2168ac680d70794158801d845a1022008c041003a255c0ab806b099606b41588073129a02ac72b80cf0f521a543a7801106da1a4c2ed838b155a08cc6ee81431d964132067c4cb16ba16f45f340ab80d6132c15880ab04262d742de8184815701cc020801d12ae01ac26582b1109e079c1b68157035a0b64104894d03d61a5411e8a53002e02ac06741eb955a0abc56c407380d6132c707812900d6132c1588157035a00744ab81e51b06120c7488aac80d701ac039843b025101ce101806b00e607ac0d1801d12ae2b8424d84e31e8a1fdc4ed831513d507ae0dd8cd280e701ac0d18203099e067c0d089db01da22f4181406b8082080c465801d12ae2b8424d81570c660ad4140884f06d20db41d3902515ce16f411688e305b232fc1048c6300d607ac0398a5308be115c13e87470b3507ae1b4868d10a23b42035c1eb00d608fc7a2855324990e9e33d84cf243e139a140c01d12ae2b8424d8281114e04a2140c01d15c2080c4658157003a294c0ab822d003a255c24d828102ae010400e895706da4b3c3fd8209019d087641d821d0fdd080e3198203099e37941d381a3087607ec031801523fd10ee26789d4874f055c00e895715c2126c10188a7045a133c0b282810082255c570849b06da2cd45989352840704a41014281955a120a101c01d12ae2b8424d82030346239414083a316621354322932513ea36f418a43a3a05a41fc09f90ce850301044ab8ae109360db40f58b3501f247fc598870d1da5080e00e895715c2126c0ab8203265a04e49938d0900521e1c0688b3125620b92101c12912ae2b8424d884f166a2cc46d0820282af0a042678129003a255c0ab8ae109360b4e3e89026850300744ab815715c2126c31987d70d6e2cc42718e6282af170431984cb10be1ec40ab401d8c66007426582810fae1adc0abc0410a0214240ab84ed06d2115c0034281803a132c15881ad05020b4c1d386950eb61d3c0f38aad086e0e2c39580190746284221bc12907550e9e00e83a705a60a040d684cb056204a4204caad07571f446ee43a785a6007426582d70a02142422d871f03ce1bf45fd42d393120072140c01d09960a04158c1731196140a140c01d0b7a132c5ae8be70426061621d8184835b132c116878704262d742de8139087630640c2ce91014f0ad4134847f0561007605381ad003a219c116401d835a16ec0538185003a0a0455682d30b721f444178978850316f40eac58b149906b60538185003a212c0d681d505020a94169c7d11fcd0a9610d883b1ffa093c1218e8b13de3fc2140c21304c32ab4119cfe721da0b6c41d41d5803a) (q (ReplayFast.packedGroup 6 0x824039854f1bfa04145bd80010256143c00b82a105c24ac2032c041007e084c09785bb1b9a4dac017884b05760db43e18f16807f00bc0088633007e068c472808b0b72024c3378f450c8a3b442b380cd01560454094889f0d961ce46e686cd020a041c0609319100a16941038c4900ca487c4768ed3017a2d2c26a842514b902ae017808b0b720b4c020803f012600bc05580b906d2076c57d40b98c8a068c0cc921f038247f457d8a0d002a3872055c041007e024c7a280cd1da21914017808b0b7223940d193251a122cd41b38e1d0e8a31a400a824300f202f42d28f5881270104017808b0b7200fc4728011015602e41b680ef0e72024c27183a302de019426c87f8817300bc271803f017247f400c802f011616e405580e9002200bc01f88e5011616e405580b923fa005c11e86db1da6024c0d191f3017a159c03284d9127a245c242919c81d320240a840b9808200bc01f808b0b7202ac0d18919017203a40ab802f011616e41694157817e030498c855b02320d62074c89f1eb2162c2f340b9818208fc0178aed018600fc04585b90156239476980e922a202e44ea8b31017a19ec11081d5128103a6060823f005e022c2dc8aed123200fc07680ab01d205461fb85e681d300bc04585b9007e239405e8c69048644b2055c8e500f2373403d8c190bca2a24460801715da31a41d1823d017a090c73887d2812722f4055408b81263d144ae803f11ca00bc00880e9235a41f423e847f236246840458aed251903a62b989cd137226ac4ec848f0b66302206cc5730af6274a049c093005e00442c58cb4812700fc01780791832212c00b823d225a1794884824322b100fe017801101d2159c049858b02a2055c5cb8979023e2de401f91510d6a03620abc041002200bc07485670cae024c2c581511096055c5be8b1112f9055e008851d02ae25c41df803282af00bc425801116222dcc5ba81cf1c9221120a8c84b12ae2b740a88ad910fa2b6a0a8cb11161d024e0498add15c6024c008802f01d2159c0328adb1a9a2b92049c011005e03a42b3815102ae06142d88092830b0104017801101d2159c032815102ae32d42868657103a1de43bd91cb15a62e1401785b919022e820abc011005e32d45cc802f108a1d443b887550d66010400880e90ace01943ff84d9030616e432b815717ea110c5ee4157805e010400880e90ace01943ff84d909a6195c9928bbe82a30104008802f01d2159c032865702a232a44e987ff0306134c26c8bf3264a338a0a8c011005e32d400880e90ace2e6c2d8822108c6047c23b8b8c8127481c3c0859d108a32d2032cae1172e01942dc8cb480cb024c03288450eaa14dc0a88cd1190608841cf8f2682a3481c5d740659396269c03289cc81d3004401780e902a2055c2a58b6482af212c1d883e116f615ec8cb8aa7142a148451741519ece222c03984071096179a074c15701d201cc20340e982ae03a40c981851e8a1be40a886f924e2101c1b18809035a123c2f3419383fe36ca0c2c0e902ae00bc0208ae1172e25e40c18151130e216408c818502520b62074c5170b7e0f0c30a90250c2e336c7a38157030a03a41bf83a5072a3d14017840706c636cc40480c3032625e40d6848f1c8d06b64dc89bf196215cc26c91b8832701044ab82150786186c7a2802f00220d9c454832912da10a438e859d032606b42478978835b30041374193a35638fc5cb84d9137d061699380d31b6503a601785b91e8a03a4094819309c634f40b784351e3505be2b989ce82af0f0c30b80110d4a25c40ab8f4702a216fc1bf922d0f3604e407441578082004435289710ad648b49dd879b027208f416c41519e8e1e1c09c8d4b01d103f60658c911bf903a6020884f06da313a06cc213067637f2066c3f71181031652484d901b101ce03986470aaa0f0a05eced320921214883408b8d4e1c7a017c989005e05cc4658506805f1f44008801d005e084c32383c30ace01ac094808b16f61a0456c408b803a127c01f88e303461ea460c85e5115901ae1d8812912e21f444ba8491202e268c646402f82520074008802f11820b5c19c92730676030c00c80ad00d6255c6b487ce80d704a434d87d1007d00be094801d005e1fa44be8b7d093e00fc0d187a91832179433d8ddd15ca0aa4152403f80de127c745403392e60fa44ba402f808204a400e8011005e068c0198dfd12e20844427836d01d205bc6894033834604a49dd877f047a03ac3708ee304c900be0208129003a0044017922d0c324eec11e803312e21a941df8ee31d3e24941b685090abe055c283403380821864008884f05b20db47718c4e805f0104094801d005e00fc01987a90a1237f416c836d041225a440d8a6a807f01040948c191e8e37f4427836d16ea12540664033808204a4017801d006637f416c821104123d9c4b48a3514d500ce33d8129003a0044544807b00f217943ef8507002e00641b981b304320d1420c87d1146a203c536402f803a255c4b88dfd0f523064544807b00f2179433d8507017e00541b982a9036633041a2817712da248c11c8936803b004434a806b0cf619dc2668129005e068c472803303aa00747a2856707ee228421b803f0fde022c40c880f27161df2045c6450c662b8c5c58b99101e4e2c6f482f10fe100fe094822112ae1f4401f8b1b1652) (ReplayFast.packedGroup 6 0x33ea05cd11b0c92185c1bf80bd079a18e434880b8817b480c37680b9a30e15148b840ab8c8a1924416858d0156461c1e69202816f191432486170c6a336c2c88e4d09a102ae3228649105a16348c386910c7102663368e16812709bc1438d4f0f2e09442f6408583ca13340ce839319fd020e0548c38810304541c0407f8c5e1302039cd3916b5019621c8cc70c960682004c57d0102021400486e90ec201cc43f400980120194406407388ce1322032c09310f1002644d80730156002408c8065001201fc4348009016e020c41080810c820c7404c40b780ca002405c84d9016d02e641a88b50102020c530886480ff01fc04188c9106a22d40628864816f020403f80831186242c5ac88290172286204cca61107d0196040808300ca002484b86450139019603289db1a121e740df834e80cb00243228081010a020c032809d2129019600480650cde18cc0c780cc80cb1914042807f010602747b64009810a01fc0418065001202dc0688f6d0be60264684879d01d22c2204cc0fd00ca03442f9807f010a020c7b6800901323e144e4896481330214068807f00ca02647cd80b7017a3e5a04cc06500fe021406880090be603f40de8f35016e3e5c242847d1f163e541f68f87013203fc4a081058b7e418204cc07f010a020c04c8f6c81ff01fc04280831eda15642a88f631f32147c7ae827104963dea07ec00900ca03442f9808500fe020c7b680d501a603fa074c02904f1034600480d101aa034c9c5845906aa03a408240d1816e002403280fd118e03440858dad1c76041a085c08300fe231c0de8f311ee610842428e1a820f499401581031ab22fb420640d181a22c0a082c0b7001248e41a8807f00ca020c7bb80b724723dcc05e8f6881fb02dc004815f247203f443780e981d202dc91c8065010201fc7a48f4b017a3d0207ec009225102f6343890b09aa23fa05bc00900ca020403f8083016e07040e385f31e7a057c92684e2816f00240328c0d241218cc042807f1a7e17cc9328cf90eda00a431484e500fe02140418f6d01aa117c22d851902162232004c64f017a4e4405e80b700ca03f4004806500fe020c7b74009864a0664004873081fb019405e8acf084201fc05b8f2b0ce218cc39884590012041c0cc8105064e3744323888d057a03f442488b7023e2cc2082c07f01063ddc7b986871ed102f6032808500fe3e4a05bc065010a01fc041806b1eda17cc19281671f0a02f457d807f010a020c7b680b709d23e6c7cb8687020902f603285f3010a01fc0418f6d064a05a40b380c3190a02f2085c76f04763d8a05ec08500fe17cc0da8f55026e138c79a8f97109205143658e7480d745441e8406580ca02f40548081010a020c9c890951b3a367c14a810b0ba622341c288d700d61e92085c0bd00ca02a40408085010639ac08588f7110e243a085c0a90c5a020404280831cd64e446cf87bb10861d84474879111f10416485810511bd01960548065020f237c2d9891f0e162192032c87300ca2252082c081010a01fc47f87cb0f5e109a05ec18f0c6602f4066c2890cf902ae06680bd015503f67b28fa30a923e3a074d129233e499205ec08500fe020c338818b01d234cc05e8d3e81d3062c25c86710152103c36a8279000e035439840cd810a01fc04180ab03164d646998dff26ae38646df40c590b602e639381fd0df501ce039889b000212cc05c81e5099a22e40428083015619c40c58293056602f68cf81aa8173226c000848d10f202e44ab8807023a240442640b98002123405c87d923d61fca05cc08100fe047c4808d5d102a1d6430787c081570a243af4093810201fc3e088d9030101ce44280731002221403988fb10c223bc08f84a7120101ce43f807310f1022e25a800080e720e404280810f221dac33287670a761d943a98001091a2404319807f0246048442d87e50fb237943e587ec80d7166469a4065810a01fc04187cb13ca2802026cffb20b6050477440418c62471201fc11903ca4d4201bc4c124221984179830504362a12019c6d318fe039496f402f83b60dca008c1bb0d8d000601f85bb0066311401f8647078600cc2a785550002004401785bb04260ec44258633056a37f44b8810b179100ce020803f0b7600cc60c802f1096391c1b6803f042616ec60c80110762191c1e1802f095e03f47ac81390002212c4278d6080670004017803f0b7600cc01b807900f62a2400a80bf009a1c04681404d807e16ec01b85e5000200bc425821304c2004401f85bb042601ac01b807b018201e400a8017151217944728033000200bc42582a106e623c413c8315100a2bb406283a2806f00cc0008041005e00fc2dd884b0c8e0aec1b680370212232c6ef81990abe03141724037808200bc01f82bb06ce0db42dd884b0066084c00883b1006e00041ad82d90f7e25c4035827b20f243244d6817503621bca019c001007e191c1e18567002216ec10983b10082068c026813905b200ca026c02f007e068c00885bb04260ec44258647078600ac07e84e305ca2cc44a0822122110006017803f0b76212c10980110252373424b812f000206440cb8757009a40940148bf91a521fea000c03f042616ec6e686470786159c00883b100020194019c97110ae00ca000c03f042604bc2dd802f109604a424b8dcd00220ec432383c30c66))))) (q (q (q (ReplayFast.packedGroup 6 0x19149a0412d8c8a4d043228649178629f409692df090229ec1c4879701d104b60ca812d013619140728bc7141e118c76041958c8a2e7a096c12d0c8a2ef2096c6450c92180c5e1409b8c8a239a011c66f1cde328a008c34526ce026c0f281e700464c941e5890d0021008e00183450045026e00183450136008c992409b80060d1404d85ad0796008e0118ea881370d1468a861e800700043228abb00064c9427e8a0c8007000404d84fd157604b40018c6d06d22bea001ca89032a000c3228ed10fc6202c01241958002026c27e865b035504b604d8003000204b439080cb15120ec40afc15f0bc104b609683690002026c27e8abb15f504b600180011da2026c27e83d31cc232d488d83f313ce19143f1880b16a218cc33788271eb2352c1b7804d0d2e09240ca82088137000c68483691cc200044f3879d047e343c0124003800648e468485d706d215847308db10e9a03b42a88d0701950096964914880070d1c322800101364ac400183cb087a0da47308db10aaa279c59383b51979000e1a3809b25620094322880b0c6619bc00181c50002003468684fd09a6123455d81cb0bae351434b81f30bb206a43c480ed025a0a848b481ab104610141ca81bb041e25746c2420f8542206c4ee899925c1026e0008abb0c8a086492687e30bb2202c0d480ed041e196c094809a84330da4107cdb1113a0002106c5b309e900f65b5803d0dae3de2105c4531e3106560ba8827045a3d6413d81951a964b247748f79009a1aa2104c1291d0e1edc3f44207845a209a101c66f1825008e1b6802283d70f1422f83ca83bf3ab40ce402f86924b7401741d5921a312a0e8cd43068e0d1461b93670be239e20e7c17f05c6138446841bd92ae27c408e8b1483772b845cb85a112624a020dcc1cf15b106de1108c5c836b18c41c241b38b0a191c38c41b18ada33aa0d6d2110c1235e20d5c64524b9064e2e48c9e8323132c53f418b983218641a94091a45a4eec17e400980120242007c009001d06262d8862d11a5001626f8004812716cc318809280fb16fc03e8d5a830f0e6c6c641858cce0e820c0c21b1369033633f80cc82df06fc0e08d0882bf196c65e4157841e30a413c412b819a2e940a0812a82a3055c2f2815082af0b048ab41519e1a196c788412b975a191455b87190b0a25dc5d6801d07a632940958ade82832b7c4bb8141019a2e920a0cbad000200741e9825f194a04ae1e98b95174e047c2c1806f077e04ac32d90051b9a3bda095cf111b9a4082091c4a9157103365ca80cd02461eb45d64123819a0b7c5d680cd003a15e42d88ae7150e244a066c141019a2e5474085b1003a15e41ce85290f0619740918a5d18d6255a091c01d000212347408c5d12ed03360a0851d045a3a042d8801d0af218cc1e98c1515f20b9c066839d21d2048c1d888370255050656f801d172a08840a0801d073a16c42bc82210a521e042ce8001091a33bc5d6864507b619bc595881f15022704497896d022a13348128187187105064c884a918b904ae40f8bcc82473aac510411380de15fc1f58c330e81042e0008ab6820f060c5ab40ff890213d43cb81cb0bda0b54402401d975a007407ec57d175503a62b98acc81a315f459c401d95be2ddc322801d06b61eb407480d1193903a63d680e906b6191439180fd083632e207ec64506b60342074c35b0c8a1eb44e180d18b161c6200ecb7712ee034434a84b3003a300c6108c15183e047c3c640d197462e5442281830ea21dc45b48b57093619143719324819b0b6c16f8a8a818b047c50940bd8b6a074459d403d96d600f414190e6817315f44c040758682368c30b917f00ea0dd47b382e3223602e4472805f23fa336c023824701b2428c822813f1fbd02e66d1917f00ea0dd47b3911b049a3bea03acda300ea247420f917f00ea368c73085db123a446c05c8543049a3c0a05ccda300020d0430a8075017a0a6c73086330cfa13fc3898bc5068200048bf8075017a0a6c30a86330cfa13fc90481b70c2e368c73085db06d602e400d80c51316317c0c48d1f0225031600084ff0c6612bc62f8de30fd2248457983d1077238b47c18972817b368c48e87f480eb02e48bf83410c2a00046d18e610c6603b403a891d01f21b3403d807107ea02f4170836b018a24842ed8639019a24a43218b8c819b176c88d9181048e28e45e240c5a236486c2f186390fd2091c7ef40bd81da47f407c836f0a7a0a840dc867b0f164bba05cc1a31b4624743fa8299083d02ae66d897f0b2100fe62d8ae0804719241b886450c6e00fc0f28023015615dc4bd8ba515c619445cc40ab93022f0c5de8ae910ee283a011c36f007e0dc40f280f10396191430d866f0afa26045d58ae9141e008c08d82e9194e0afc1948b5e8047079401184a102521f44805403f807e19142be8bab09aa2ed201fc6490c8a247401f8bb506e20dbc0558ae914f6086c5748b9f0172047c4c040b985720c1201fc371039618dc01f889310da2e5201fc37103960dbc324891d015602e42ba8ae114e6086c5708637172e12643268d6b141200fc4c340b98c8a19245e18bb110da2e9a05bc57d178502ae2be86450c92185c306866f178602ac2df80b90b2202dc0ed8bf1096e260499389af01f23a7205bc6450c922f0c05585bf017218d417080f1016e1a8c299917d1252) (ReplayFast.packedGroup 6 0x1652083ccbd019503a607e8001096a00761e9801d01fa03a40688001096603f4000848d020e31045d141078de203f4000848d09b2041c342877309e1041e26c81070b9a2e9a083c5c50c8203f486b83bd151a064a074c0fd01d212cc00080d181a22da2074cadf01fa03a4000848d07a600745d18977172a13643a540e9974a034457c80d107a6007460e84d90c8203441e9801d044225ac61140d195be2e54068821b12ee047c182871d0b3a2a8a068c0e9174603444bb8683172903a653880e9020e2e9407e84b30d2a034405a84cd0a02134c2a68ba6820f075405a84cd01a219fc1ad8ba5020e248441b821f06a2263c1314107974a032c0688b8705ee2ea2074c1d501a219fc1ad80fd016a03a42668a71180a03942df85b71bae0b3a074ca71016a03944bb80d10cce18c45d18b8703a6136410640d1825603f2062c335176502d64bb80b5018a4a5c5ca40b5816a031431e89f51646073425587b4816b03a405a801d018a199c61d8c22818b2eac56f80e904c202d406580c50b6e2e92062c0b50ffa007205ac0b501a2046c4af80b507a603a40838c25138e32840e680c482a316a40d641078962041a08dc0b513ea2914258823521b628ca05ac0b50236290c0748a2102a60f4c130849f181e0efc8b7857100de0b7c0a8411b81d202d4510815304ca084c520857904ad02d609482650236054c13083d301d201bc0c184a916ce07341468e0105be160c5f08733016a1c5c63983050492086c55541839d161b9c03c807b15121ea418a8015017e33020a9c26504c203a4246823502a609c40e68b67191e4ad40c18759179a1984182821b08f22a2c1248c0a84e312341328e3d146606dc5208271025628b43338a5a84e301bc1328261046a04a40678e870b06196c74740c5818a1b74966415380de0754074812904ca08d480486590cb612341e981530dba1c5c18082f104e2099c73f88551a2e0622138c3d315123f52132c0e915f227d40e6806f164609943058d9684cb2c8c4af84a902a5098650380e915be2da45d186310bd21ccc1688ba884b712340d6424983aa2c4a121c2211a5908d608d811f146503a607480fc830b026c4cf4107940e48ac5ca40e9800203a4065848d0282199c0838b9509462e92083cb9503aa08d40a080e9019606142318001091a090c3338b870322132c2de8dd7020e24bc57e89488487199c4fa89571646128c4478185166616d458b819114b908d604580e980020f4c259801d0fa22e5411a80e9147d08d6000848d08c611cc3a8877124e903a64e080e9174508ce00c922684230b9c72183091ef10756319830d1c4906e66558cb2836312bc90c41798afa1e520bac30d17d104ee0bc8096823b171c44c410d8c4e337a074c11d1ce5032e065810d0372385c56c40cb88d2032c322823301d2418409d843d0b0a07cc1c140e996fa2b640748b7f036206e2074c1d508d20434758817516c629ac2da886309020cc43cb924d0b8a03a20bac97103aa05d20f7c66f157637c40f7417588d2032c55b86450cde15cc56c8b6316ea1c8c5bc8e5b02ea280a0eac4690cde08cc319810d046a2fdc4b8821115b22dd40c184c716a607545354235811611a2119cad904662d8c121867f0469090e23486310b4e043411a824305ba114443186b3066249342e285ec848719d433d86c116f636241198469134a2a6c2de8a97046a18c42d3810d090e47a42e583311a12134c59e801c846b1b040dc423396fe08cc33d8235019618d456c823914d508ee2bd879e846b08cc0dc857b0f3e2b62119c67b0cea11a43198233046a36242de8b83000608ec5a98b3f068a2014926833d115d08ee33a867b1b1208ec08c8b52847716f423480030c8a322c12f801d189636fc2338bd517b2134c71b42358466032c5c142338cfe06e42d3810d15b2423c29b83ba8433086c727420f84b2171c75b41d583a2026c0ea4209832230149af82ef00f906268148bd72035061e32d900882eb047c5a8848d06b618cc04d8175039a04a406286dd02a601a40c385bf031213fc6eb823483133f6432d8be8830f12340e6811f018a1b740a9806f0195033625980cb173239842c78d43019a08840c482df030d062673084b30b1e350c47090f7019612bc90c92a51979061e2468e53095e489490c92a518c9033625980cb17320334335863306b6255c16f806f031213340c3841d04b5061e065866f1242263c1d881871de906260c489f283cf04a487a8a2b1fbd06ee5708711130d018e1db83b10f3602a4031412d899a35fa093c8530c8623f4495409b8376026c0f3812d0c8a15f43248bc30c3615f433f8981108a060c3aa8547024e2d7c2f5891a83cf19140e2c57d15d104b62be81e7013619143248a7d0afa2ef42be8bc3025a15a42be93410cfe049c5d58b6f0b8e2b0c0e28b190d1229ec5c883950a6a0ea20f3c09b0c8a4d043248bc314fa19fc0938bab038a305c5c841c58b8e111c29a8b24837719140d5c57d173d026e2be809a83530044402419580224d42096c50d0a22339204dc64515d219145da81a9025a065432286491786026c53e81ab0376171c5c8809316bd06ee3228c950c8a19245e185730cfe3ae443e801c835704b432286491786026c30d8c7f0356332c2b984d523221afc0aa82df0cc630d20d5c5c70a222eac7598b908353)) (q (ReplayFast.packedGroup 6 0x18405085bd117208da050c061021612cc065881703e20b5c373815e80c3042c01184f909fa0194106404d821612cc382802309f213f426f84e101ae0134050806100ca0892030c0a10606369c0fd404d809a0184085865b000a033e116812921ee08748044061809a042c094802309f2137c25980cb000a08b403080e7063e033c0c440e7845a04a406f80cf8fde08742bf910a80c31b2403c8c930d2501362de804d00c239841d780050c8a19bc06782a504e20334141822a819b1be44ac836705cd01860858023063e04a425986450cde1614299852b031609c400f404d8b7a042c01184b301960014030906126961c840af402382162d4432283c50966001407386c9004633b413f83b10996141439f80cd0e320c1c36c818721ee1f7410e804d0426289a066c0e7021612cc01183b1099614143828645078a28a41b481328047042c07386c92472171432283c5096619bc0669273004603bc99287bd030604a4748872f245a007c2368e6106ce0aba077c10b0c8a033401180e70d92001438c830705ce1a2a066c10b09660332073c10b0966032c32280e701de057c0668ece81df01ec60c80c308d634aa073c10b247212cc0658005045a039c32d8c2f197a373454490090a0a36fc10e84cb03cd039e08592390c8a0f1425980cb000a19bc7308719264a1ef41b483671b7a03bc0af807901ce005c13b40ef88ba0a02073c129045a032c373817711ea2772068c63102b903260b78cc1034205b2002c005021500ee6fe84030195001600284b3183200ea02bc7ef145607642bc8365024a466201dc4b3007632946a186fd020a0014259803b194a350c0d8403b807619bc00284ff01a2191414184b301963624064403b800a19bc01d84cd01a2306a01dc0050cde00ec14f80d1009e0a6414a84cb09f22c2c0618645078a12cc06580050cde057c771812b24f62a94695403b800a19bc32282830966032c01d815f00ae033612f81b2807700143378645050612cc065803b0193057c02bc3b100ae0edc26585c1088100ee09480050966032c246827b02be14cc73083df03121fa42b88b5115963b6401d8f90800b0014009c4cb0399001608584b3000a004c07580f101de0b8c06180bf01921bf416b92190e5a00ac8a880cd099a21d2066c16d1526196c09340c9821612cc0658005002603ac07782e30cde057c1d893bb245a1e6c2e98c05107a007c0c487e90dd6171c0ec401f8196057c32d900921ee446c5658e948027001463c801300020bb2009c0050c8a12cc06580130cf6132c27c9239003e117403d85d102be2cfc10193bb09b9007e33d8c9718f219144688e3b01ad004e00980c909be007a009c4b3019603340098027144648640e683b302bd033663c864501ae073c71d401f8f3a48e432283c5003e035c482830a803f48e432283c50e6e2d12002c6450cde039c15088ad003e001474d8501078a48e43ce80cb019a11740ab850515ea4c94192885503de067c1d8873502bd033651e80e7115a1914150801f000a0f140c987eb061500162708004803f042c0738af501ce0a8400e8645019a000c27e81e3078a007c9c88307037b45f484c84bf22ed033606680e701e5033606080e7115a0a84322866f019a03f40ab40cd896601e400c80c301ce22b4156840d1512373430c80bf10ea00540b6817708da030400e86450cde16fc12b81f3100a0c1c80480cd0c86047c0de42ad8b822f9a066c0cd16cd07ce49b8933125a0ab449540e781ce042a0c9c0d70fc212b2073c2b5099a132c33d84f90f3a064c25980cb01ce19143378ecf04e2057c02883b103e631620c9c2b50966133426580e71a86174c1d8819281bf40a406f8e8885731c7c0af424192ae12cc12087ee856b073451e810b056a12cc373864507220ae428284df032601441d893bb0b7e174c62c895b03e7196c413419381961914337815f0326243414041938196057c652866f0c8a064c0f982350cb6155441341f38bbe15440f986f88573000c49c42b589661b9c3378c05013e37bc1d882378966032c322866f072208dc6a185d901ae49341a3834b060e0a0465e42378196163c76785e083ab2e6411b89b8810310a49b4821501010546334815080470754011420383aa080a159c1d51d4d055e0ea8156856307546c042af83aa1d72152c1d508290a4e0ea82ca851b07542d5428983aa3a82141c1d5157d0a060ea839684f307546ea427183aa22fa132c1d51c95098e0ea8d8a84c3075463a425783aa31220fbc1d503ed08d60ea855c843f07545fb421383aa20da106c1d50f6107360ea87d6836f07546f2419383aa345a0c1c1d51049054e0ea8cf282830754490412b83aa1d0a08dc1d5166d03f60ea8dd681d307541c740d183aa1c0a05ac1d5243902a60ea867c81070884279406390a6190c495405583aa2fdc0f28064806b075426681e50b82092404189210152265c02a84b90462287a00ec0d1003a00d404580fc806b25dc5ca8035003a032c1cc8adf01fa02d408f8001091a39443ac866126d2018c53884cd036e2e941c38b5680c7047c10d8d8e806b03a45c381d501fa02d400e81410cfe00d441b92e9174900d601a80630256046a031c4cd0b8202a40318444825707949a185f7146d046e9af92dd03fe13b43de4035899a079445c858101ca069401a836703fe) (q (ReplayFast.packedGroup 6 0x15f45da41238afa326208ec57d17f9044e2be8cdc821f15f45e5410d8afa32da085c57d17bd04162be8b5e81fb15f45f240f38afa22ca077c57d116103a62be8b4e81cf15f453d40df8afa2892067c57d143503362be8a50819315f453340ad8afa27ea053c57d141d02962be8a3a814315f447540918afa02140c886d2810b15f463f407d8afa02949748bbc80ef0c340ca406786ba4dc2019c57d0065018e2be8bc70b922f2a030c57d15a2172456a405f8afa35245e540578afa2d0c5a74055823a0432028c4d7172d013665d86ee80330004065867b0cea079402a88b90031012e2c180ca806b00d433a804b0552068c01a867500960a8c9cc81610555012e33a803518de19c41ab8a1f0096005c8ef404b8cee19d43388a1f0972067201ac0e300be19dc33880f906e6068c0ef402b899a00ac6c485bf006a03f46af80850dce082407d8367034900d601584cd0c6a36242df803d006a38542be8c2700f900d601584cd1b12079460d81a305320692016cbe51a622cb2015c02b0346310c44f8c38805700b4015803d0a1500ae01a802b0f7a2b3c74c402b805a1334054829d18720a6c01e80351c06012c61c8c4303ca1e6c2be89810ed200ac409404b805a0c3401ec4b3000100b6016800103ca13344c780cb006a00f2016c4cd131e00b418684cd25f603ec14e80a8805b00d4266898f005a00040f280cb007b0ec400c402d806a13340f2857d0762357c0ce83931886263c4c08df50b26019c09b8da4805715f45de82211aad009e33d835d1765008e2e084cb0151007e25980cb000a007c1cc8b92803f12cc065848d000a007c4d88583035e16cc1f48755134214ec3598433011e008c08a87db18721bfc4ca40238a4a363c4eb82150436174c4aa401f891a007c08f860908ea1d5429c84b3019612342c1806f07d5007e00f84b3019612340028b2f0b0601bc57783eb02262ad43a08cad0e2e16fc17f8301042a1f6c2e9875f19622bdc6dd8006803f12cc065848d000a048c0658b210b0601bc63381ae8033057c011865b003e141426586771b7e00ac002801907a630bc16b8129004e161419c826101aa40246fd8caf03b1009e1e98c2f004d008e00f85050cee00ac2f08019005a17841e9833b222a008a016c2b10bc100ae32a8659097500661e9801f0a0a132c33d8dbf000a006419d911520c2008c32d8027825240243ed81d91456146a011c01f0a0a19ec83084cb1b7e001409480df0fb607643f78a2b0af217248cd4019803e141426586770cf636fc35880e900460c84087803d005604e435880190cb62fa40139061095e40240f387990439009e358801907a60b5c19c80c3004d008e015801f1b7e1ac4282801d099619ec002802301a60f1c660802d0cb61f44804402d87a6184406f8ecb00ad008e0158139003e36fc35880190a0a132c33d83d3067241840118cc1005a00f63e880de805b196c5f4873d12ae029c0f340238cf641840158139003202fc0e480ad064e008c32d855506e238ec70288268047418400c802d009a12bc153401f87a6001427c803d004612ec2f086590e3e116c8a880df01c60a0400f87d0807b0f4c09e802b0571008e32d83d30046057c390871f0b0a1ac45f49009095e255c3f7822121ed009e05680628047195432d84f907a600140af871f08b603ec1448d77003f45444a1819a800b042c25980cb003e00f40af8027007a042c01184b3000a1c7c0168019071a012c322866f04561be469381532499012e085802309661c7c00c802d0e42009c01e80050cb616142aa822f104d009e01e801f0046042c25980cb02be012c013871e809731e401184e109be035c075803d003e042c27e84b3019600140af87210e3e00b4015801922a203240cc804b009b039c115846a8097042c01184b3003e00f4065815f0e3e4544390804d000a196c2c29009045a018201ec02309be138408584b3144600f463c88a4807b042c25986e7000a012c32d922500a201ec03c803d0182005c1394061843a079a028c10b0096196c08584b30dce008c27e800500f23734804801500a220ea025c10b09661b9c00f804d004613f426f80cb000a3064030804b00f2373400a8019019210340cc81771076203c4f04061821612cc460404b809601841eb914f21fe0a147c44061a2b6442c1428f9e80973e348a982852209007e08584b3003e1b9c002804d003e3484060804a803f007c026810b09661d8c916802309fa014606481988097042c02684b30762007c76a80230ec613e427e84df09c20014322866f01ae012c17380f300a204ac0d9864512b21f54548404b8216013425983b1003e1d8c3228c3904be312c0288202803f042c01184b3009a1d8c1d8831f09fa001403080c1009601dc3649271003d01de6d486c917b5012e0608da907621d8c1d9872f009603cc173801f8c8a19bc12f8271003e03347304061821612cc0268ed50046137c27080d7009a042c01184b3245a0ec427c86450cde243405a852f0122098a026c10b004613e427e84df09660014382804d018231e403080771bb61af4050901f0b7a1a7c18380ce814301dc54c802280ef0184026810b0966008c27c84fd09be03040658645121a36f405082d70baa006403b815e814304a406586931986006490c815e80c30134060810b09661c1401184f909fa) (ReplayFast.packedGroup 6 0xbcc1808e070e2901b600e842b0b8a18c4188808d0822171c05b86491ba62a8404e8acf06620b9c3d0896f2276097409540678c9202da01fc0cf024203f2013c4cf010a009c00e866b14fa1eec3b0803f00ce07440138a7d007e19ec044801d01fa2d9c086833500d9019e266801d0cd629f4260867308a21acc04d80a316ce019c5cb40a3803a19ac0138a7d0f761d8401f81d0804f133400e866b14fa130433984510d661eec98b867b0112133c0c4810b030e060c05181230136009c26781890cf60224085820304dd028e13782f30cf60c649bb80c504fa062a036c6af0bf601b201fc0a3099a0074267803f09aa060a01fc5b309a6026c1e2833114fa133400e866b0cf6022401f84d5033e261c5d98ae0807f19ac26086610f764c5c26a819f037600fc099827d23d1028e2668285003901b68f2808c80af062c0c4823902150136046807d14fa01340aa801d0326119c2ab404d811219ec019804d00ae01b417387a1023204b403e80a3011a19a42d3830916c2439c31282fb05f20a8410183ad16b60ddc73e86b30ace342c05b40578066022408c807d0146079402b8153198d015e0198119015e023404f8155003a031c02b884701d1031e33484c68157012c2f7406d80da018a051c0bf03ba059c6da406d80da01f401985c280fb00cc03e409f8066039a044c0330ce2087c08c406d8ce2087a031c033023101460ed8ac8806702340e28033042619a470b403380da00cc00e80e5011a014403181c50b7e0984043c4110c6219a467084870f76490c2e585350b3e476c302860704b2473c17f8155042a0cb49c381ec80a30074043806d0a7e0d8401581c50c62023407280330326043c208823700a24af2043c06d016e00ac072808d0b7e021c6ca83950112060c09184a5169102262338411085e1d243b084c309b6044c224810c810f00ac186849d097a45ea036c06d003a026c0c8932480db0c24036801d0322021c2df81c5011a022406180d30ba20a8c15482590146027c0da80b6813f03942df86491c22176470a86f70ac9022603685bf013e0224154409f8b7e00740c8806d018e03943988087013e035c0b381bc811316fc036801d0322031c0f6826d01ca1cc404381c5011a00cc16a81eb01120cc419583c502d2185c32480aa811318c43348089043907ae136806d003a0644043862505f60c8468280aa818f07dc060880306960a8c1a682c50c360f3a036c01d01ca023403680d5018d01b600e808d01ca01b406180c78e620c240c98089882245da036c227003a16fc072808d038a00cc0368293032501b632482ed06124ac403683f10b0e107a036c06d0049021e2df80890176031c043920505d906462df8191072a07dc0e28631011a039401981eb032a07bc94d41eb8cd2104435c419181ca08ac1a281a90022026c9b381eb054a05fc45781911c2108ae0468283082219a401982a7011e10c429d822a85270a4c05b42a78506039456783090c850a4e2e386690e1e111a141c0e50325024601580af01220aba0c8c3430382259c4fe832c81230a9c04d8635003a02440158191016e0a4c14184d309f6119c1558e370119024615381910056024415680af00560abe09483610bb640aa048c0b7011a144404882a70322134c26f801d08ce0d8418b8261824609840ca42ad80ee0a0e057866f003a026c1e483c506924ab418681291f86403425f900708b20a0a155c09b038a0074015816f032a06940fc810a854f02dc10980af0f1a0712152c09b0795049e093811d0472023214fc65302190256073809503250a26112830084bf097c4ce423581d2048406641d1910202320d2c09b03a220141a288c4815f02bc3e8419b9d960ce48f68acb22e905d654485e51b2201ea057c4cd03ca02bc282415383ca133418689ff255602a2057c115187202bc06180eb2632054c002933e82a7079408a8c39015e03ac29340af822a0794266819b18720a7c0578109034605d405c40af83ca30e4266803d131e02bc07d80a8815f00f42668989131e07946af8729005630e41b3865b0cb2069410f80af0df237ac0a982cd046a188c1449088815f08b402785bd015d0a7e08a81e5099a066c0e0802b06e607fc174829f09d90a860ae821b02790a7e04d8c8a81530dd405480eb053a1c1a14dd063027e42e214ac21304420712142c4db09aa044a141c2b3081901661e9805881970f64065428187ba032a13fc3e3019501be03780ca84ef0f5c065427387ca032a138c3d5019500be015802e84c7001432742618c5e34ba12fc51d10e108d6310823484af0e5494d42378a2218fc3338447082211943c78b4d0d323462117c5af19e22f3a115ca7d08a108961798104843b47a40c3402d8afa00b20dcc57d0371084e2be8bbc842315f410840378afa00da106c57d12a508262be8a56840715f470f41fb8afa266a0f9c57d19ad07c62be8bee83df15f471841e78afa32aa0f1c57d1c69077e2be887a83b315f442041cd8afa277a0e4c57d120506ce2be88dc836315f441841af8afa2f420cfc57d185506562be8c7a832715f45c8418b8afa2aa20c4c57d163d061e2be8c10830715f464341778afa236a0b7c57d146105b62be89e882c315f4580415f8afa2bc20aec57d1659055e2be8b6e827b15f455941338afa2b12095c57d1529049e2be8ad4824b)))) (q (q (ReplayFast.packedGroup 6 0x199c00780af02a6028c727400980260022013c01102a6077c6984021802204f41048bd28023019c0138021002200cc01680fc804f0084008803303c6054c137829501ca009c016c11f0171009e0dc8093032900860078011005600cc0a98d31005a078c0104011801e054c0088063009a027c0e480af0096086c182846f0cc201fc0dc40118022049c00780af020a054c02d813d12c604ca008c1e314fa054c01b400f8022054c0468669001e057403980ac801f019c0468027001e004433480df02c2076431781530982198426386df025604b40d7400f82a600440138061038a18bc04686690982198403680430b92003a021c6df0239003e317866909821984090830508a2151c307807d066a0cdc07785410c02045c17a8bff0c0e010c2cf837b0896003c372870903ea17f43e081630d9d01f631787c90bfa1502036c08d019a033c1e0801c80c302343348011025a01b42e48061022603a2036c0270c5e023409682d10f2e054c3d085ec804f009c0468669002204345b380a5032a079c036812d027a0a7c1098a7d158602f42b3804b130a2e5a013c08d004e2d9c334810d03ce01b4096813d05ba00440528a7d05420a3a036cb6702a603f40e682df082e165a013c08d004e01b40a98011019e19a4039c88f017101b6036808d021e1724096815301ce19a4039406d804e02340a980110cd206bc06f812d025601fc32f818102c1009e0a98011021e18bc6269243004e037c36f8160804f054c2cb4011804e0c4403e801102a606ac087808d0cd2027c2e4806d00e70b74039406d811a01f40c388d50039009e0e28225020a01b40bc80270102217407340818c6204ac68e808c804f055c0368179020a0714013835f0325009e013831a80db071400481050cda18c40a987bb09824c5c330806d010a02040954085820a016c0e2406d838a18c40a981050cda11440fe808d00da039c12e821b237501b600480e500d901de088846c80cf06ac03380b9023e054404640678172002424688e7092a28740e580670012132c2d380b480cf007433586310012019c69880fd0492131c09e4067803a19ac004866f015e077c5b38141098249b409e400980120232017d339003900260048a7d0022021433687bb0ec2007426a8b3d03250026046802f00ce07140928091001206cc51482aa8013026c01580af003a004403b80a50142002203bc01d002207e401580a680db0714046823b0425019e0178067011a01b410984c5002201dc00e84110cda2c944fb87610b8a059a03bc01104760622036c011010a19bc602806d0312048c698406d8cde301400e8011011a021403680b714fa071428985bf0cda1144749853b02d20d4a036c01d0822004433680850b8e22ac2a3882b08a202b42fa881080cf0044017808515c209bc10a80670ace01b410985bf1dba07ca036cae101320042033cae1010a0044137866d033e00bc0468e17042a20ac359866d042616fc16f80ab01a23854043402f805e0044042806700da0834698406d80ce0074046801104ba18c4336808510560a1c3dc8a4f098207f42a387330662198402b91db0b4605dc0c3841306661bec9c182230d59019e0b0801d011a06242088011062207ec064866d14fa285c431833100ad00be0468011005e2b8411c813280af17142e38067079500be008808d010a0074036825d00ae062401780ad02b637da017c08d002209741888085099a079401782db00ee1e4c32f828b011e113203bc01d011a015c0c48411002209741888c7d23b602dc2e286491a862a8404e873122820d9c89d405780220974057801d06224da467e871b0662151c63e80b7154217148ed805680db02bc00e8011010a03240c581b100da4da4208871b0e2a00242a3876102da167c30282eb09850046008810500ee064a044c669011901de03b8089010a025404f808d003a07143348631089e086c243924305fe47542e5860905e2311a04ac08905ce0c2470580851c121144359830f015602c404a821081634d2c0588da90166030473e823f104d022616a81a90f410046042808d0cd20044085815f0c6202240d780f31a6a11442ce86b31c2e0b7c1638213015615cc2df80b701fa36540f88a5e81e7057c3188669003a104459284510a6a1acc45580b702be19bc70b82df042602ac2df8e15180a08540678c8901f9022600880f3011202443248d431452073c2934089811a00440858987003a07c499c402183e206b2008c08d010a0714318802103520b840088089016e312c30d820f1c6502260e2803303520b8c1a2868d0cd20214324808920020eec2e285d90a8e070400e832d04b2476c0914011804202340e280110c6219a404284870b3a06ac0d28bd302490086010801c82d30e5421740878b8e02da010c1c50c62023404280870b7e084c0c9841108e2026c1e484670041021e0468085032610440e286310cd2121c2e581670b8a021a0b3c09b0792119c9e140bba2da45f4242906280a3030c06080bb00a21e8a096c1ab025a054e2d4808c825b0724019862f0f7614d424087cd038a029c09080c7a422031c04641138226131a091c195024205ba089c2350219031e30382f10bfa08bc0874095812a029a062cf81213205ec80440a38436039a044c3c90bae2342036c01d0b8a01b40578389016e374c269808d0822) (q (ReplayFast.packedGroup 6 0x8b40258037002625d201bc083004100b699b802d0fa200dc0168021023e25cc0048043009a0074010802d023e0454000848d0b66095c00485bf0002000c32d851700420df41bf82150452189428a826f12da2e243e388a306d2241a026c037004200b408f8cd912e625ec1cf8009004208842bd8001091a14a43c0859d1c7d010e01b8021005a047c05787d10042010c02d804c8087252c4a28043009b04644b640438012000c0008659004218c424680930d8617144a884d30792271201bc00900060084016811f0002196c0038037008601342c087d0809b02bc01087dd04de25b40db804c8087010c016404d9c2e1fba021c05f0fa100de010811f0b6a16a401b805f042d00de00480010006196c003883b0b0236e2016c02d0b6a16a453c85b10b6616a40048021000212345c7801d10d61d643308305042a2eec01ac0090006000432d8d2502d500b6004800104b60082009c009007a0004001865b1fd604a49b58dcd03ca384a001c0030fa2000c09490088007002400980350006098c6f7866f0b0239842b3802d006e35cc000848d2536007201bc02117322f8c69d402d8012004c01a8003099e35fc32281e1072a00dc0d1880b0cde16046f7802d1b623b44103402d8012004c01a8003099e35fc32281e1072a00dc0d1802d137900d6004801303960084000848d006a010c4c184f71741010e01a801303ca2eda01ac01303ca010c2698034808745f426d801c806b138c8be401980de3bea009c0090026000400c802b096900b65a3810680330dc41ba82c324d600240098019005a0ec41ba81ff06e24a4c0008107096a48648a88776805b0dc41ba801900264a4c016922d0ec61ddc08c8e1c805b00243a6837503fe004c016402f84be459a009c0090026013401e801906e20dd416192dd03fe0ba40758199003a454427280448027013401a801301520672009c00900ea162c2b38db10032008400e8013030a00bc4b682f303aa010c4bd8009004200042468b06808700844d589a91032075a017c0090026000403a8655030a377c33d858b0086173c0cb812f18e1004e004801d06ea01d42c580010caa00d40268db1007a0dc4010802f03320a640098043038609e2009c5db09c6004c87c918904420152017c009007a0074000807507fe162c6d883710b9e04d4532911b005e04bc028402f801200bc000405189c6004c523404d801236c41b88001009a19c4191832500a201d432a858b00ae2fac257807704c9015e004800100a20dd403a83f306e206fc6a9817f007a01340c284e30ce236c400c80a90bb60684035846080a30024026803d02310136004805101860dc46d8804d1cc231b463b81bf021200f427280ba80a30024000804d1cc20fe41b883750586354c0df810902aa006417480d72716014405a818f031a190c021897280a300641b8833106ea008433d829d0342190c08a872516a901361b88dcb06e90066004837106ea0b0c1988021099e017c00c803d1b6214c40db8d7f009a05540df810903fe0ba414688a500a204542e7872514ca25b488d8769048a3bea026c37106ea0b0c02f87b28033002400c808a8043015c0108ada805f159c1ff804c804300240108ae7007a2b84000848d005d009e004848d07f2158a010c0090002255c25a80af004204a4013865b00c21864005c06f001501860048001004204a425a80af202a00244ab806f0002009c0108129096a02bc74480338012196c460901b04ee40a2013c009004204a400084b5015e4022010c00912ae000425a805703ca13344c7803325f627fc01390251b7e071c03081070ec60082030c45b0e3e1cb48a88be88067012c0048001096a13340b2865b131e07944ab805707ce454435a8a690065015e004800100ae133c02f806112ae12d40f2898f0032196c00381650b0208b40258aad1c25006600484cf004e006442f406180ae017c529800900ae14c45718009007a015c0db8ae70ade2b5a02fc0350281015e5738add13d600243348957000212342d48908809b00246d78a590cb63c640a2907c808b10340de4043801200045f488e106e900fe5b88ae08017012c747400780120004337801d007e12cc271800b0252001c15b826709b61f6a003c009001605c430a83410cee19d40948001007e12cc30e83fb03460dfc2228043268a001c961927f256e17740224007800e0dcc11983d08087108c90d8c54801719dc00581a318c247fc347400b801219dc01f86150682059400e866f000212cc27182b704d2004c0218275027e099c8a8800b000e4d1c34e400b8cee19d42ea83d101a61154005811a8087002433780010966138c15b8369000e102c2428312807f19bc338817501c500de0048303271626f2019c033006e464a019c03304e609dc7854037a342032c78c40339e0a09341298255224243fc9c6914e805b0ce40834027931e03ea010c1a100ca0a5a009c4db09aa2742008c2df1329003e10a85a91c9d00260e281530c6200249218ce1003900260138009002200fc1444009801204940a980890c62003c046801301360d1402b932509a603fa009c12d0112004c004863102a604cc5258020802706ac04686690022054c10c8121014d002600980090392003c057863102a6120422884c10f9a151c33080c70511004e03381530026043402f80b88027) (ReplayFast.packedGroup 5 0x460068010800f00240068007096600466e6807900f6402400a80bf026e0a6a006c009000203b436680f5151203e48fe900920c643dc00b814322f612cc1ff8c3122fe4ac4123911a8017000403480112172002c6188d87001a4522005c00b02e6278a008c069029629649b59008801b01a4964824f001a43da005c009000e12cc6e68018800f45ec003900926d6418c0a381491df61b3485c4007829a053c0a190b91df603d48314003800200240028957001e002c8048007067e47e432380112292000c2c5843f044243dc7a392c9034603e40248e050a1100460048001000a225c8c089830b9a25f2007c001117633a2005c009025213348a88e29180a05046f389d522ce097c25986950a021cac01d4007801200042598e290006452417385e50ba238ec0078007001603c40a081e8800700042778e2900220b6c45d80211df64b2400f8255049e03548bf90f70026000a010c6e7151201e403d8f812172005401880bf02fa037409b81a720c5007e7148efb25920954127917f21ee004c77181070aaa0ce2009c00112ae09240a0896d0912249a007c0010012001c08a84b505ce174413d800b09962fb453f82408017038c0058c05076200ba005c00912ae066c3a687fd0fdd001e000800912ae038c008800705ce12d43ed89bf0282007a003c0092292196c025915a80071aac771810680030024016800b172e0004001865b000e003c0098581170a123400e93391739003e009802d0042008c5c287d1003a19ac2638a6f006a003c5ce4023801200b40058b970b6604a40218021000212343e88a051ac60102009c0130042008c110857b005600843e885fe805716c4016800b036e2f8c3c24023805a2e62009c02d170a00b45cc8009005a002c5cb85b300420004246822104de004c4b6802b004613c2015c009005a002c5cb80010006196426984d9264a26fa011c02104861dc2009c0090af6008411080030002196c009910b0012000c09880010cb604bc814820b027e03e46d74013801215ec01082210006000432d80131eb204e483e40138012000c000865b2215002e0048003002600ac094803d004601341d880af0002196c02590190066002c12f4013801200f4011804d076202bc01680030002196c11680370096004c12f9102809b002401e80af000a00b4010804d137e012c0288947043611bc2e489ba80a3002405780010006196c015812920510136004803d015e0004001865b009a00ac2df87df0252002a026c009007a02bc0168021009601bc31d8a6e8047002400080030cb6001c7488022808700b44ba402380120004001865b000e008c01e80af005a))) (q (ReplayFast.packedGroup 4 0x16c43c2400d80120004001856700e23d1c88d824b2292225c71d85d1230213ac2a189cf22f9002e00490990006001c4ab8017001a0064005827b001e162c00a822121ee081411880490062013c0298efb1f02031406d80970d8a016200ac001000e275c21f89d32292173444b9180801f005400c800f22fe003419782bd2236092c12391491c8243da007d17f0036001c0018625001e262c06c4019801236c400140158012000c6d88001005208f400682fb002a426400b8007001e0cac19786d104d60bb48fe8024801b426400680178012000400380031cc247dc007802707fe09ec77d8039002242e407080590d764c24009914918f2056409d8f808027002400191f71cc20ffc77d85892592093c4ad820121ed00460048001000647dc73083ff1df616240028c311b0e4524964824f1a3643da006c001000e1f9c7114003800645ec008800d22d90046008801316da3bea009c011000645ec13f927322cd004600480031ca9003614082711df618648b34003896a001c001400b801e001e003800b1df5001e00690b9000e45ec0a3814d20c6040480440078012004400381a3001a1b241ff8e6100260a6c8048047113e454409491fd0206331c061926115da011400e40138002001c0d1800d2172040408490090332031401f81d313d9) (q (ReplayFast.packedGroup 2 0x88400a800523ee272c24691910039003e8bf8001001a43dc1288253048e452477d88912235003600c80090016000c003800d1cc231b48fb8c771eb208b401383ff22da04246a5801106f23bec0099063201242e401c91491da203dc07082912236016402e9142801b003410a8009000645fc2c580151c4e) (ReplayFast.packedGroup 0 0x18001060d000e00480070006002c0aa800d21ee003c2c4858b12ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35853 : (runProg 6 (evenMask 217) (s35853,get4 s35853 0) p35853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h43 h46 h56 h64 h76 h84 h90 h91 h94 h104 h106 h107 h109 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35853 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4043 u76 76),Z7126,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4953 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1865 u104 104),(R Z5590 u109 109),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2943 57),(R (R Z6476 u40 40) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4340 u27 27) u91 91) u109 109),Z7288,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1080,(R Z5227 u109 109),Z1080,Z1080⟩,⟨(R u43 Z2202 43),Z5732,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3228,Z6734,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z415 65),(R Z4648 u109 109),Z7542,(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5950,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3512,(R Z6846 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4811 u27 27) u76 76) u91 91),(R (R (R Z7762 u28 28) u40 40) u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R (R Z5452 u27 27) u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6216 u40 40) u104 104),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3782,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4195 u27 27) u91 91),Z7156,(R u65 Z27 65)⟩,⟨(R u20 Z879 20),(R Z4983 u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1919 u109 109),(R Z5627 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2960 121),(R Z6544 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z288,Z4372,Z7400,Z288⟩,⟨(R Z1123 u94 94),(R Z5260 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u43 Z2252 43),(R (R Z5766 u106 106) u109 109),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3263,Z6762,Z3263,Z3263⟩⟩,⟨⟨Z459,Z4730,(R (R Z7607 u40 40) u104 104),Z459⟩,⟨Z1484,(R Z5372 u90 90),Z1484,Z1484⟩,⟨Z2581,Z6024,Z2581,Z2581⟩,⟨Z3589,Z6887,Z3589,Z3589⟩⟩,⟨⟨(R Z704 u94 94),(R Z4848 u76 76),(R (R Z7825 u40 40) u104 104),(R Z704 u94 94)⟩,⟨Z1735,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1735,Z1735⟩,⟨Z2741,Z6272,Z2741,Z2741⟩,⟨Z3832,Z7031,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4264 u90 90),Z7203,(R u1 Z44 1)⟩,⟨(R Z969 u91 91),(R Z5030 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1974 u104 104),(R Z5659 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R (R Z6610 u40 40) u104 104),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4442,(R (R Z7463 u40 40) u104 104),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5292,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2313,(R (R Z5824 u109 109) u117 117),Z2313,Z2313⟩,⟨Z3372,Z6798,Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z4771 u76 76),(R Z7646 u28 28),Z548⟩,⟨(R Z1579 u27 27),(R Z5402 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2619,(R (R Z6084 u40 40) u104 104),Z2619,Z2619⟩,⟨Z3653,Z6923,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4876 u76 76) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u43 Z1779 43),(R (R (R Z5499 u27 27) u91 91) u117 117),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u126 Z2818 126),Z6336,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3876,Z7056,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4307 u90 90),(R Z7249 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,(R Z5202 u90 90),Z1041,Z1041⟩,⟨(R Z2024 u104 104),(R Z5689 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3120 u128 128),(R (R Z6688 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4562 u106 106),(R Z7502 u28 28),(R u7 Z339 7)⟩,⟨Z1210,(R (R (R Z5320 u27 27) u90 90) u91 91),Z1210,Z1210⟩,⟨Z2437,Z5855,Z2437,Z2437⟩,⟨Z3443,Z6818,Z3443,Z3443⟩⟩,⟨⟨Z623,(R (R Z4792 u76 76) u90 90),Z7732,Z623⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5430 u27 27) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2663,Z6148,Z2663,Z2663⟩,⟨Z3733,Z6957,Z3733,Z3733⟩⟩,⟨⟨Z798,Z4926,Z798,Z798⟩,⟨Z1832,(R (R Z5543 u106 106) u109 109),Z1832,Z1832⟩,⟨(R (R Z2875 u117 117) u120 120),Z6408,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨(R (R (R Z3990 u27 27) u76 76) u91 91),Z7088,(R (R (R Z3990 u27 27) u76 76) u91 91),(R (R (R Z3990 u27 27) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u90 90),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4959 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1870 u104 104),Z5597,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2947 57),(R Z6493 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4346 u27 27) u91 91),Z7295,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1099,Z5236,Z1099,Z1099⟩,⟨(R u43 Z2210 43),Z5738,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3232 u64 64),(R (R Z6743 u40 40) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4668,(R (R Z7557 u40 40) u104 104),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5355 u90 90) u109 109),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5972,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3524,Z6863,Z3524,Z3524⟩⟩,⟨⟨Z682,(R Z4825 u76 76),(R Z7767 u28 28),Z682⟩,⟨(R u65 Z1695 65),(R (R Z5457 u27 27) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2700,Z6232,Z2700,Z2700⟩,⟨Z3789,(R (R Z7011 u40 40) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4227,(R (R Z7165 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z909,(R Z4992 u106 106),Z909,Z909⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5634 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z293,Z4396,Z7412,Z293⟩,⟨(R Z1128 u94 94),Z5266,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2257,(R Z5774 u106 106),Z2257,Z2257⟩,⟨Z3321,Z6779,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4739 u76 76),Z7615,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1495 u94 94),(R (R Z5377 u90 90) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2586,Z6036,Z2586,Z2586⟩,⟨Z3596,Z6895,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),(R Z4853 u76 76),(R (R Z7834 u40 40) u104 104),(R u7 Z713 7)⟩,⟨Z1750,(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),Z1750,Z1750⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6288,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3858,Z7040,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4275 u90 90) u106 106),Z7211,(R u65 Z64 65)⟩,⟨(R u20 Z976 20),Z5041,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),(R Z5665 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),Z6632,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4467,(R (R Z7479 u40 40) u104 104),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5301,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2320 u46 46),(R Z5831 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3378,Z6802,Z3378,Z3378⟩⟩,⟨⟨Z555,(R (R Z4776 u76 76) u109 109),(R (R (R Z7692 u28 28) u40 40) u104 104),Z555⟩,⟨Z1589,(R Z5410 u90 90),Z1589,Z1589⟩,⟨Z2632,Z6107,Z2632,Z2632⟩,⟨Z3671,Z6929,Z3671,Z3671⟩⟩,⟨⟨Z754,(R (R Z4882 u76 76) u109 109),Z754,Z754⟩,⟨(R Z1813 u107 107),(R (R (R Z5505 u27 27) u91 91) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2827 56),Z6356,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3880,Z7068,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4315 u27 27) u91 91),(R Z7255 u28 28),Z141⟩,⟨Z1049,(R Z5207 u90 90),Z1049,Z1049⟩,⟨(R u57 Z2100 57),Z5696,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6713,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4575 u106 106) u117 117),Z7514,(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5325 u27 27) u90 90) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2451 u109 109),(R Z5864 u117 117),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3451,(R Z6829 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z631,(R (R Z4797 u76 76) u90 90),(R Z7745 u28 28),Z631⟩,⟨Z1638,(R (R (R Z5435 u27 27) u91 91) u109 109),Z1638,Z1638⟩,⟨(R u56 Z2667 56),Z6168,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3739,Z6973,Z3739,Z3739⟩⟩,⟨⟨(R Z805 u76 76),Z4935,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1839 u40 40),(R Z5561 u109 109),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6424,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨(R Z4000 u76 76),Z7092,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4082 u106 106),(R Z7136 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4965 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z5606,Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z6508,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z262,(R (R (R Z4353 u27 27) u91 91) u117 117),Z7316,Z262⟩,⟨Z1103,Z5242,Z1103,Z1103⟩,⟨(R u43 Z2244 43),(R Z5743 u117 117),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3254,Z6749,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),Z4688,(R Z7578 u28 28),(R u65 Z431 65)⟩,⟨Z1447,(R (R Z5359 u90 90) u117 117),Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z5988,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z6867,Z3531,Z3531⟩⟩,⟨⟨Z689,(R (R Z4830 u76 76) u109 109),(R (R Z7809 u40 40) u104 104),Z689⟩,⟨(R u65 Z1703 65),(R (R Z5462 u27 27) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6248,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3806,Z7020,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,Z4245,Z7169,Z35⟩,⟨(R (R Z914 u84 84) u90 90),Z5010,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5645,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z297,Z4413,(R (R Z7439 u40 40) u104 104),Z297⟩,⟨(R u7 Z1139 7),(R (R Z5273 u106 106) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2262,(R Z5782 u106 106),Z2262,Z2262⟩,⟨Z3325,Z6786,Z3325,Z3325⟩⟩,⟨⟨Z493,(R Z4744 u76 76),Z7627,Z493⟩,⟨Z1553,(R (R Z5390 u90 90) u109 109),Z1553,Z1553⟩,⟨Z2596,Z6052,Z2596,Z2596⟩,⟨Z3614,Z6905,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z722 7),(R Z4858 u76 76),(R (R Z7846 u40 40) u104 104),(R u7 Z722 7)⟩,⟨(R Z1759 u106 106),(R (R Z5489 u27 27) u91 91),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6304,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3862,Z7047,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4286 u90 90),Z7220,(R u65 Z68 65)⟩,⟨(R u20 Z983 20),Z5056,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1996 7),(R Z5670 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6652,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4494,Z7484,(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5308 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2396 u106 106) u109 109),Z5838,(R (R Z2396 u106 106) u109 109),(R (R Z2396 u106 106) u109 109)⟩,⟨Z3386,Z6807,Z3386,Z3386⟩⟩,⟨⟨Z564,(R (R Z4780 u76 76) u117 117),Z7708,Z564⟩,⟨(R Z1601 u91 91),(R (R Z5418 u27 27) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2645,Z6116,Z2645,Z2645⟩,⟨Z3708,Z6934,Z3708,Z3708⟩⟩,⟨⟨Z774,(R Z4888 u76 76),Z774,Z774⟩,⟨(R Z1817 u107 107),Z5519,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2837,Z6372,Z2837,Z2837⟩,⟨Z3884,Z7075,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4322 u27 27) u91 91),Z7274,Z163⟩,⟨Z1070,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1070,Z1070⟩,⟨(R Z2157 u46 46),(R Z5704 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6719,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4584 u106 106),Z7521,(R u71 Z368 71)⟩,⟨Z1235,(R Z5338 u90 90),Z1235,Z1235⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5878,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3469,Z6837,Z3469,Z3469⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4801 u27 27) u76 76) u91 91),(R Z7751 u28 28),(R Z650 u109 109)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5442 u27 27) u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u56 Z2672 56),Z6184,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3759,Z6978,Z3759,Z3759⟩⟩,⟨⟨(R Z810 u76 76),(R Z4941 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1848,Z5571,Z1848,Z1848⟩,⟨(R u57 Z2933 57),Z6444,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z4012 u76 76) u106 106),Z7103,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,Z7150,(R u65 Z23 65)⟩,⟨Z869,(R Z4975 u117 117),Z869,Z869⟩,⟨Z1894,(R Z5615 u106 106),Z1894,Z1894⟩,⟨(R u121 Z2956 121),Z6524,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R (R Z4362 u27 27) u91 91),(R (R (R Z7357 u28 28) u40 40) u104 104),Z269⟩,⟨Z1114,(R Z5250 u109 109),Z1114,Z1114⟩,⟨(R u43 Z2248 43),Z5752,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3258 u128 128),(R Z6754 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z450,(R Z4714 u117 117),Z7586,Z450⟩,⟨(R Z1469 u30 30),(R Z5366 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2548 121),Z6008,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,(R (R Z6876 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4839 u76 76) u106 106),Z7815,(R Z699 u94 94)⟩,⟨Z1723,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1723,Z1723⟩,⟨Z2731,Z6264,Z2731,Z2731⟩,⟨Z3828,Z7025,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4255 u27 27) u90 90) u91 91),(R Z7192 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5017 u106 106) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1969,Z5652,Z1969,Z1969⟩,⟨(R u57 Z3019 57),(R (R Z6584 u40 40) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4427,(R (R (R Z7448 u28 28) u40 40) u104 104),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5287 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5817 u109 109),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3351,Z6793,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4749 u76 76),(R Z7633 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1568,(R (R Z5395 u90 90) u109 109),Z1568,Z1568⟩,⟨Z2610,Z6068,Z2610,Z2610⟩,⟨Z3620,Z6918,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4863 u76 76) u106 106),Z7852,(R u71 Z739 71)⟩,⟨(R Z1763 u106 106),(R (R Z5494 u27 27) u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2790 62),Z6320,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3868,Z7052,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4294 u90 90),Z7234,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5197 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R (R Z5683 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3107,Z6672,Z3107,Z3107⟩⟩,⟨⟨Z334,(R Z4540 u117 117),(R (R Z7496 u40 40) u104 104),Z334⟩,⟨(R u20 Z1193 20),(R (R (R Z5315 u27 27) u90 90) u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2407 43),Z5846,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3425,(R (R Z6813 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z606,(R (R Z4787 u76 76) u90 90),(R (R Z7723 u40 40) u104 104),Z606⟩,⟨(R Z1605 u91 91),(R (R Z5424 u27 27) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2658,(R Z6132 u28 28),Z2658,Z2658⟩,⟨Z3715,Z6942,Z3715,Z3715⟩⟩,⟨⟨Z781,(R Z4897 u76 76),Z781,Z781⟩,⟨Z1822,Z5527,Z1822,Z1822⟩,⟨Z2869,Z6387,Z2869,Z2869⟩,⟨(R Z3975 u76 76),Z7080,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4331 u27 27) u91 91) u106 106),(R (R Z7283 u40 40) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1075 u117 117),(R (R (R Z5218 u27 27) u91 91) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2162 u46 46),(R (R Z5713 u106 106) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3204 126),Z6727,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4635 u109 109) u117 117),(R Z7528 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z5344 u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2481,Z5910,Z2481,Z2481⟩,⟨Z3500,(R Z6842 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z654,(R (R (R Z4806 u27 27) u76 76) u91 91),(R Z7756 u28 28),Z654⟩,⟨(R u1 Z1663 1),(R (R Z5447 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2678 56),Z6200,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3775,(R Z6982 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z825 1),(R Z4947 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1858,Z5580,Z1858,Z1858⟩,⟨(R u57 Z2939 57),Z6460,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4024 u76 76),Z7114,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4046 u76 76),(R Z7128 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z4954 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1866 u104 104),Z5591,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2944 57),Z6484,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4342 u27 27) u91 91),Z7289,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5229,Z1082,Z1082⟩,⟨(R u43 Z2204 43),Z5733,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3229,Z6735,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z418 65),Z4665,Z7544,(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R Z5351 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2503 u128 128),Z5960,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3515,(R Z6847 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4812 u27 27) u76 76) u91 91),(R Z7763 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5453 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6220,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3783,(R Z6998 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4196 u27 27) u91 91),(R (R Z7158 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z881,(R Z4987 u117 117),Z881,Z881⟩,⟨(R Z1920 u117 117),(R (R Z5628 u109 109) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6548 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z290,Z4379,(R Z7401 u28 28),Z290⟩,⟨(R Z1124 u94 94),Z5261,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2253,(R Z5768 u106 106),Z2253,Z2253⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩,⟨⟨Z460,(R Z4734 u76 76),Z7608,Z460⟩,⟨Z1485,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1485,Z1485⟩,⟨Z2582,Z6028,Z2582,Z2582⟩,⟨Z3591,Z6888,Z3591,Z3591⟩⟩,⟨⟨Z705,(R (R Z4849 u76 76) u106 106),Z7827,Z705⟩,⟨Z1739,(R (R (R Z5481 u27 27) u91 91) u109 109),Z1739,Z1739⟩,⟨Z2743,(R (R Z6276 u40 40) u104 104),Z2743,Z2743⟩,⟨Z3833,Z7035,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4266 u90 90),Z7204,(R u1 Z45 1)⟩,⟨(R u20 Z971 20),(R Z5031 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨(R u57 (R u43 Z3032 43) 57),(R (R Z6612 u40 40) u104 104),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4443,Z7466,(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5294 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2316 u46 46),(R Z5827 u109 109),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3373,Z6799,Z3373,Z3373⟩⟩,⟨⟨Z550,(R Z4772 u76 76),(R (R (R Z7647 u28 28) u40 40) u104 104),Z550⟩,⟨Z1582,(R (R Z5404 u90 90) u117 117),Z1582,Z1582⟩,⟨Z2620,Z6092,Z2620,Z2620⟩,⟨Z3656,Z6926,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4877 u76 76) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R (R Z5501 u27 27) u91 91),Z1788,Z1788⟩,⟨(R (R Z2821 u117 117) u120 120),Z6340,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3877,(R Z7058 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4310 u90 90),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5203 u90 90),Z1044,Z1044⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5691,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R Z3123 u128 128),Z6692,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4564 u106 106),Z7508,(R u7 Z340 7)⟩,⟨Z1222,(R (R (R Z5321 u27 27) u90 90) u91 91),Z1222,Z1222⟩,⟨(R (R Z2448 u107 107) u109 109),Z5856,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3445,(R Z6819 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z625,(R (R Z4793 u76 76) u90 90),(R (R (R Z7736 u28 28) u40 40) u104 104),Z625⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5431 u27 27) u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2664,(R (R Z6151 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3735,Z6965,Z3735,Z3735⟩⟩,⟨⟨Z799,(R Z4927 u106 106),Z799,Z799⟩,⟨Z1833,(R (R Z5547 u106 106) u117 117),Z1833,Z1833⟩,⟨(R Z2876 u120 120),(R Z6412 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨(R (R (R Z3992 u27 27) u76 76) u91 91),Z7089,(R (R (R Z3992 u27 27) u76 76) u91 91),(R (R (R Z3992 u27 27) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4062 u27 27) u91 91),(R Z7133 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4961 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5600 u109 109),Z1871,Z1871⟩,⟨(R u57 Z2948 57),(R Z6495 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4350 u27 27) u91 91),(R Z7297 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5239 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u43 Z2212 43),(R Z5739 u117 117),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3233 u64 64),Z6744,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4671,(R (R Z7559 u40 40) u104 104),(R u65 Z427 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5356 u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2507,Z5976,Z2507,Z2507⟩,⟨Z3527,(R (R Z6864 u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨Z683,(R Z4826 u76 76),(R Z7768 u28 28),Z683⟩,⟨(R u65 Z1698 65),(R (R Z5458 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2706,Z6236,Z2706,Z2706⟩,⟨Z3801,Z7016,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4231,(R (R Z7166 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5002 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,Z5636,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6554 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,Z4399,Z7416,Z294⟩,⟨Z1129,(R (R Z5269 u106 106) u109 109),Z1129,Z1129⟩,⟨Z2258,(R Z5777 u106 106),Z2258,Z2258⟩,⟨Z3322,Z6780,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4740 u76 76),Z7616,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1496 u94 94),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2589,Z6040,Z2589,Z2589⟩,⟨Z3609,(R (R Z6896 u40 40) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),(R Z4854 u76 76),(R (R Z7843 u40 40) u104 104),(R u7 Z716 7)⟩,⟨Z1751,(R (R (R Z5486 u27 27) u91 91) u109 109),Z1751,Z1751⟩,⟨(R u62 Z2777 62),Z6292,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3859,Z7041,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4276 u90 90) u106 106),Z7213,(R u65 Z65 65)⟩,⟨(R u20 Z977 20),(R Z5047 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1992 7),(R Z5666 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R (R Z6636 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z4474 u106 106),(R (R Z7480 u40 40) u104 104),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5302,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2388 126),(R (R Z5833 u109 109) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z6804,Z3382,Z3382⟩⟩,⟨⟨Z557,(R Z4777 u76 76),(R Z7695 u28 28),Z557⟩,⟨Z1594,(R (R Z5413 u90 90) u117 117),Z1594,Z1594⟩,⟨Z2634,Z6108,Z2634,Z2634⟩,⟨Z3675,Z6931,Z3675,Z3675⟩⟩,⟨⟨Z758,(R Z4883 u76 76),Z758,Z758⟩,⟨Z1814,(R (R Z5508 u27 27) u91 91),Z1814,Z1814⟩,⟨(R u56 Z2828 56),Z6360,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3881,Z7069,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4316 u27 27) u91 91),(R (R Z7267 u40 40) u104 104),(R u20 Z158 20)⟩,⟨Z1051,(R (R Z5210 u27 27) u91 91),Z1051,Z1051⟩,⟨(R u57 Z2102 57),Z5697,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6715,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4581 u106 106),Z7515,(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5326 u27 27) u90 90) u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2452 u107 107),(R Z5865 u117 117),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3454,Z6832,Z3454,Z3454⟩⟩,⟨⟨Z646,(R (R Z4798 u76 76) u90 90),(R Z7747 u28 28),Z646⟩,⟨Z1640,(R (R Z5436 u27 27) u91 91),Z1640,Z1640⟩,⟨Z2668,Z6172,Z2668,Z2668⟩,⟨Z3741,Z6975,Z3741,Z3741⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4937 u27 27) u90 90) u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1844 u40 40),(R (R Z5562 u109 109) u117 117),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6428,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨(R Z4002 u76 76),Z7093,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u106 106),Z7146,(R u65 Z20 65)⟩,⟨Z859,Z4966,Z859,Z859⟩,⟨Z1885,Z5607,Z1885,Z1885⟩,⟨(R u121 Z2953 121),Z6512,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z265,(R (R (R Z4354 u27 27) u91 91) u117 117),Z7332,Z265⟩,⟨Z1105,(R Z5243 u117 117),Z1105,Z1105⟩,⟨(R u43 Z2245 43),Z5746,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3255,Z6750,Z3255,Z3255⟩⟩,⟨⟨Z436,Z4691,Z7581,Z436⟩,⟨Z1459,(R Z5362 u90 90),Z1459,Z1459⟩,⟨(R u121 Z2535 121),(R Z5992 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,Z6868,Z3534,Z3534⟩⟩,⟨⟨Z691,(R Z4832 u76 76),(R (R Z7810 u40 40) u104 104),Z691⟩,⟨(R u65 Z1704 65),(R (R Z5463 u27 27) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6252,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3809,(R (R Z7022 u40 40) u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,Z7188,(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R (R Z5013 u106 106) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5646,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6572,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z298,Z4416,Z7440,Z298⟩,⟨(R u7 Z1141 7),(R Z5275 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2285,(R (R Z5784 u106 106) u117 117),Z2285,Z2285⟩,⟨Z3335,(R (R Z6788 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z514 u27 27),(R Z4745 u76 76),Z7630,(R Z514 u27 27)⟩,⟨Z1555,(R (R Z5391 u90 90) u109 109),Z1555,Z1555⟩,⟨Z2602,Z6056,Z2602,Z2602⟩,⟨Z3615,Z6906,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4860 u76 76) u106 106) u109 109),(R (R Z7847 u40 40) u104 104),(R u7 Z725 7)⟩,⟨(R Z1760 u106 106),(R (R (R Z5490 u27 27) u91 91) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6308,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3863,Z7049,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4288 u90 90),(R (R Z7222 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R u20 Z986 20),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1997 7),(R Z5671 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6653 u40 40) u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4498 u117 117),Z7490,(R u71 Z331 71)⟩,⟨Z1177,(R Z5309 u117 117),Z1177,Z1177⟩,⟨Z2401,(R Z5839 u117 117),Z2401,Z2401⟩,⟨Z3388,(R Z6808 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z572 u28 28),(R Z4782 u76 76),(R (R Z7713 u40 40) u104 104),(R Z572 u28 28)⟩,⟨(R Z1602 u91 91),(R (R Z5419 u27 27) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2646,Z6120,Z2646,Z2646⟩,⟨Z3710,(R Z6936 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z777,(R Z4889 u76 76),Z777,Z777⟩,⟨Z1818,Z5520,Z1818,Z1818⟩,⟨Z2839,Z6376,Z2839,Z2839⟩,⟨Z3885,Z7076,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4327 u27 27) u91 91),Z7276,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R (R Z5215 u27 27) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2159 u46 46),(R (R Z5709 u106 106) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6720,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4586 u106 106),(R Z7522 u28 28),(R Z386 u104 104)⟩,⟨(R u57 Z1242 57),(R Z5340 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5886,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3470,Z6838,Z3470,Z3470⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4802 u27 27) u76 76) u91 91),(R Z7752 u28 28),(R Z651 u109 109)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5443 u27 27) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6188,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3760,Z6979,Z3760,Z3760⟩⟩,⟨⟨Z811,(R (R Z4942 u90 90) u106 106),Z811,Z811⟩,⟨Z1852,Z5572,Z1852,Z1852⟩,⟨(R u57 Z2935 57),Z6448,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4019 u76 76) u109 109),Z7104,(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4190 u90 90),(R (R Z7153 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z875 20),Z4977,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1895,(R Z5616 u106 106),Z1895,Z1895⟩,⟨(R u121 Z2957 121),Z6528,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R (R Z4363 u27 27) u91 91),(R (R Z7372 u40 40) u104 104),Z270⟩,⟨Z1115,(R Z5254 u117 117),Z1115,Z1115⟩,⟨(R u43 Z2249 43),(R (R Z5761 u106 106) u109 109),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3259 u128 128),(R (R Z6759 u40 40) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z452,(R Z4716 u117 117),(R (R (R Z7592 u28 28) u40 40) u104 104),Z452⟩,⟨(R Z1470 u30 30),(R Z5368 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2556 u117 117),(R (R Z6012 u40 40) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3568,Z6878,Z3568,Z3568⟩⟩,⟨⟨(R Z701 u94 94),(R Z4842 u76 76),Z7817,(R Z701 u94 94)⟩,⟨Z1724,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1724,Z1724⟩,⟨Z2735,Z6268,Z2735,Z2735⟩,⟨Z3829,Z7026,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4256 u27 27) u90 90) u91 91),Z7198,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5019 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1971 u104 104),Z5656,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3020 57),Z6588,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4430 u106 106),(R Z7451 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5818 u109 109),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3352,Z6794,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4750 u76 76),Z7637,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1574 u27 27),(R (R Z5396 u90 90) u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2611,Z6072,Z2611,Z2611⟩,⟨Z3633,Z6919,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u106 106),(R (R (R Z5495 u27 27) u91 91) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 Z2792 62),Z6324,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3873,Z7053,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4299 u90 90) u117 117),(R Z7238 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,(R (R Z5198 u90 90) u106 106),Z1027,Z1027⟩,⟨(R u71 Z2021 71),(R Z5685 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3117,(R (R Z6676 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),Z4545,Z7497,(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z5316 u27 27) u90 90) u91 91),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u43 Z2413 43),(R Z5848 u117 117),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3427,Z6814,Z3427,Z3427⟩⟩,⟨⟨Z609,(R (R Z4788 u76 76) u90 90),(R (R Z7725 u40 40) u104 104),Z609⟩,⟨Z1606,(R (R Z5426 u27 27) u91 91),Z1606,Z1606⟩,⟨Z2660,Z6136,Z2660,Z2660⟩,⟨Z3718,(R Z6949 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z787,(R Z4921 u90 90),Z787,Z787⟩,⟨Z1826,(R Z5534 u109 109),Z1826,Z1826⟩,⟨(R (R Z2872 u117 117) u120 120),Z6392,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨(R Z3976 u76 76),Z7082,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4332 u27 27) u91 91) u106 106),(R (R Z7284 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1076,(R (R Z5220 u27 27) u91 91),Z1076,Z1076⟩,⟨(R u43 Z2194 43),(R Z5715 u106 106),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3207 126),Z6731,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4643 u109 109),(R Z7529 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5345 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2484,Z5918,Z2484,Z2484⟩,⟨Z3501,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z657,(R (R (R Z4807 u27 27) u76 76) u91 91),(R (R (R Z7759 u28 28) u40 40) u104 104),Z657⟩,⟨(R u1 Z1666 1),(R (R Z5448 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6204,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3776,Z6986,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z827 1),(R Z4950 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1859,(R Z5583 u117 117),Z1859,Z1859⟩,⟨(R u57 Z2940 57),Z6464,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4026 u76 76),(R Z7118 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4058 u90 90),(R Z7130 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1867 u104 104),Z5592,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2945 57),Z6488,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4343 u27 27) u91 91),Z7293,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5233,Z1088,Z1088⟩,⟨(R u43 Z2207 43),(R Z5734 u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3230,Z6737,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z421 65),Z4666,(R (R Z7547 u40 40) u104 104),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5352 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5964,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3519,(R (R Z6858 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z679,(R (R Z4818 u76 76) u109 109),(R Z7765 u28 28),Z679⟩,⟨(R u65 Z1692 65),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,Z6224,Z2694,Z2694⟩,⟨Z3786,Z7003,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4206,Z7159,(R u65 Z29 65)⟩,⟨Z882,Z4989,Z882,Z882⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5630 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z291,(R Z4384 u106 106),Z7407,Z291⟩,⟨(R Z1126 u94 94),Z5262,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2254,(R (R Z5770 u106 106) u117 117),Z2254,Z2254⟩,⟨Z3319,Z6768,Z3319,Z3319⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4736 u27 27) u76 76) u91 91),(R (R Z7613 u40 40) u104 104),(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,(R (R Z5375 u90 90) u106 106),Z1487,Z1487⟩,⟨Z2584,Z6031,Z2584,Z2584⟩,⟨Z3593,Z6889,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4851 u76 76) u109 109),Z7830,(R u7 Z707 7)⟩,⟨Z1741,(R (R (R Z5482 u27 27) u91 91) u109 109),Z1741,Z1741⟩,⟨Z2744,Z6280,Z2744,Z2744⟩,⟨Z3837,Z7038,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4271 u90 90),(R Z7205 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z973 20),(R Z5034 u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1976 u104 104),Z5662,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3045 121),Z6616,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4447,(R (R Z7469 u40 40) u104 104),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5296,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2318 u46 46),(R (R Z5828 u109 109) u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3375,Z6800,Z3375,Z3375⟩⟩,⟨⟨Z551,(R Z4773 u76 76),(R Z7689 u28 28),Z551⟩,⟨Z1583,(R Z5406 u90 90),Z1583,Z1583⟩,⟨Z2623,Z6100,Z2623,Z2623⟩,⟨Z3663,(R (R Z6927 u40 40) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R (R Z5502 u27 27) u91 91),Z1797,Z1797⟩,⟨Z2825,Z6348,Z2825,Z2825⟩,⟨Z3878,(R (R Z7063 u40 40) u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4311 u90 90),(R Z7253 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z5204 u90 90) u117 117),Z1046,Z1046⟩,⟨(R u57 Z2089 57),Z5692,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3124,Z6708,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z342 7),(R Z4566 u106 106),Z7510,(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5322 u27 27) u90 90) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5858 u117 117),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3446,Z6822,Z3446,Z3446⟩⟩,⟨⟨Z626,(R (R Z4794 u76 76) u90 90),(R Z7738 u28 28),Z626⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5432 u27 27) u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R (R Z6152 u40 40) u104 104),Z2665,Z2665⟩,⟨Z3737,Z6968,Z3737,Z3737⟩⟩,⟨⟨Z800,(R Z4929 u109 109),Z800,Z800⟩,⟨Z1834,(R Z5549 u106 106),Z1834,Z1834⟩,⟨(R Z2877 u117 117),Z6416,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R Z3995 u76 76),(R (R Z7090 u40 40) u104 104),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4063 u27 27) u91 91),(R Z7134 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z5602,Z1876,Z1876⟩,⟨(R u121 Z2949 121),Z6500,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4351 u27 27) u91 91),(R (R Z7302 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),Z5240,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2242,Z5741,Z2242,Z2242⟩,⟨(R Z3234 u64 64),Z6745,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4676,Z7561,(R u65 Z428 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5357 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2509 57),Z5980,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,Z6865,Z3528,Z3528⟩⟩,⟨⟨Z685,(R Z4827 u76 76),(R (R Z7798 u40 40) u104 104),Z685⟩,⟨(R u65 Z1700 65),(R (R Z5459 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6240,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,(R (R Z7017 u40 40) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4232,Z7167,(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5004 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R Z5639 u117 117),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6560 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z295,(R Z4405 u117 117),Z7419,Z295⟩,⟨(R u7 Z1132 7),(R Z5270 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2260,(R Z5778 u106 106),Z2260,Z2260⟩,⟨Z3323,Z6782,Z3323,Z3323⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4741 u76 76) u106 106),(R (R Z7623 u40 40) u104 104),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1497 u94 94),(R (R Z5380 u90 90) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2590,Z6044,Z2590,Z2590⟩,⟨Z3610,Z6897,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4855 u76 76) u117 117),(R (R Z7844 u40 40) u104 104),(R u7 Z719 7)⟩,⟨Z1754,(R (R (R Z5487 u27 27) u91 91) u109 109),Z1754,Z1754⟩,⟨(R u62 Z2780 62),Z6296,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3860,Z7042,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4283 u90 90) u109 109),Z7214,(R u65 Z66 65)⟩,⟨(R u20 Z980 20),Z5050,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1993 7),(R Z5667 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3092 u64 64),Z6644,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4486,(R (R Z7481 u40 40) u104 104),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5303 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2390 126),(R (R Z5834 u109 109) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z6805,Z3384,Z3384⟩⟩,⟨⟨Z559,(R Z4778 u76 76),Z7705,Z559⟩,⟨Z1595,(R (R Z5414 u90 90) u117 117),Z1595,Z1595⟩,⟨Z2635,Z6111,Z2635,Z2635⟩,⟨Z3677,Z6932,Z3677,Z3677⟩⟩,⟨⟨Z770,(R Z4884 u76 76),Z770,Z770⟩,⟨(R Z1815 u107 107),(R Z5513 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2830 56),(R Z6364 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3882,Z7070,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4318 u27 27) u91 91),Z7270,(R u20 Z160 20)⟩,⟨Z1054,(R (R Z5211 u27 27) u91 91),Z1054,Z1054⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5698 u117 117),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6716,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4582 u106 106),Z7518,(R u71 Z365 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5328 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2453 u107 107) u109 109),Z5868,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3456,(R (R Z6834 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4799 u27 27) u76 76) u91 91),(R (R (R Z7749 u28 28) u40 40) u104 104),(R Z647 u109 109)⟩,⟨Z1649,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1649,Z1649⟩,⟨(R u20 Z2670 20),Z6176,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3754,Z6976,Z3754,Z3754⟩⟩,⟨⟨(R Z807 u76 76),(R Z4939 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1846,(R Z5565 u109 109),Z1846,Z1846⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z6432 u40 40) u104 104),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨(R Z4007 u76 76),Z7096,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4091 u109 109),(R (R Z7147 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z864,Z4968,Z864,Z864⟩,⟨Z1888,(R (R Z5609 u106 106) u109 109),Z1888,Z1888⟩,⟨(R u121 Z2954 121),(R (R Z6515 u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R (R (R Z4355 u27 27) u91 91) u117 117),Z7337,Z267⟩,⟨Z1108,Z5245,Z1108,Z1108⟩,⟨(R u43 Z2246 43),(R Z5748 u117 117),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3256,Z6751,Z3256,Z3256⟩⟩,⟨⟨Z440,(R Z4696 u117 117),(R (R Z7583 u40 40) u104 104),Z440⟩,⟨Z1461,(R (R Z5363 u90 90) u106 106),Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z5996,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R (R Z6869 u40 40) u104 104),Z3563,Z3563⟩⟩,⟨⟨Z693,(R Z4837 u76 76),Z7812,Z693⟩,⟨Z1712,(R (R (R (R Z5465 u27 27) u91 91) u106 106) u109 109),Z1712,Z1712⟩,⟨Z2722,(R Z6256 u28 28),Z2722,Z2722⟩,⟨Z3823,Z7023,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4251,Z7189,(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5015 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,(R Z5648 u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6576,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4419,Z7442,(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5276 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5785 u106 106) u117 117),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3337,Z6789,Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4746 u76 76),Z7631,(R (R Z540 u76 76) u91 91)⟩,⟨Z1557,(R (R Z5392 u90 90) u109 109),Z1557,Z1557⟩,⟨Z2607,Z6060,Z2607,Z2607⟩,⟨Z3616,Z6911,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4861 u76 76) u106 106),(R (R Z7848 u40 40) u104 104),(R u71 Z733 71)⟩,⟨Z1761,(R (R Z5492 u27 27) u91 91),Z1761,Z1761⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6312 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3864,Z7050,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4291 u90 90),Z7223,(R u65 Z70 65)⟩,⟨(R u20 Z989 20),(R Z5194 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2016 71),(R Z5680 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3105,(R (R Z6656 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z332 71),Z4531,(R Z7491 u28 28),(R u71 Z332 71)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R u43 Z2402 43),Z5842,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3422,Z6811,Z3422,Z3422⟩⟩,⟨⟨Z599,(R Z4783 u76 76),Z7714,Z599⟩,⟨Z1603,(R (R Z5420 u27 27) u91 91),Z1603,Z1603⟩,⟨Z2649,Z6124,Z2649,Z2649⟩,⟨Z3712,Z6940,Z3712,Z3712⟩⟩,⟨⟨Z779,(R (R Z4890 u76 76) u117 117),Z779,Z779⟩,⟨Z1820,Z5521,Z1820,Z1820⟩,⟨Z2842,Z6380,Z2842,Z2842⟩,⟨Z3886,(R (R Z7077 u40 40) u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4328 u27 27) u91 91),(R (R Z7278 u40 40) u104 104),(R Z189 u76 76)⟩,⟨(R Z1073 u117 117),(R (R Z5216 u27 27) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2160,(R Z5710 u106 106),Z2160,Z2160⟩,⟨(R u126 Z3197 126),Z6725,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z4624 u109 109),(R Z7523 u28 28),Z387⟩,⟨(R u57 Z1244 57),(R Z5341 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5898,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3471,(R Z6840 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z652,(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106),(R Z7753 u28 28),Z652⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5444 u27 27) u91 91) u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u20 Z2675 20),Z6192,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3762,Z6980,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4944 u90 90) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1853,Z5576,Z1853,Z1853⟩,⟨(R u57 Z2936 57),Z6452,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4020 u76 76) u109 109),Z7105,(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4191 u90 90),Z7154,(R u65 Z25 65)⟩,⟨(R u20 Z877 20),Z4979,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1897,(R Z5625 u109 109),Z1897,Z1897⟩,⟨(R u121 Z2958 121),Z6532,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z271,(R (R Z4364 u27 27) u91 91),Z7375,Z271⟩,⟨Z1118,Z5257,Z1118,Z1118⟩,⟨(R u43 Z2250 43),(R (R Z5762 u106 106) u109 109),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3260 u128 128),Z6760,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z453,(R Z4718 u117 117),(R Z7595 u28 28),Z453⟩,⟨(R Z1471 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2560,Z6016,Z2560,Z2560⟩,⟨Z3569,Z6879,Z3569,Z3569⟩⟩,⟨⟨(R Z702 u94 94),(R Z4843 u76 76),(R (R Z7823 u40 40) u104 104),(R Z702 u94 94)⟩,⟨Z1726,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z1726,Z1726⟩,⟨Z2738,Z6269,Z2738,Z2738⟩,⟨Z3830,(R (R Z7027 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4260 u90 90),Z7200,(R u1 Z41 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5020 u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1972 u104 104),Z5657,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6592,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4432 u106 106),(R (R Z7456 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5290 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5819 u109 109) u117 117),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3353,Z6795,Z3353,Z3353⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4768 u76 76) u90 90),Z7639,(R (R Z545 u91 91) u107 107)⟩,⟨Z1577,(R (R Z5399 u90 90) u117 117),Z1577,Z1577⟩,⟨Z2612,Z6076,Z2612,Z2612⟩,⟨Z3644,Z6920,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4866 u76 76) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5497 u27 27) u91 91),Z1765,Z1765⟩,⟨(R u126 Z2815 126),Z6328,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3874,Z7054,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4300 u90 90) u117 117),(R (R Z7243 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z5200 u90 90) u109 109),Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z5686 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3118 u128 128),(R (R Z6680 u40 40) u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4548,Z7499,(R u7 Z336 7)⟩,⟨(R u56 Z1197 56),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2425,Z5852,Z2425,Z2425⟩,⟨Z3433,Z6816,Z3433,Z3433⟩⟩,⟨⟨Z620,(R (R (R Z4789 u76 76) u90 90) u106 106),Z7727,Z620⟩,⟨Z1614,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1614,Z1614⟩,⟨Z2661,Z6140,Z2661,Z2661⟩,⟨Z3719,Z6953,Z3719,Z3719⟩⟩,⟨⟨Z788,(R (R Z4922 u27 27) u91 91),Z788,Z788⟩,⟨Z1827,Z5536,Z1827,Z1827⟩,⟨(R (R Z2873 u117 117) u120 120),Z6400,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7084,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4338 u27 27) u91 91) u109 109),(R (R Z7285 u40 40) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1077,(R (R Z5221 u27 27) u91 91),Z1077,Z1077⟩,⟨(R u43 Z2196 43),(R Z5727 u109 109),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6732,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4644 u109 109),Z7535,(R u1 Z404 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5347 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2487,(R (R Z5934 u40 40) u104 104),Z2487,Z2487⟩,⟨Z3503,(R Z6844 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z663,(R (R (R Z4808 u27 27) u76 76) u91 91),(R (R (R Z7760 u28 28) u40 40) u104 104),Z663⟩,⟨(R u1 Z1672 1),(R (R Z5449 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2681 20),Z6208,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3778,Z6988,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z828 1),(R Z4951 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1860,Z5586,Z1860,Z1860⟩,⟨(R u57 Z2941 57),Z6468,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4030 u76 76),Z7124,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4059 u90 90),(R Z7131 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4958 u27 27) u91 91) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1869 u104 104),(R Z5594 u117 117),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2946 57),Z6492,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4344 u27 27) u91 91),Z7294,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),Z5235,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u43 Z2208 43),Z5736,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3231,(R Z6738 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),Z4667,Z7548,(R u65 Z422 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5353 u90 90) u106 106),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2505 u104 104) u128 128),Z5968,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3521,Z6861,Z3521,Z3521⟩⟩,⟨⟨Z680,(R Z4819 u76 76),(R Z7766 u28 28),Z680⟩,⟨(R u65 Z1694 65),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2695,Z6228,Z2695,Z2695⟩,⟨Z3787,Z7010,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4211,(R (R Z7163 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z897,Z4990,Z897,Z897⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5631 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2963 121),(R (R (R Z6551 u28 28) u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,(R Z4392 u109 109),Z7409,Z292⟩,⟨(R Z1127 u94 94),(R Z5264 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2255,(R Z5772 u106 106),Z2255,Z2255⟩,⟨Z3320,(R Z6769 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4738 u76 76),Z7614,(R (R Z488 u76 76) u106 106)⟩,⟨Z1490,(R (R Z5376 u90 90) u106 106),Z1490,Z1490⟩,⟨Z2585,Z6032,Z2585,Z2585⟩,⟨Z3594,(R Z6891 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),(R Z4852 u76 76),Z7831,(R u7 Z710 7)⟩,⟨Z1744,(R (R (R Z5483 u27 27) u91 91) u109 109),Z1744,Z1744⟩,⟨Z2772,Z6284,Z2772,Z2772⟩,⟨Z3854,Z7039,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4274 u90 90) u106 106),(R (R Z7210 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z974 20),(R Z5035 u109 109),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1977,(R (R Z5664 u106 106) u109 109),Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z6620,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4462,Z7470,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5299 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2319 u46 46),(R Z5830 u109 109),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3376,(R (R Z6801 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z553,(R (R Z4774 u76 76) u106 106),(R Z7690 u28 28),Z553⟩,⟨Z1588,(R Z5407 u90 90),Z1588,Z1588⟩,⟨Z2629,Z6104,Z2629,Z2629⟩,⟨Z3666,Z6928,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4881 u76 76) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1803,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1803,Z1803⟩,⟨(R u56 Z2826 56),Z6352,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3879,Z7064,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4314 u27 27) u91 91),(R Z7254 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z5206 u90 90),Z1047,Z1047⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5694 u117 117),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6712,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4570 u106 106),(R Z7512 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z5859 u117 117),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3447,Z6825,Z3447,Z3447⟩⟩,⟨⟨Z628,(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R (R Z7743 u28 28) u40 40) u104 104),Z628⟩,⟨Z1637,(R (R (R Z5433 u27 27) u91 91) u106 106),Z1637,Z1637⟩,⟨Z2666,Z6160,Z2666,Z2666⟩,⟨Z3738,(R Z6972 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z804,Z4931,Z804,Z804⟩,⟨Z1838,(R Z5559 u109 109),Z1838,Z1838⟩,⟨(R u56 Z2885 56),Z6420,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R Z3996 u76 76),Z7091,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4068,(R Z7135 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4964 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1877,(R Z5604 u117 117),Z1877,Z1877⟩,⟨(R u121 Z2950 121),Z6504,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z247,(R (R Z4352 u27 27) u91 91),Z7303,Z247⟩,⟨(R Z1102 u30 30),Z5241,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u43 Z2243 43),Z5742,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3235 u64 64),Z6746,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4679 u117 117),Z7566,(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5358 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z5984,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,Z6866,Z3530,Z3530⟩⟩,⟨⟨Z687,(R (R Z4828 u76 76) u106 106),(R (R Z7808 u40 40) u104 104),Z687⟩,⟨(R u65 Z1701 65),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6244,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3805,Z7019,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4239 u117 117),Z7168,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z5008 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5643 u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6562 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z296,(R Z4408 u117 117),Z7421,Z296⟩,⟨(R u7 Z1137 7),(R Z5271 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2261,(R (R Z5779 u106 106) u117 117),Z2261,Z2261⟩,⟨Z3324,(R Z6783 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4743 u76 76) u109 109),(R (R Z7625 u40 40) u104 104),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1498 u94 94),(R (R Z5381 u90 90) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2592,Z6048,Z2592,Z2592⟩,⟨Z3611,Z6903,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R Z4857 u76 76),(R (R Z7845 u40 40) u104 104),(R u7 Z720 7)⟩,⟨Z1757,(R (R Z5488 u27 27) u91 91),Z1757,Z1757⟩,⟨(R u62 Z2781 62),Z6300,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3861,(R Z7043 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4284 u90 90) u109 109),Z7216,(R u65 Z67 65)⟩,⟨(R u20 Z982 20),(R Z5053 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1995 7),(R (R Z5668 u106 106) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6648,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4490,Z7483,(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5306,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2394 126),(R Z5837 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,Z6806,Z3385,Z3385⟩⟩,⟨⟨Z561,(R Z4779 u76 76),(R (R Z7707 u40 40) u104 104),Z561⟩,⟨(R Z1600 u91 91),(R Z5417 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2643,Z6112,Z2643,Z2643⟩,⟨Z3707,Z6933,Z3707,Z3707⟩⟩,⟨⟨Z771,(R Z4887 u76 76),Z771,Z771⟩,⟨(R Z1816 u107 107),(R Z5517 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2836,Z6368,Z2836,Z2836⟩,⟨Z3883,(R Z7072 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4319 u27 27) u91 91),(R (R Z7273 u40 40) u104 104),(R u20 Z161 20)⟩,⟨Z1060,(R (R (R Z5212 u27 27) u91 91) u106 106),Z1060,Z1060⟩,⟨Z2151,Z5701,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6717,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4583 u106 106),Z7520,(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5333 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2454,(R Z5871 u117 117),Z2454,Z2454⟩,⟨Z3458,Z6835,Z3458,Z3458⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4800 u27 27) u76 76) u91 91),(R Z7750 u28 28),(R Z649 u109 109)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5441 u27 27) u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u56 Z2671 56),Z6180,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3756,(R (R Z6977 u40 40) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R Z809 u76 76),(R Z4940 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1847,Z5570,Z1847,Z1847⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6440,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨(R (R Z4010 u76 76) u106 106),(R (R Z7102 u40 40) u104 104),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,Z7148,(R u65 Z22 65)⟩,⟨(R u20 Z866 20),(R Z4971 u109 109),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1893,(R Z5612 u106 106),Z1893,Z1893⟩,⟨(R u121 Z2955 121),(R (R Z6516 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R (R (R Z4356 u27 27) u91 91) u117 117),(R (R Z7338 u40 40) u104 104),Z268⟩,⟨Z1112,Z5247,Z1112,Z1112⟩,⟨(R u43 Z2247 43),(R Z5749 u117 117),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3257,Z6753,Z3257,Z3257⟩⟩,⟨⟨Z446,Z4704,Z7584,Z446⟩,⟨Z1464,(R (R Z5365 u90 90) u109 109),Z1464,Z1464⟩,⟨(R u121 Z2542 121),Z6004,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R (R Z6874 u40 40) u104 104),Z3564,Z3564⟩⟩,⟨⟨Z696,(R Z4838 u76 76),Z7813,Z696⟩,⟨Z1717,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1717,Z1717⟩,⟨Z2729,Z6260,Z2729,Z2729⟩,⟨Z3827,Z7024,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4254 u27 27) u90 90) u91 91),Z7191,(R u1 Z38 1)⟩,⟨(R Z943 u27 27),(R Z5016 u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1968,(R Z5649 u117 117),Z1968,Z1968⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),Z4422,(R Z7445 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5286 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5788 u106 106),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3341,Z6791,Z3341,Z3341⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4747 u76 76) u117 117),Z7632,(R (R Z541 u76 76) u107 107)⟩,⟨Z1562,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1562,Z1562⟩,⟨Z2608,(R Z6064 u28 28),Z2608,Z2608⟩,⟨Z3619,(R (R Z6912 u40 40) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4862 u76 76) u106 106),Z7851,(R u71 Z736 71)⟩,⟨(R Z1762 u106 106),(R (R Z5493 u27 27) u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 Z2789 62),Z6316,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3866,Z7051,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4292 u90 90),Z7227,(R u65 Z71 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5196 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2018 71),(R Z5681 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,Z6664,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z333 71),(R Z4539 u117 117),Z7494,(R u71 Z333 71)⟩,⟨(R u20 Z1187 20),(R (R (R Z5313 u27 27) u90 90) u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2404,Z5845,Z2404,Z2404⟩,⟨Z3424,Z6812,Z3424,Z3424⟩⟩,⟨⟨Z605,(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91),Z7716,Z605⟩,⟨(R Z1604 u91 91),(R (R (R Z5423 u27 27) u91 91) u109 109),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2651,Z6128,Z2651,Z2651⟩,⟨Z3713,(R (R Z6941 u40 40) u104 104),Z3713,Z3713⟩⟩,⟨⟨Z780,(R Z4893 u76 76),Z780,Z780⟩,⟨Z1821,Z5526,Z1821,Z1821⟩,⟨Z2868,(R (R Z6384 u40 40) u104 104),Z2868,Z2868⟩,⟨(R Z3974 u76 76),Z7078,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4330 u27 27) u91 91) u106 106),Z7279,(R Z190 u84 84)⟩,⟨(R Z1074 u117 117),(R (R Z5217 u27 27) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2161 u46 46),(R Z5712 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3198 126),(R (R Z6726 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4627 u109 109),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R (R Z5342 u90 90) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5906,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3472,(R Z6841 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z653,(R (R (R (R Z4805 u27 27) u76 76) u91 91) u109 109),(R (R (R Z7754 u28 28) u40 40) u104 104),Z653⟩,⟨Z1659,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1659,Z1659⟩,⟨(R u56 Z2677 56),(R Z6196 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3763,Z6981,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z823 1),(R Z4946 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1854,(R Z5577 u117 117),Z1854,Z1854⟩,⟨(R u57 Z2938 57),(R Z6456 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4022 u76 76),(R (R Z7113 u40 40) u104 104),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4194 u27 27) u91 91),Z7155,(R u65 Z26 65)⟩,⟨(R u20 Z878 20),(R Z4981 u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1898,(R Z5626 u109 109),Z1898,Z1898⟩,⟨(R u121 Z2959 121),(R Z6536 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,(R (R Z4366 u27 27) u91 91),Z7398,Z287⟩,⟨Z1121,(R Z5258 u106 106),Z1121,Z1121⟩,⟨(R u43 Z2251 43),(R (R (R Z5764 u106 106) u109 109) u117 117),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3261 u128 128),Z6761,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z456,(R Z4719 u117 117),(R Z7596 u28 28),Z456⟩,⟨(R Z1472 u30 30),(R Z5371 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2576,Z6020,Z2576,Z2576⟩,⟨Z3570,Z6883,Z3570,Z3570⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4845 u76 76) u117 117),(R (R Z7824 u40 40) u104 104),(R Z703 u94 94)⟩,⟨Z1729,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1729,Z1729⟩,⟨Z2740,Z6271,Z2740,Z2740⟩,⟨Z3831,(R (R Z7029 u40 40) u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4263 u90 90),Z7202,(R u1 Z42 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5029 u109 109),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1973 u104 104),Z5658,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3029 57),Z6600,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4440 u109 109),Z7462,(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5291 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,(R Z5821 u109 109),Z2310,Z2310⟩,⟨Z3355,(R Z6796 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z547,(R (R (R Z4769 u27 27) u76 76) u91 91),Z7641,Z547⟩,⟨(R Z1578 u27 27),(R Z5401 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2613,Z6080,Z2613,Z2613⟩,⟨Z3645,(R Z6922 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4867 u76 76) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u43 Z1773 43),(R (R Z5498 u27 27) u91 91),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2816 126),(R (R Z6332 u40 40) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,Z7055,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4306 u90 90),Z7244,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R Z5201 u90 90),Z1038,Z1038⟩,⟨(R u71 Z2023 71),Z5687,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3119 u128 128),(R (R Z6684 u40 40) u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4551,Z7500,(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R (R Z5319 u27 27) u90 90) u91 91) u109 109),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2435,(R Z5853 u117 117),Z2435,Z2435⟩,⟨Z3439,Z6817,Z3439,Z3439⟩⟩,⟨⟨Z621,(R (R (R Z4791 u76 76) u90 90) u109 109),Z7729,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5429 u27 27) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z6144,Z2662,Z2662⟩,⟨Z3722,Z6955,Z3722,Z3722⟩⟩,⟨⟨Z794,Z4924,Z794,Z794⟩,⟨Z1828,Z5540,Z1828,Z1828⟩,⟨(R (R Z2874 u117 117) u120 120),Z6404,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7085 u28 28),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4339 u27 27) u91 91) u109 109),Z7287,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5222,Z1079,Z1079⟩,⟨(R u43 Z2198 43),(R Z5730 u109 109),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3211,Z6733,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z405 1),(R Z4647 u109 109),(R (R Z7541 u40 40) u104 104),(R u1 Z405 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5348 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2493,Z5942,Z2493,Z2493⟩,⟨Z3509,(R Z6845 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),(R (R (R Z7761 u28 28) u40 40) u104 104),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1677 1),(R (R (R Z5450 u27 27) u91 91) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u20 Z2682 20),Z6212,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3780,Z6990,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4952 u27 27) u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1864,Z5587,Z1864,Z1864⟩,⟨(R u57 Z2942 57),Z6472,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4042 u76 76),Z7125,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35853 ok35853)
